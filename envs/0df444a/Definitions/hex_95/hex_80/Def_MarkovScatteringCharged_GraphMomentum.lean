-- Prove2me | Definitions.hex_95.hex_80.Def_MarkovScatteringCharged_GraphMomentum
-- name    : MarkovScatteringCharged_GraphMomentum
-- status  : Definition
-- author  : @jleeg
-- created : 2026-11-30T04:49:38.344044+00:00
-- url     : https://prove2.me/theorems/958025e6-5964-46be-a64f-b940294acb35
-- title:
--   Shared-site coefficient context · GraphMomentum
-- statement:
--   Source context from the finite shared-site cubic model and its supporting definitions and checked lemmas.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/GraphMomentum.lean

import Definitions.hex_96.hex_d7.Def_MarkovScatteringCharged_FourPhase
import Mathlib.Algebra.BigOperators.Pi

/-! Local transfers accumulate the divergence of individual edge momenta.
A single fixed sequence of stochastic matrices recovers all external momentum
sectors of the supplied finite graph by changing only its endpoint detector. -/

namespace MarkovScattering.GraphMomentum
noncomputable section
variable {H B : Type*} [Fintype H] [Fintype B] [AddCommGroup B] [DecidableEq B] {n : ℕ}

/-- One edge adds its incidence contribution to the running momentum balance. -/
def transfer {R : Type*} [AddCommMonoid R] (d : H → B) (w : H → R) (s t : B) : R :=
  ∑ q, if t = s + d q then w q else 0

theorem act_transfer (d : H → B) (w : H → ℂ) (f : B → ℂ) (s : B) :
    FourPhase.act (transfer d w) f s = ∑ q, w q * f (s+d q) := by
  unfold FourPhase.act transfer
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]

/-- Independent edge momenta, with a local weight on every edge. -/
def flowSum {E : Type*} [Fintype E] [DecidableEq E] (d : E → H → B) (w : E → H → ℂ) (x : B) : ℂ :=
  ∑ q : E → H, if (∑ i, d i (q i)) = x then ∏ i, w i (q i) else 0

def steps (d : Fin n → H → B) (w : Fin n → H → ℂ) :=
  List.ofFn (fun i => transfer (d i) (w i))

theorem apply_steps (d : Fin n → H → B) (w : Fin n → H → ℂ) (f : B → ℂ) (s : B) :
    FourPhase.applyWord f (steps d w) s =
      ∑ q : Fin n → H, (∏ i, w i (q i)) * f (s + ∑ i, d i (q i)) := by
  induction n generalizing s with
  | zero => simp [steps,FourPhase.applyWord]
  | succ n ih =>
    change FourPhase.applyWord f (List.ofFn _) s = _
    rw [List.ofFn_succ,FourPhase.applyWord,act_transfer,
      ← (Fin.consEquiv (fun _ : Fin (n+1) => H)).sum_comp,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro q _
    change w 0 q * FourPhase.applyWord f (steps (fun i => d i.succ) (fun i => w i.succ)) (s+d 0 q) = _
    rw [ih,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro tail _
    simp [Fin.prod_univ_succ,Fin.sum_univ_succ,Fin.consEquiv_apply,add_assoc,mul_assoc]

/-- The calibration can be found from the local steps before an external sector is chosen. -/
def calibration (mats : List (B → B → ℂ)) : ℂ :=
  (mats.map (fun A => (FourPhase.scale A : ℂ))).prod

omit [AddCommGroup B] [DecidableEq B] in
theorem calibration_ne_zero (mats : List (B → B → ℂ)) : calibration mats ≠ 0 := by
  induction mats with
  | nil => simp [calibration]
  | cons A tl ih =>
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (FourPhase.scale_pos A).ne') ih

def readout (d : Fin n → H → B) (w : Fin n → H → ℂ) (x : B) : ℂ :=
  let mats := steps d w
  calibration mats * FourPhase.observeWord (FourPhase.lift (fun s => if s=x then 1 else 0)) mats (0,0)

/-- Each matrix is the nonnegative, row-normalized four-phase kernel. The
external sector occurs only in the detector, never in those matrices. -/
theorem readout_eq_flowSum (d : Fin n → H → B) (w : Fin n → H → ℂ) (x : B) :
    readout d w x = flowSum d w x := by
  dsimp only [readout]
  rw [FourPhase.observe_word]
  change calibration (steps d w) * (FourPhase.phase 0 * _ / calibration (steps d w)) = _
  simp only [FourPhase.phase,Matrix.cons_val_zero,one_mul,mul_div_cancel₀ _ (calibration_ne_zero _)]
  rw [apply_steps]
  simp [flowSum,mul_ite]

section Graph
variable {V K : Type*} [Fintype V] [DecidableEq V] [AddCommGroup K]

/-- An oriented edge subtracts q at its source and adds q at its target. -/
def incidence (s t : V) (q : K) (v : V) : K :=
  (if t=v then q else 0) - (if s=v then q else 0)

theorem incidence_conserves (s t : V) (q : K) : ∑ v, incidence s t q v = 0 := by
  simp [incidence,Finset.sum_sub_distrib]

theorem flow_conserves (s t : Fin n → V) (q : Fin n → K) :
    ∑ v, (∑ i, incidence (s i) (t i) (q i)) v = 0 := by
  simp only [Finset.sum_apply]
  rw [Finset.sum_comm]
  simp only [incidence_conserves, Finset.sum_const_zero]

/-- Failure of total momentum conservation forces the endpoint amplitude to vanish. -/
theorem readout_zero_of_nonconservation [DecidableEq K] [Fintype K]
    (s t : Fin n → V) (w : Fin n → K → ℂ) (x : V → K)
    (hx : ∑ v, x v ≠ 0) :
    readout (fun i => incidence (s i) (t i)) w x = 0 := by
  rw [readout_eq_flowSum,flowSum]
  apply Finset.sum_eq_zero
  intro q _
  have hn : (∑ i, incidence (s i) (t i) (q i)) ≠ x := by
    intro h
    exact hx (h ▸ flow_conserves s t q)
  simp [hn]

end Graph
end
end MarkovScattering.GraphMomentum


