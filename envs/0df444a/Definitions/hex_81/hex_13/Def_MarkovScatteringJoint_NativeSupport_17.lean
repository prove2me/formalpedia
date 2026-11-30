-- Prove2me | Definitions.hex_81.hex_13.Def_MarkovScatteringJoint_NativeSupport_17
-- name    : MarkovScatteringJoint_NativeSupport_17
-- status  : Definition
-- author  : @jleeg
-- created : 2026-11-30T05:14:24.037209+00:00
-- url     : https://prove2.me/theorems/811397dd-ea02-53f0-a4dc-edc3d0fa7085
-- title:
--   Native electron–photon support from ParticleDiracLineSourceObservation
-- statement:
--   Source context for the measured electron–photon line, carrying these native mathematical modules and their certified helper results: ParticleDiracLineSourceObservation, ParticlePhotonRegression.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/ParticleDiracLineSourceObservation.lean

import Definitions.hex_7e.hex_f6.Def_MarkovScatteringJoint_NativeSupport_16
import Definitions.hex_ee.hex_00.Def_MarkovScatteringJoint_NativeSupport_09
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

section

/-! The coefficient of the single affine source inverse is the same
local signed electron-line measurement, with the permutation label stored
as a reversed photon word. -/

namespace MarkovScattering.ParticleDiracLine

open Matrix Filter Topology
noncomputable section

variable {J : Type*} [Fintype J] [DecidableEq J]

def affineWord (G : Finset J → SpinMatrix) (V : J → SpinMatrix) : List J → List SpinMatrix
  | [] => []
  | j::l => affineWord G V l ++ [V j,G ((j::l).toFinset)]

omit [Fintype J] in
theorem affineWord_length (G : Finset J → SpinMatrix) (V : J → SpinMatrix) (l : List J) :
    (affineWord G V l).length = 2*l.length := by
  induction l with
  | nil => rfl
  | cons j l ih => simp [affineWord,ih,Nat.mul_add]

omit [Fintype J] in
theorem push_affineWord (G : Finset J → SpinMatrix) (V : J → SpinMatrix) (u : Spinor) (l : List J) :
    push u (affineWord G V l) = responseWord G V u l := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [affineWord,responseWord,push,List.foldl_append,List.foldl_cons,List.foldl_nil]
    change G ((j::l).toFinset) *ᵥ (V j *ᵥ push u (affineWord G V l)) = _
    rw [ih]

abbrev ReverseOrder (J : Type*) [Fintype J] [DecidableEq J] :=
  {l : List J // l ∈ orders (Finset.univ : Finset J)}

private theorem gateCount (G : Finset J → SpinMatrix) (V : J → SpinMatrix) (w : ReverseOrder J) :
    (affineWord G V w.val).length = 2 * Fintype.card J := by
  have hw := (mem_orders _ _).1 w.property
  rw [affineWord_length,← List.toFinset_card_of_nodup hw.1,hw.2,Finset.card_univ]

def affineSchedule (G : Finset J → SpinMatrix) (V : J → SpinMatrix) :
    List (ReverseOrder J → SpinMatrix) :=
  List.ofFn (fun i : Fin (2*Fintype.card J) => fun w =>
    (affineWord G V w.val).get (Fin.cast (gateCount G V w).symm i))

/-- One positive block experiment with one local gate per photon insertion
and one per subsequent internal propagator. An amputated final step
is an identity. -/
def affineResponseObserve (G : Finset J → SpinMatrix) (V : J → SpinMatrix) (u v : Spinor) : ℂ :=
  blockObserve u v (affineSchedule G V)

theorem affineResponseObserve_eq_orders (G : Finset J → SpinMatrix) (V : J → SpinMatrix) (u v : Spinor) :
    affineResponseObserve G V u v = v ⬝ᵥ responseOrders G V u Finset.univ := by
  rw [affineResponseObserve,blockObserve_eq]
  have hw (c : ReverseOrder J) :
      (affineSchedule G V).map (fun h => h c) = affineWord G V c.val := by
    rw [affineSchedule,List.map_ofFn]
    exact ofFn_get_cast _ _ (gateCount G V c)
  simp_rw [hw,dotProduct_comm u,pull_dot_push,push_affineWord]
  rw [responseOrders,dotProduct_sum]
  exact Finset.sum_attach (orders (Finset.univ : Finset J))
    (fun l => v ⬝ᵥ responseWord G V u l)

/-- The externally amputated output of the single sourced inverse is
exactly the full signed Markov observation on the affine gates. -/
theorem affineResponseObserve_eq_sourcedInverse (D G : Finset J → SpinMatrix)
    (V : J → SpinMatrix) (u v : Spinor) (hDG : ∀ S, D S * G S = 1) (h₀ : D ∅ = 1) :
    affineResponseObserve G V u v =
      v ⬝ᵥ (fun i => ((sourcedKinetic D (affineSource V))⁻¹ *ᵥ sourceBoundary u) (i,Finset.univ)) := by
  rw [affineResponseObserve_eq_orders,affineSourcedInverse_eq_orders D G V u hDG h₀]

variable {X : Type*} {l : Filter X}

set_option maxHeartbeats 2000000 in
/-- The output coefficient of regulated sourced inverses converges
to the calibrated positive phase reading when the local contact gates
and propagators converge. -/
theorem sourcedOutput_tendsto_observe {D G : X → Finset J → SpinMatrix} {d g : Finset J → SpinMatrix}
    {W : X → Finset J → Finset J → SpinMatrix} (V : J → SpinMatrix) (u v : Spinor)
    (hDG : ∀ᶠ x in l, ∀ S, D x S * G x S = 1)
    (hdg : ∀ S, d S * g S = 1) (h₀ : d ∅ = 1)
    (hG : ∀ S, Tendsto (fun x => G x S) l (𝓝 (g S)))
    (hW : ∀ T S, Tendsto (fun x => W x T S) l (𝓝 (affineSource V T S))) :
    Tendsto (fun x => v ⬝ᵥ
      (fun i => ((sourcedKinetic (D x) (W x))⁻¹ *ᵥ sourceBoundary u) (i,Finset.univ))) l
      (𝓝 (affineResponseObserve g V u v)) := by
  rw [affineResponseObserve_eq_orders]
  have ht := sourcedResponse_tendsto_orders V u hDG hdg h₀ hG hW
  have hf : Continuous (fun z : SourceRegister J → ℂ =>
      v ⬝ᵥ (fun i => z (i,Finset.univ))) := by
    unfold dotProduct
    exact continuous_finset_sum _ (fun i _ => continuous_const.mul (continuous_apply (i,Finset.univ)))
  exact hf.continuousAt.tendsto.comp ht

end
end MarkovScattering.ParticleDiracLine

end

section

/-! A finite positive realization of the two transverse mode regressions.
This realizes their two-point functions, not their Gaussian higher moments. -/

namespace MarkovScattering.ParticlePhoton
open scoped BigOperators
noncomputable section

abbrev PairModeState := Bool × Bool

def bitSign (s : Bool) : ℝ := if s then 1 else -1

def bitTransfer (ρ : ℝ) (s t : Bool) : ℝ :=
  if s=t then (1+ρ)/2 else (1-ρ)/2

theorem bitTransfer_rows (ρ : ℝ) (s : Bool) : ∑ t, bitTransfer ρ s t = 1 := by
  rw [Fintype.sum_bool]
  cases s <;> simp [bitTransfer] <;> ring

theorem bitTransfer_sign (ρ : ℝ) (s : Bool) :
    (∑ t, bitTransfer ρ s t * bitSign t) = ρ * bitSign s := by
  rw [Fintype.sum_bool]
  cases s <;> simp [bitTransfer,bitSign] <;> ring

theorem bitTransfer_pos (ρ : ℝ) (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (s t : Bool) :
    0 < bitTransfer ρ s t := by
  unfold bitTransfer
  split <;> linarith

def transverseKernel (ρ : ℝ) (s t : PairModeState) : ℝ :=
  bitTransfer ρ s.1 t.1 * bitTransfer ρ s.2 t.2

/-- The two transverse regression coordinates evolve under one finite,
strictly positive Markov kernel. -/
theorem transverseKernel_stochastic (ρ : ℝ) (hρ : 0 ≤ ρ) (hρ' : ρ < 1) :
    (∀ s t, 0 < transverseKernel ρ s t) ∧ (∀ s, ∑ t, transverseKernel ρ s t = 1) := by
  refine ⟨fun s t => mul_pos (bitTransfer_pos ρ hρ hρ' s.1 t.1)
    (bitTransfer_pos ρ hρ hρ' s.2 t.2),?_⟩
  intro s
  unfold transverseKernel
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, bitTransfer_rows, mul_one]

def transverseCoordinate (i : Fin 2) (s : PairModeState) : ℝ :=
  if i=0 then bitSign s.1 else bitSign s.2

theorem transverseKernel_coordinate (ρ : ℝ) (i : Fin 2) (s : PairModeState) :
    (∑ t, transverseKernel ρ s t * transverseCoordinate i t) =
      ρ * transverseCoordinate i s := by
  rw [Fintype.sum_prod_type]
  fin_cases i
  · change (∑ x : Bool, ∑ y : Bool, transverseKernel ρ s (x,y) *
      transverseCoordinate 0 (x,y)) = ρ * transverseCoordinate 0 s
    have h (x y : Bool) :
      transverseKernel ρ s (x,y) * transverseCoordinate 0 (x,y) =
        (bitTransfer ρ s.1 x * bitSign x) * bitTransfer ρ s.2 y := by
      simp only [transverseKernel, transverseCoordinate, if_true]
      ring
    simp_rw [h, ← Finset.mul_sum, bitTransfer_rows, mul_one, bitTransfer_sign]
    rfl
  · change (∑ x : Bool, ∑ y : Bool, transverseKernel ρ s (x,y) *
      transverseCoordinate 1 (x,y)) = ρ * transverseCoordinate 1 s
    have h (x y : Bool) :
      transverseKernel ρ s (x,y) * transverseCoordinate 1 (x,y) =
        bitTransfer ρ s.1 x * (bitTransfer ρ s.2 y * bitSign y) := by
      simp [transverseKernel, transverseCoordinate, mul_assoc]
    simp_rw [h, ← Finset.mul_sum, bitTransfer_sign, ← Finset.sum_mul,
      bitTransfer_rows, one_mul]
    rfl

def transverseEvolution (ρ : ℝ) : ℕ → (PairModeState → ℝ) → PairModeState → ℝ
  | 0, f, s => f s
  | n+1, f, s => ∑ t, transverseKernel ρ s t * transverseEvolution ρ n f t

theorem transverseEvolution_coordinate (ρ : ℝ) (i : Fin 2) (n : ℕ) (s : PairModeState) :
    transverseEvolution ρ n (transverseCoordinate i) s = ρ^n * transverseCoordinate i s := by
  induction n generalizing s with
  | zero => simp [transverseEvolution]
  | succ n ih =>
    rw [transverseEvolution, pow_succ]
    simp_rw [ih]
    have h (t : PairModeState) :
        transverseKernel ρ s t * (ρ^n * transverseCoordinate i t) =
          ρ^n * (transverseKernel ρ s t * transverseCoordinate i t) := by ring
    simp_rw [h, ← Finset.mul_sum, transverseKernel_coordinate, mul_assoc]

/-- Two independent stationary transverse coordinates have covariance
ρ^lag times the identity, exactly as in the free Maxwell sector after
normalizing each equal-time variance. -/
theorem transverse_correlation (ρ : ℝ) (n : ℕ) (i j : Fin 2) :
    (1/4 : ℝ) * (∑ s, transverseCoordinate i s *
      transverseEvolution ρ n (transverseCoordinate j) s) =
      if i=j then ρ^n else 0 := by
  simp_rw [transverseEvolution_coordinate]
  rw [Fintype.sum_prod_type]
  fin_cases i <;> fin_cases j <;>
    norm_num [Fintype.sum_bool, transverseCoordinate, bitSign] <;> ring

end
end MarkovScattering.ParticlePhoton

end


