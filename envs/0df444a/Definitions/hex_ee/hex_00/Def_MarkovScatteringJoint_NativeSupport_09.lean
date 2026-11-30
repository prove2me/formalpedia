-- Prove2me | Definitions.hex_ee.hex_00.Def_MarkovScatteringJoint_NativeSupport_09
-- name    : MarkovScatteringJoint_NativeSupport_09
-- status  : Definition
-- author  : @jleeg
-- created : 2026-11-30T05:08:35.178556+00:00
-- url     : https://prove2.me/theorems/ee00c5ce-7f32-53d7-aac0-f8ef3c59b7b0
-- title:
--   Native electron–photon support from ParticleDiracLineMarkov
-- statement:
--   Source context for the measured electron–photon line, carrying these native mathematical modules and their certified helper results: ParticleDiracLineMarkov, ParticleDiracLinePermutations, ParticleDiracLineGauge.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/ParticleDiracLineMarkov.lean

import Definitions.hex_95.hex_6c.Def_MarkovScatteringJoint_NativeSupport_08
import Definitions.hex_12.hex_23.Def_MarkovScatteringCharged_GraphMomentumVertices
import Mathlib.GroupTheory.Perm.Fin

section

/-! A single positive four-phase experiment for the massive open line.
The initial step chooses labelled order and marked position, then one
matrix entry per propagation or vertex step changes the spin register. -/

namespace MarkovScattering.ParticleDiracLine

open Matrix GraphMomentum
noncomputable section
variable {n : ℕ}

def incomingWord (G : Fin (n+1) → SpinMatrix) (V : Fin n → SpinMatrix) : Fin (n+1) → List SpinMatrix :=
  Fin.induction [] (fun i w => w ++ [V i,G i.succ])

def outgoingWord (H : Fin (n+1) → SpinMatrix) (V : Fin n → SpinMatrix) : Fin (n+1) → List SpinMatrix :=
  Fin.reverseInduction [] (fun i w => [H i.castSucc,V i] ++ w)

private theorem incomingWord_length (G : Fin (n+1) → SpinMatrix) (V : Fin n → SpinMatrix) (j : Fin (n+1)) :
    (incomingWord G V j).length = 2*j.val := by
  refine Fin.induction ?_ (fun i ih => ?_) j
  · simp [incomingWord]
  · simp only [incomingWord,Fin.induction_succ,List.length_append,List.length_cons,List.length_nil,Fin.val_succ]
    change (incomingWord G V i.castSucc).length + 2 = 2*(i.val+1)
    rw [ih]
    simp [Nat.mul_add]

private theorem outgoingWord_length (H : Fin (n+1) → SpinMatrix) (V : Fin n → SpinMatrix) (j : Fin (n+1)) :
    (outgoingWord H V j).length = 2*(n-j.val) := by
  refine Fin.reverseInduction ?_ (fun i ih => ?_) j
  · simp [outgoingWord]
  · simp only [outgoingWord,Fin.reverseInduction_castSucc,List.length_append,List.length_cons,List.length_nil]
    change 2 + (outgoingWord H V i.succ).length = 2*(n-i.val)
    rw [ih]
    have hi := i.isLt
    simp only [Fin.val_succ]
    omega

def push (u : Spinor) (w : List SpinMatrix) : Spinor := w.foldl (fun x M => M *ᵥ x) u

def pull (v : Spinor) (w : List SpinMatrix) : Spinor :=
  FourPhase.applyWord v (w.map Matrix.transpose)

private theorem pull_cons (v : Spinor) (M : SpinMatrix) (w : List SpinMatrix) :
    pull v (M::w) = pull v w ᵥ* M := by
  change Mᵀ *ᵥ pull v w = _
  rw [Matrix.mulVec_transpose]

set_option backward.isDefEq.respectTransparency false in
private theorem pull_append (v : Spinor) (l r : List SpinMatrix) :
    pull v (l++r) = pull (pull v r) l := by simp only [pull,List.map_append,applyWord_append]

theorem pull_dot_push (u v : Spinor) (w : List SpinMatrix) :
    pull v w ⬝ᵥ u = v ⬝ᵥ push u w := by
  induction w generalizing u with
  | nil => rfl
  | cons M w ih =>
    rw [pull_cons,← Matrix.dotProduct_mulVec,ih]
    rfl

private theorem push_incomingWord (G : Fin (n+1) → SpinMatrix) (V : Fin n → SpinMatrix) (u : Spinor)
    (j : Fin (n+1)) : push u (incomingWord G V j) = incoming G V u j := by
  refine Fin.induction ?_ (fun i ih => ?_) j
  · simp [incomingWord,push]
  · simp only [incomingWord,Fin.induction_succ,push,List.foldl_append,List.foldl_cons,List.foldl_nil]
    change G i.succ *ᵥ (V i *ᵥ push u (incomingWord G V i.castSucc)) = _
    rw [ih,incoming_succ]

set_option backward.isDefEq.respectTransparency false in
private theorem pull_outgoingWord (H : Fin (n+1) → SpinMatrix) (V : Fin n → SpinMatrix) (v : Spinor)
    (j : Fin (n+1)) : pull v (outgoingWord H V j) = outgoing H V v j := by
  refine Fin.reverseInduction ?_ (fun i ih => ?_) j
  · simp [outgoingWord,pull,FourPhase.applyWord]
  · simp only [outgoingWord,Fin.reverseInduction_castSucc,pull_append,pull_cons]
    change (pull v (outgoingWord H V i.succ) ᵥ* V i) ᵥ* H i.castSucc = _
    rw [ih,outgoing_castSucc]

def photonWord (m : ℂ) (p k : Momentum) (q e : Fin n → Momentum) (ε : Momentum)
    (j : Fin (n+1)) : List SpinMatrix :=
  incomingWord (fun i => freePropagator (prefixMomentum p q i) m) (fun i => slash (e i)) j ++
    ([slash ε] ++ outgoingWord (fun i => freePropagator (prefixMomentum p q i+k) m) (fun i => slash (e i)) j)

theorem photonWord_length (m : ℂ) (p k : Momentum) (q e : Fin n → Momentum) (ε : Momentum)
    (j : Fin (n+1)) : (photonWord m p k q e ε j).length = 2*n+1 := by
  simp only [photonWord,List.length_append,List.length_cons,List.length_nil,
    incomingWord_length,outgoingWord_length]
  have hj := j.isLt
  omega

theorem photonWord_reading (m : ℂ) (p k : Momentum) (q e : Fin n → Momentum) (ε : Momentum)
    (u v : Spinor) (j : Fin (n+1)) :
    u ⬝ᵥ pull v (photonWord m p k q e ε j) = orderedPhotonTerm m p k q e ε u v j := by
  rw [dotProduct_comm]
  simp only [photonWord,pull_append,pull_cons]
  change pull ((pull v (outgoingWord _ _ j)) ᵥ* slash ε) (incomingWord _ _ j) ⬝ᵥ u = _
  rw [pull_dot_push,push_incomingWord,pull_outgoingWord,← Matrix.dotProduct_mulVec]
  rfl

section Blocks

variable {C : Type*} [Fintype C] [DecidableEq C]

abbrev Register (C : Type*) := Option (C × Fin 4)

def prepare (u : Spinor) : Register C → Register C → ℂ
  | none, some (_,i) => u i
  | _,_ => 0

def finish (v : Spinor) : Register C → ℂ
  | some (_,i) => v i
  | none => 0

def blockStep (g : C → SpinMatrix) : Register C → Register C → ℂ
  | some (c,i), some (d,j) => if c=d then g c j i else 0
  | _,_ => 0

private theorem act_blockStep (g : C → SpinMatrix) (f : Register C → ℂ) (c : C) (i : Fin 4) :
    FourPhase.act (blockStep g) f (some (c,i)) =
      FourPhase.act (g c)ᵀ (fun j => f (some (c,j))) i := by
  simp only [FourPhase.act,Fintype.sum_option,Fintype.sum_prod_type,blockStep,zero_mul,zero_add,
    ite_mul,transpose_apply]
  have h (d : C) : (∑ j, if c=d then g c j i * f (some (d,j)) else 0) =
      if c=d then ∑ j, g c j i * f (some (d,j)) else 0 := by
    by_cases hd : c=d <;> simp [hd]
  simp_rw [h]
  rw [Finset.sum_ite_eq,if_pos (Finset.mem_univ c)]

private theorem applyBlock (w : List (C → SpinMatrix)) (v : Spinor) (c : C) (i : Fin 4) :
    FourPhase.applyWord (finish v) (w.map blockStep) (some (c,i)) =
      pull v (w.map (fun g => g c)) i := by
  induction w generalizing i with
  | nil => rfl
  | cons g w ih =>
    simp only [List.map_cons,FourPhase.applyWord,act_blockStep,ih,pull_cons]
    change ((g c)ᵀ *ᵥ pull v (w.map (fun g => g c))) i = _
    rw [Matrix.mulVec_transpose]

def blockWord (u : Spinor) (w : List (C → SpinMatrix)) :
    List (Register C → Register C → ℂ) :=
  prepare u :: w.map blockStep

def blockObserve (u v : Spinor) (w : List (C → SpinMatrix)) : ℂ :=
  let mats := blockWord u w
  calibration mats * FourPhase.observeWord (FourPhase.lift (finish v)) mats (none,0)

theorem blockObserve_eq (u v : Spinor) (w : List (C → SpinMatrix)) :
    blockObserve u v w = ∑ c, u ⬝ᵥ pull v (w.map (fun g => g c)) := by
  dsimp only [blockObserve]
  rw [FourPhase.observe_word]
  change calibration (blockWord u w) * (FourPhase.phase 0 * _ / calibration (blockWord u w)) = _
  simp only [FourPhase.phase,Matrix.cons_val_zero,one_mul,mul_div_cancel₀ _ (calibration_ne_zero _)]
  change FourPhase.act (prepare u) (FourPhase.applyWord (finish v) (w.map blockStep)) none = _
  simp only [FourPhase.act,Fintype.sum_option,Fintype.sum_prod_type,prepare,zero_mul,zero_add,applyBlock,dotProduct]

theorem blockWord_stochastic (u : Spinor) (w : List (C → SpinMatrix))
    (P : (Register C × Fin 4) → (Register C × Fin 4) → ℝ)
    (hP : P ∈ (blockWord u w).map FourPhase.kernel) :
    (∀ a b, 0 ≤ P a b) ∧ ∀ a, ∑ b, P a b = 1 := by
  obtain ⟨M,_,rfl⟩ := List.mem_map.mp hP
  exact ⟨FourPhase.kernel_nonneg M,FourPhase.kernel_row M⟩

end Blocks

abbrev OrderChoice (n : ℕ) := Equiv.Perm (Fin n) × Fin (n+1)

def photonSchedule (m : ℂ) (p k : Momentum) (q e : Fin n → Momentum) (ε : Momentum) :
    List (OrderChoice n → SpinMatrix) :=
  List.ofFn (fun i : Fin (2*n+1) => fun c =>
    (photonWord m p k (q ∘ c.1) (e ∘ c.1) ε c.2).get
      (Fin.cast (photonWord_length m p k (q ∘ c.1) (e ∘ c.1) ε c.2).symm i))

theorem ofFn_get_cast {X : Type*} (w : List X) (d : ℕ) (h : w.length = d) :
    (List.ofFn fun i : Fin d => w.get (Fin.cast h.symm i)) = w := by
  subst d
  exact List.ofFn_get w

private theorem photonSchedule_specialize (m : ℂ) (p k : Momentum) (q e : Fin n → Momentum)
    (ε : Momentum) (c : OrderChoice n) :
    (photonSchedule m p k q e ε).map (fun g => g c) = photonWord m p k (q ∘ c.1) (e ∘ c.1) ε c.2 := by
  let w := photonWord m p k (q ∘ c.1) (e ∘ c.1) ε c.2
  have h : w.length = 2*n+1 := photonWord_length _ _ _ _ _ _ _
  rw [photonSchedule,List.map_ofFn]
  change (List.ofFn fun i => w.get (Fin.cast h.symm i)) = w
  exact ofFn_get_cast w _ h

/-- Single calibrated stochastic observation of the entire Bose sum. -/
def photonObserve (m : ℂ) (p k : Momentum) (q e : Fin n → Momentum)
    (ε : Momentum) (u v : Spinor) : ℂ :=
  blockObserve u v (photonSchedule m p k q e ε)

theorem photonObserve_eq_line (m : ℂ) (p k : Momentum) (q e : Fin n → Momentum)
    (ε : Momentum) (u v : Spinor) :
    photonObserve m p k q e ε u v = photonLine m p k q e ε u v := by
  simp only [photonObserve,blockObserve_eq,photonSchedule_specialize,photonWord_reading,
    photonLine,Fintype.sum_prod_type]

theorem photonObserve_ward (m : ℂ) (p k : Momentum) (q e : Fin n → Momentum)
    (u v : Spinor) (hu : freeKinetic p m *ᵥ u = 0)
    (hv : v ᵥ* freeKinetic (p + (∑ i, q i) + k) m = 0)
    (hin : ∀ (σ : Equiv.Perm (Fin n)) (i : Fin n), virtuality (prefixMomentum p (q ∘ σ) i.succ) m ≠ 0)
    (hout : ∀ (σ : Equiv.Perm (Fin n)) (i : Fin n),
      virtuality (prefixMomentum p (q ∘ σ) i.castSucc + k) m ≠ 0) :
    photonObserve m p k q e k u v = 0 := by
  rw [photonObserve_eq_line]
  exact photonLine_ward m p k q e u v hu hv hin hout

end
end MarkovScattering.ParticleDiracLine

end

section

/-! Every choice of an unmarked order and marked position is literally a
unique permutation of the full photon label set. Label 0 is marked. -/

namespace MarkovScattering.ParticleDiracLine

noncomputable section
variable {n : ℕ}

def insertPhotonPermutation (σ : Equiv.Perm (Fin n)) (j : Fin (n+1)) : Equiv.Perm (Fin (n+1)) where
  toFun := j.insertNth 0 (fun i => (σ i).succ)
  invFun := Fin.cases j (fun i => j.succAbove (σ.symm i))
  left_inv i := by
    by_cases h : i=j
    · subst i
      simp
    · obtain ⟨a,rfl⟩ := Fin.exists_succAbove_eq_iff.2 h
      simp
  right_inv i := by
    refine Fin.cases ?_ (fun a => ?_) i
    · simp
    · simp

@[simp] theorem insertPhotonPermutation_position (σ : Equiv.Perm (Fin n)) (j : Fin (n+1)) :
    insertPhotonPermutation σ j j = 0 := by simp [insertPhotonPermutation]

@[simp] theorem insertPhotonPermutation_other (σ : Equiv.Perm (Fin n)) (j : Fin (n+1)) (i : Fin n) :
    insertPhotonPermutation σ j (j.succAbove i) = (σ i).succ := by
  simp [insertPhotonPermutation]

private theorem insertPhotonPermutation_injective :
    Function.Injective (fun c : OrderChoice n => insertPhotonPermutation c.1 c.2) := by
  rintro ⟨σ,j⟩ ⟨τ,l⟩ hh
  change insertPhotonPermutation σ j = insertPhotonPermutation τ l at hh
  have hj : j=l := (insertPhotonPermutation τ l).injective (by
    rw [← hh,insertPhotonPermutation_position]
    simp only [hh,insertPhotonPermutation_position])
  subst l
  have hσ : σ=τ := by
    apply Equiv.ext
    intro i
    have hi := congrArg (fun π : Equiv.Perm (Fin (n+1)) => π (j.succAbove i)) hh
    simpa using hi
  subst τ
  rfl

/-- The marked-position parametrization uses all permutations exactly once. -/
def photonOrderEquiv (n : ℕ) : OrderChoice n ≃ Equiv.Perm (Fin (n+1)) :=
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).2
    ⟨insertPhotonPermutation_injective,Fintype.card_congr
      ((Equiv.prodComm _ _).trans Equiv.Perm.decomposeFin.symm)⟩)

theorem photonLine_eq_permutations (m : ℂ) (p k : Momentum) (q e : Fin n → Momentum)
    (ε : Momentum) (u v : Spinor) :
    photonLine m p k q e ε u v = ∑ π : Equiv.Perm (Fin (n+1)),
      let c := (photonOrderEquiv n).symm π
      orderedPhotonTerm m p k (q ∘ c.1) (e ∘ c.1) ε u v c.2 := by
  simpa only [photonLine,Fintype.sum_prod_type] using
    (Equiv.sum_comp (photonOrderEquiv n).symm
      (fun c => orderedPhotonTerm m p k (q ∘ c.1) (e ∘ c.1) ε u v c.2)).symm

end
end MarkovScattering.ParticleDiracLine

end

section

/-! The marked gauge shift leaves the actual electron-line phase
observation unchanged, with external states prepared by the Dirac numerator. -/

namespace MarkovScattering.ParticleDiracLine

open Matrix
noncomputable section
variable {n : ℕ}

theorem photonLine_add_scaled (m : ℂ) (p k : Momentum) (q e : Fin n → Momentum)
    (ε a : Momentum) (c : ℂ) (u v : Spinor) :
    photonLine m p k q e (ε+c • a) u v =
      photonLine m p k q e ε u v + c * photonLine m p k q e a u v := by
  simp only [photonLine,orderedPhotonTerm,slash_add,slash_smul,Matrix.add_mulVec,Matrix.smul_mulVec,
    dotProduct_add,dotProduct_smul,smul_eq_mul,Finset.sum_add_distrib,Finset.mul_sum]

/-- Gauge invariance at arbitrary multiplicity, in the fixed open electron
line, for one marked photon at a time (the mark ranges over all photons). -/
theorem photonObserve_gauge_shift (m : ℂ) (p k : Momentum) (q e : Fin n → Momentum)
    (ε : Momentum) (c : ℂ) (u v : Spinor)
    (hu : freeKinetic p m *ᵥ u = 0)
    (hv : v ᵥ* freeKinetic (p + (∑ i, q i) + k) m = 0)
    (hin : ∀ (σ : Equiv.Perm (Fin n)) (i : Fin n), virtuality (prefixMomentum p (q ∘ σ) i.succ) m ≠ 0)
    (hout : ∀ (σ : Equiv.Perm (Fin n)) (i : Fin n),
      virtuality (prefixMomentum p (q ∘ σ) i.castSucc + k) m ≠ 0) :
    photonObserve m p k q e (ε+c • k) u v = photonObserve m p k q e ε u v := by
  rw [photonObserve_eq_line,photonObserve_eq_line,photonLine_add_scaled,
    photonLine_ward m p k q e u v hu hv hin hout,mul_zero,add_zero]

/-- The numerator supplies both endpoint equations when the external
four-momenta have the same squared mass. -/
theorem photonObserve_gauge_shift_on_shell (m : ℂ) (p k : Momentum) (q e : Fin n → Momentum)
    (ε : Momentum) (c : ℂ) (u₀ v₀ : Spinor)
    (hu : virtuality p m = 0) (hv : virtuality (p+(∑ i, q i)+k) m = 0)
    (hin : ∀ (σ : Equiv.Perm (Fin n)) (i : Fin n), virtuality (prefixMomentum p (q ∘ σ) i.succ) m ≠ 0)
    (hout : ∀ (σ : Equiv.Perm (Fin n)) (i : Fin n),
      virtuality (prefixMomentum p (q ∘ σ) i.castSucc + k) m ≠ 0) :
    let u := freeNumerator p m *ᵥ u₀
    let v := v₀ ᵥ* freeNumerator (p+(∑ i, q i)+k) m
    photonObserve m p k q e (ε+c • k) u v = photonObserve m p k q e ε u v := by
  exact photonObserve_gauge_shift m p k q e ε c _ _
    (numerator_on_shell _ _ hu u₀ v₀).1
    (numerator_on_shell _ _ hv u₀ v₀).2 hin hout

end
end MarkovScattering.ParticleDiracLine

end


