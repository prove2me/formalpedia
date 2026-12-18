-- Prove2me | solution 1 for AdvFaultPCP.claim_5_5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:58:36.552954+00:00
-- url     : https://prove2.me/submissions/e4039f47-8665-4d1b-a7e1-57a38a728d3b

import Mathlib
import Definitions.hex_7c.hex_cc.Def_AdvFaultPCP_Codes
import Definitions.hex_d6.hex_37.Def_AdvFaultPCP_Circuits
import Definitions.hex_7a.hex_2a.Def_AdvFaultPCP_Gadgets

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open AdvFaultPCP

namespace AdvFaultPCP.C55

open Circuit Classical

/-! ### Generic facts -/

lemma mask_mask {F N : Type} [Zero F] (A : Finset N) (s : N → F) : mask A (mask A s) = mask A s := by
  funext j; simp only [mask]; split_ifs <;> rfl

lemma runF_masked {F N : Type} [Zero F] (R : Circuit F N) (Fa : Fault F N) (y : N → F) (t : ℕ) :
    mask (R.act t) (runF R Fa y t) = runF R Fa y t := by
  cases t with
  | zero => exact mask_mask _ _
  | succ t => exact mask_mask _ _

lemma runF_zero_out {F N : Type} [Zero F] (R : Circuit F N) (Fa : Fault F N) (y : N → F) (t : ℕ)
    (j : N) (hj : j ∉ R.act t) : runF R Fa y t j = 0 := by
  rw [← runF_masked]; simp [mask, hj]

/-- Few faults per step. -/
lemma card_step {F N : Type} [Zero F] [Fintype N] (R : Circuit F N) (Fa : Fault F N) (lam : ℝ)
    (h : Avoids (perStep (atLeast lam) R.T) (R.faultSupp Fa)) (t : ℕ) (ht1 : 1 ≤ t)
    (ht2 : t ≤ R.T) (S : Finset N) (hS : ∀ j ∈ S, (j, t) ∈ R.faultSupp Fa) :
    (S.card : ℝ) < lam := by
  by_contra hcon
  push Not at hcon
  apply h (S.image fun j => (j, t)) ⟨t, ht1, ht2, S, hcon, rfl⟩
  intro p hp
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hp
  obtain ⟨j, hj, rfl⟩ := hp
  exact hS j hj

lemma avoids_of_card {ι F : Type} [Fintype ι] [Zero F] (lam : ℝ) (f : ι → F)
    (h : ((Finset.univ.filter fun i => f i ≠ 0).card : ℝ) < lam) :
    Avoids (atLeast lam) (supp f) := by
  intro E hE hsub
  have h1 : E ⊆ Finset.univ.filter fun i => f i ≠ 0 := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hsub hi
  have h2 := Finset.card_le_card h1
  have h3 : lam ≤ (E.card : ℝ) := hE
  have h4 : (E.card : ℝ) ≤ ((Finset.univ.filter fun i => f i ≠ 0).card : ℝ) := by exact_mod_cast h2
  linarith

lemma card_of_avoids {ι F : Type} [Fintype ι] [Zero F] (lam : ℝ) (f : ι → F)
    (h : Avoids (atLeast lam) (supp f)) :
    ((Finset.univ.filter fun i => f i ≠ 0).card : ℝ) < lam := by
  by_contra hcon
  push Not at hcon
  apply h _ hcon
  intro i hi
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hi
  exact hi

/-- The per-block bound of a `pow` deviation. -/
lemma card_of_avoids_pow {F ι M : Type} [Fintype ι] [AddGroup F] (D : DCode F ι M) (lam : ℝ)
    (hD : D.bad = atLeast lam) (f : Fin 2 × ι → F)
    (h : Avoids (DCode.pow (Fin 2) D).bad (supp f)) (a : Fin 2) :
    ((Finset.univ.filter fun i => f (a, i) ≠ 0).card : ℝ) < lam := by
  by_contra hcon
  push Not at hcon
  apply h _ ⟨a, Finset.univ.filter fun i => f (a, i) ≠ 0, by rw [hD]; exact hcon, rfl⟩
  intro p hp
  simp only [Finset.coe_image, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_image,
    Set.mem_setOf_eq] at hp
  obtain ⟨i, hi, rfl⟩ := hp
  exact hi

/-! ### Frobenius -/

lemma frob_alg {Fr Fq : Type} [Field Fr] [Fintype Fr] [Field Fq] [Algebra Fr Fq] (a : Fr) :
    (algebraMap Fr Fq a) ^ Fintype.card Fr = algebraMap Fr Fq a := by
  rw [← map_pow, FiniteField.pow_card]

lemma frob_fixed {Fr Fq : Type} [Field Fr] [Fintype Fr] [Field Fq] [Fintype Fq] [Algebra Fr Fq]
    (z : Fq) (hz : z ^ Fintype.card Fr = z) : ∃ a : Fr, algebraMap Fr Fq a = z := by
  by_contra hcon
  push Not at hcon
  set r := Fintype.card Fr
  have hr : 1 < r := Fintype.one_lt_card
  set p : Polynomial Fq := Polynomial.X ^ r - Polynomial.X
  have hdeg : p.natDegree = r := by
    simp only [p]
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;> simp [hr]
  have hp0 : p ≠ 0 := by
    intro h
    have := congrArg Polynomial.natDegree h
    rw [hdeg] at this
    simp at this
    omega
  have hroot : ∀ w : Fq, w ^ r = w → w ∈ p.roots.toFinset := by
    intro w hw
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp0]
    simp [p, hw]
  set S := Finset.univ.image (algebraMap Fr Fq)
  have hS : S.card = r := by
    rw [Finset.card_image_of_injective _ (algebraMap Fr Fq).injective]
    rfl
  have hsub : insert z S ⊆ p.roots.toFinset := by
    intro w hw
    rw [Finset.mem_insert] at hw
    rcases hw with rfl | hw
    · exact hroot _ hz
    · simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at hw
      obtain ⟨a, rfl⟩ := hw
      exact hroot _ (frob_alg a)
  have hzS : z ∉ S := by
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact hcon
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hzS, hS] at h1
  have h2 : p.roots.toFinset.card ≤ p.natDegree :=
    (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' p)
  rw [hdeg] at h2
  omega


/-! ### The extended circuit -/

variable {Fq : Type} [Field Fq] {ι N1 : Type} [Fintype ι] [Fintype N1] [DecidableEq N1]

/-- `(R̃¹)'`: two more timesteps, the second one keeping only the first output block. -/
def ext2 (R1 : Circuit Fq N1) (eout : Fin 2 × ι → N1) : Circuit Fq N1 :=
  { T := R1.T + 2
    act := fun t => if t ≤ R1.T + 1 then R1.act (min t R1.T)
      else Finset.univ.image (fun i => eout (0, i))
    layer := fun t s => if t < R1.T then R1.layer t s else s }

/-- The detector sets of `(R̃¹)'`. -/
def extDet (R1 : Circuit Fq N1) (E1 : ℕ → Finset N1) (eout : Fin 2 × ι → N1) : ℕ → Finset N1 :=
  fun t => if t ≤ R1.T then E1 t else if t = R1.T + 1 then Finset.univ.image (fun i => eout (1, i))
    else ∅

variable (R1 : Circuit Fq N1) (eout : Fin 2 × ι → N1)

lemma ext_act_le (t : ℕ) (ht : t ≤ R1.T) : (ext2 R1 eout).act t = R1.act t := by
  simp [ext2, show t ≤ R1.T + 1 by omega, min_eq_left ht]

lemma ext_act_T1 : (ext2 R1 eout).act (R1.T + 1) = R1.act R1.T := by
  simp [ext2]

lemma ext_act_T2 : (ext2 R1 eout).act (R1.T + 2) = Finset.univ.image (fun i => eout (0, i)) := by
  simp [ext2]

lemma ext_run_le (Fa : Fault Fq N1) (y : N1 → Fq) (t : ℕ) (ht : t ≤ R1.T) :
    runF (ext2 R1 eout) Fa y t = runF R1 Fa y t := by
  induction t with
  | zero =>
    simp only [runF]
    rw [ext_act_le R1 eout 0 (Nat.zero_le _)]
  | succ t ih =>
    simp only [runF]
    rw [ext_act_le R1 eout (t + 1) ht, ih (by omega)]
    have hl : (ext2 R1 eout).layer t (runF R1 Fa y t) = R1.layer t (runF R1 Fa y t) := by
      simp [ext2, show t < R1.T by omega]
    rw [hl]

lemma ext_run_T1 (Fa : Fault Fq N1) (y : N1 → Fq) :
    runF (ext2 R1 eout) Fa y (R1.T + 1) = mask (R1.act R1.T) (Fa R1.T (runF R1 Fa y R1.T)) := by
  simp only [runF]
  rw [ext_act_T1, ext_run_le R1 eout Fa y R1.T le_rfl]
  have hl : (ext2 R1 eout).layer R1.T (runF R1 Fa y R1.T) = runF R1 Fa y R1.T := by
    simp [ext2]
  rw [hl, runF_masked]

lemma ext_run_T2 (Fa : Fault Fq N1) (y : N1 → Fq) :
    runF (ext2 R1 eout) Fa y (R1.T + 2) =
      mask (Finset.univ.image (fun i => eout (0, i)))
        (Fa (R1.T + 1) (mask (Finset.univ.image (fun i => eout (0, i)))
          (runF (ext2 R1 eout) Fa y (R1.T + 1)))) := by
  show mask ((ext2 R1 eout).act (R1.T + 1 + 1)) (Fa (R1.T + 1) (mask ((ext2 R1 eout).act
    (R1.T + 1 + 1)) ((ext2 R1 eout).layer (R1.T + 1) (runF (ext2 R1 eout) Fa y (R1.T + 1))))) = _
  rw [ext_act_T2]
  have hl : (ext2 R1 eout).layer (R1.T + 1) (runF (ext2 R1 eout) Fa y (R1.T + 1)) =
      runF (ext2 R1 eout) Fa y (R1.T + 1) := by
    simp [ext2]
  rw [hl]

lemma fault_le (Fa : Fault Fq N1) (p : N1 × ℕ) (hp : p ∈ R1.faultSupp Fa) :
    p ∈ (ext2 R1 eout).faultSupp Fa := by
  obtain ⟨h1, h2, h3, s, hs, hne⟩ := hp
  refine ⟨h1, by simp [ext2]; omega, ?_, s, ?_, hne⟩
  · rw [ext_act_le R1 eout _ h2]; exact h3
  · rw [ext_act_le R1 eout _ h2]; exact hs

lemma tran_le (Fa : Fault Fq N1) (y : N1 → Fq) (p : N1 × ℕ) (hp : p ∈ R1.tranSupp Fa y) :
    p ∈ (ext2 R1 eout).tranSupp Fa y := by
  obtain ⟨h1, h2, h3⟩ := hp
  refine ⟨by simp [ext2]; omega, ?_, ?_⟩
  · rw [ext_act_le R1 eout _ h1]; exact h2
  · rw [ext_run_le R1 eout Fa y _ h1]; exact h3

lemma avoid_R1 (Fa : Fault Fq N1) (lam : ℝ)
    (h : Avoids (perStep (atLeast lam) (ext2 R1 eout).T) ((ext2 R1 eout).faultSupp Fa)) :
    Avoids (perStep (atLeast lam) R1.T) (R1.faultSupp Fa) := by
  intro E hE hsub
  obtain ⟨t, ht1, ht2, E0, hE0, rfl⟩ := hE
  apply h (E0.image fun j => (j, t)) ⟨t, ht1, by simp [ext2]; omega, E0, hE0, by convert rfl⟩
  intro p hp
  apply fault_le R1 eout Fa p
  apply hsub
  simp only [Finset.coe_image] at hp ⊢
  exact hp

lemma det_R1 (E1 : ℕ → Finset N1) (Fa : Fault Fq N1) (y : N1 → Fq) (lam : ℝ)
    (h : ∃ E ∈ detFamily R1.T E1 lam, (↑E : Set (N1 × ℕ)) ⊆ R1.tranSupp Fa y) :
    ∃ E ∈ detFamily (ext2 R1 eout).T (extDet R1 E1 eout) lam,
      (↑E : Set (N1 × ℕ)) ⊆ (ext2 R1 eout).tranSupp Fa y := by
  obtain ⟨E, ⟨t, ht1, ht2, E0, hE0, hcard, rfl⟩, hsub⟩ := h
  refine ⟨E0.image fun j => (j, t), ⟨t, ht1, by simp [ext2]; omega, E0, ?_, hcard, by convert rfl⟩, ?_⟩
  · simp only [extDet, if_pos ht2]; exact hE0
  · intro p hp
    apply tran_le R1 eout Fa y p
    apply hsub
    simp only [Finset.coe_image] at hp ⊢
    exact hp

lemma extDet_le (E1 : ℕ → Finset N1) (t : ℕ) (ht : t ≤ R1.T) : extDet R1 E1 eout t = E1 t := by
  simp [extDet, ht]

lemma extDet_T1 (E1 : ℕ → Finset N1) :
    extDet R1 E1 eout (R1.T + 1) = Finset.univ.image (fun i => eout (1, i)) := by
  simp [extDet]

lemma extDet_T2 (E1 : ℕ → Finset N1) : extDet R1 E1 eout (R1.T + 2) = ∅ := by
  simp [extDet]

/-- The first output block changes only at faulty dits in the two extra steps. -/
lemma out_T2 (Fa : Fault Fq N1) (y : N1 → Fq) (j : ι) (hmem : eout (0, j) ∈ R1.act R1.T)
    (hinj : Function.Injective eout)
    (h1 : (eout (0, j), R1.T + 1) ∉ (ext2 R1 eout).faultSupp Fa)
    (h2 : (eout (0, j), R1.T + 2) ∉ (ext2 R1 eout).faultSupp Fa) :
    runF (ext2 R1 eout) Fa y (R1.T + 2) (eout (0, j)) = runF R1 Fa y R1.T (eout (0, j)) := by
  set s0 := runF R1 Fa y R1.T
  have hs0 : ∀ j', j' ∉ R1.act R1.T → s0 j' = 0 := fun j' hj' => runF_zero_out R1 Fa y _ j' hj'
  have hmem2 : eout (0, j) ∈ Finset.univ.image (fun i => eout (0, i)) := by simp
  -- step `T + 1`
  have e1 : runF (ext2 R1 eout) Fa y (R1.T + 1) (eout (0, j)) = s0 (eout (0, j)) := by
    rw [ext_run_T1]
    simp only [mask, if_pos hmem]
    by_contra hne
    apply h1
    refine ⟨by omega, by simp [ext2], by rw [ext_act_T1]; exact hmem, s0, ?_, ?_⟩
    · intro j' hj'; rw [ext_act_T1] at hj'; exact hs0 j' hj'
    · simpa using hne
  -- step `T + 2`
  rw [ext_run_T2]
  simp only [mask, if_pos hmem2]
  by_contra hne
  apply h2
  set s1 := runF (ext2 R1 eout) Fa y (R1.T + 1)
  refine ⟨by omega, by simp [ext2], by rw [ext_act_T2]; exact hmem2,
    mask (Finset.univ.image (fun i => eout (0, i))) s1, ?_, ?_⟩
  · intro j' hj'
    rw [ext_act_T2] at hj'
    simp [mask, hj']
  · show Fa (R1.T + 2 - 1) (mask (Finset.univ.image fun i => eout (0, i)) s1) (eout (0, j)) ≠
      mask (Finset.univ.image fun i => eout (0, i)) s1 (eout (0, j))
    rw [show R1.T + 2 - 1 = R1.T + 1 by omega]
    simp only [mask, if_pos hmem2] at hne ⊢
    rw [e1]
    exact hne

/-- The second output block at time `T + 1` changes only at faulty dits. -/
lemma out_T1 (Fa : Fault Fq N1) (y : N1 → Fq) (j : ι) (hmem : eout (1, j) ∈ R1.act R1.T)
    (h1 : (eout (1, j), R1.T + 1) ∉ (ext2 R1 eout).faultSupp Fa) :
    runF (ext2 R1 eout) Fa y (R1.T + 1) (eout (1, j)) = runF R1 Fa y R1.T (eout (1, j)) := by
  set s0 := runF R1 Fa y R1.T
  have hs0 : ∀ j', j' ∉ R1.act R1.T → s0 j' = 0 := fun j' hj' => runF_zero_out R1 Fa y _ j' hj'
  rw [ext_run_T1]
  simp only [mask, if_pos hmem]
  by_contra hne
  apply h1
  refine ⟨by omega, by simp [ext2], by rw [ext_act_T1]; exact hmem, s0, ?_, ?_⟩
  · intro j' hj'; rw [ext_act_T1] at hj'; exact hs0 j' hj'
  · simpa using hne

end AdvFaultPCP.C55

open AdvFaultPCP.C55 Circuit

/-- Claim 5.5 (proof of Theorem 5.1, Item 1; arXiv:2608.16860v1, p. 58), stated over the objects
of the proof. `F_r ⊆ F_q` (`r = |F_r|`), `C = C(q, u, n, k, K_in)` a linear code with encoding map
`Enc : F_q^{K_in} ≃ C` and distance `≥ D = (n - 8k + 1)^u`, `λ̃_run ≥ 0`, `λ̃_in = D/4`,
`λ̃_det ≤ D/2`. `R̃¹` (on dits `Ñ¹`, input labels `ein`, two output blocks labelled by `eout`) is
any circuit such that (47)
`(R̃¹, (2^{Ñ¹}|_{≥λ̃_run})^{⊔T̃¹}, D̃_in, (D̃'_in)^{⊔2}, ⊔_t 2^{Ẽ¹_{det,t}}|_{≥λ̃_det})` is a
mending fault-detecting gadget for `R̄¹(x) = (x, (x_j^r - x_j)_j)`, where
`D̃_in = (C, Enc, 2^{[n]^u}|_{≥λ̃_in})`, `D̃'_in = (C, Enc, 2^{[n]^u}|_{≥λ̃_in - 2λ̃_run})`.
`(R̃¹)'` runs `R̃¹`, then a timestep of identity gates, then a timestep of `Term` gates on the
second output block; `Ẽ¹_{det,T̃¹+1}` is the second output block and `Ẽ¹_{det,T̃¹+2} = ∅`.
Then (48) `((R̃¹)', (2^{Ñ¹}|_{≥λ̃_run})^{⊔T̃¹+2}, D̃_in, D̃_in, ⊔_t 2^{Ẽ¹_{det,t}}|_{≥λ̃_det})` is a
mending fault-detecting gadget in the sense of Definition 5.4 (messages in `F_r^{K_in}`) for the
identity `I_r` on `F_r^{K_in}`. -/
theorem solution {Fr Fq : Type} [Field Fr] [Fintype Fr] [Field Fq] [Fintype Fq] [Algebra Fr Fq]
    {ι Kin N1 : Type} [Fintype ι] [Fintype Kin] [Fintype N1] [DecidableEq N1]
    (C : Submodule Fq (ι → Fq)) (Enc : (Kin → Fq) ≃ₗ[Fq] C) (D : ℝ) (hC : DistAtLeast C D)
    (lamRun lamIn lamDet : ℝ) (hrun : 0 ≤ lamRun) (hin : lamIn = D / 4) (hdet : lamDet ≤ D / 2)
    (R1 : Circuit Fq N1) (ein : ι → N1) (eout : Fin 2 × ι → N1) (E1 : ℕ → Finset N1)
    (h47 : IsFDGadget R1 ein eout (perStep (atLeast lamRun) R1.T) (DCode.ofLinear Enc lamIn)
        (DCode.pow (Fin 2) (DCode.ofLinear Enc (lamIn - 2 * lamRun))) (detFamily R1.T E1 lamDet)
        {fun x b => if b = 0 then x else fun j => x j ^ Fintype.card Fr - x j} ∧
      IsMending R1 ein eout (perStep (atLeast lamRun) R1.T)
        (DCode.pow (Fin 2) (DCode.ofLinear Enc (lamIn - 2 * lamRun))) (detFamily R1.T E1 lamDet)
        {fun x b => if b = 0 then x else fun j => x j ^ Fintype.card Fr - x j}) :
    let R1' : Circuit Fq N1 :=
      { T := R1.T + 2
        act := fun t => if t ≤ R1.T + 1 then R1.act (min t R1.T)
          else Finset.univ.image (fun i => eout (0, i))
        layer := fun t s => if t < R1.T then R1.layer t s else s }
    let E1' : ℕ → Finset N1 := fun t =>
      if t ≤ R1.T then E1 t else if t = R1.T + 1 then Finset.univ.image (fun i => eout (1, i))
      else ∅
    IsFDGadget R1' ein (fun i => eout (0, i)) (perStep (atLeast lamRun) R1'.T)
        (DCode.ofSub (Fr := Fr) Enc lamIn) (DCode.ofSub (Fr := Fr) Enc lamIn)
        (detFamily R1'.T E1' lamDet) {fun x => x} ∧
      IsMending R1' ein (fun i => eout (0, i)) (perStep (atLeast lamRun) R1'.T)
        (DCode.ofSub (Fr := Fr) Enc lamIn) (detFamily R1'.T E1' lamDet) {fun x => x} := by 
  intro R1' E1'
  classical
  show IsFDGadget (ext2 R1 eout) ein (fun i => eout (0, i))
      (perStep (atLeast lamRun) (ext2 R1 eout).T) (DCode.ofSub (Fr := Fr) Enc lamIn)
      (DCode.ofSub (Fr := Fr) Enc lamIn) (detFamily (ext2 R1 eout).T (extDet R1 E1 eout) lamDet)
      {fun x => x} ∧
    IsMending (ext2 R1 eout) ein (fun i => eout (0, i)) (perStep (atLeast lamRun) (ext2 R1 eout).T)
      (DCode.ofSub (Fr := Fr) Enc lamIn) (detFamily (ext2 R1 eout).T (extDet R1 E1 eout) lamDet)
      {fun x => x}
  obtain ⟨⟨⟨hein, hein_r, heout, heout_r⟩, hcorr, hfd⟩, hmend⟩ := h47
  set T := R1.T with hTdef
  set R' := ext2 R1 eout with hR'
  have hR'T : R'.T = T + 2 := rfl
  have hmem : ∀ b j, eout (b, j) ∈ R1.act T := fun b j => by
    have : eout (b, j) ∈ Set.range eout := ⟨(b, j), rfl⟩
    rw [heout_r] at this; exact this
  have hinjb : ∀ b, Function.Injective fun j : ι => eout (b, j) := fun b j1 j2 h => by
    have := heout h; simp only [Prod.mk.injEq, true_and] at this; exact this
  -- few faults per step on each output block
  have hJ : ∀ Fa : Fault Fq N1, Avoids (perStep (atLeast lamRun) R'.T) (R'.faultSupp Fa) →
      ∀ (b : Fin 2) (t : ℕ), 1 ≤ t → t ≤ T + 2 →
        ((Finset.univ.filter fun j => (eout (b, j), t) ∈ R'.faultSupp Fa).card : ℝ) < lamRun := by
    intro Fa hFa b t ht1 ht2
    have h := card_step R' Fa lamRun hFa t ht1 ht2
      ((Finset.univ.filter fun j => (eout (b, j), t) ∈ R'.faultSupp Fa).image fun j => eout (b, j))
      (by
        intro j' hj'
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hj'
        obtain ⟨j, hj, rfl⟩ := hj'
        exact hj)
    rwa [Finset.card_image_of_injective _ (hinjb b)] at h
  -- the first output block of `(R̃¹)'` is close to that of `R̃¹`
  have hclose0 : ∀ (Fa : Fault Fq N1) (y : ι → Fq) (c : ι → Fq),
      Avoids (perStep (atLeast lamRun) R'.T) (R'.faultSupp Fa) →
      ((Finset.univ.filter fun j => runF R1 Fa (push ein y) T (eout (0, j)) - c j ≠ 0).card : ℝ) <
        lamIn - 2 * lamRun →
      ((Finset.univ.filter fun j => R'.outF Fa ein (fun i => eout (0, i)) y j - c j ≠ 0).card : ℝ)
        < lamIn := by
    intro Fa y c hFa hcard
    set Dev := Finset.univ.filter fun j => runF R1 Fa (push ein y) T (eout (0, j)) - c j ≠ 0
    set J1 := Finset.univ.filter fun j => (eout (0, j), T + 1) ∈ R'.faultSupp Fa
    set J2 := Finset.univ.filter fun j => (eout (0, j), T + 2) ∈ R'.faultSupp Fa
    have hsub : (Finset.univ.filter fun j => R'.outF Fa ein (fun i => eout (0, i)) y j - c j ≠ 0)
        ⊆ Dev ∪ J1 ∪ J2 := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Dev, J1, J2]
        at hj ⊢
      by_contra hcon
      push Not at hcon
      obtain ⟨⟨h0, h1⟩, h2⟩ := hcon
      apply hj
      have e := out_T2 R1 eout Fa (push ein y) j (hmem 0 j) heout h1 h2
      show runF R' Fa (push ein y) (T + 2) (eout (0, j)) - c j = 0
      rw [e]
      exact h0
    have h1 := hJ Fa hFa 0 (T + 1) (by omega) (by omega)
    have h2 := hJ Fa hFa 0 (T + 2) (by omega) le_rfl
    have hc1 := Finset.card_le_card hsub
    have hc2 := Finset.card_union_le (Dev ∪ J1) J2
    have hc3 := Finset.card_union_le Dev J1
    have : ((Finset.univ.filter fun j => R'.outF Fa ein (fun i => eout (0, i)) y j - c j ≠ 0).card
        : ℝ) ≤ Dev.card + J1.card + J2.card := by
      have := hc1.trans (hc2.trans (Nat.add_le_add_right hc3 _))
      exact_mod_cast this
    linarith
  -- a trivially satisfied detector when `λ_det ≤ 0`
  have htriv : ∀ (Fa : Fault Fq N1) (y : ι → Fq), lamDet ≤ 0 →
      ∃ E ∈ detFamily R'.T (extDet R1 E1 eout) lamDet,
        (↑E : Set (N1 × ℕ)) ⊆ R'.tranSupp Fa (push ein y) := by
    intro Fa y h0
    refine ⟨∅, ⟨1, le_rfl, by rw [hR'T]; omega, ∅, Finset.empty_subset _, by simp; linarith,
      by simp⟩, by simp⟩
  refine ⟨⟨⟨hein, ?_, fun i j h => hinjb 0 h, ?_⟩, ?_, ?_⟩, ?_⟩
  · rw [ext_act_le R1 eout 0 (Nat.zero_le _)]; exact hein_r
  · rw [hR'T, ext_act_T2]
    ext q
    simp
  · -- fault-free correctness
    intro x
    set x' : Kin → Fq := fun i => algebraMap Fr Fq (x i) with hx'
    obtain ⟨⟨o, ho, hout⟩, hdet⟩ := hcorr x'
    rw [Set.mem_singleton_iff] at ho
    subst ho
    have hw : (fun j => x' j ^ Fintype.card Fr - x' j) = 0 := by
      funext j; simp [hx', frob_alg]
    have hnf : ∀ p, p ∉ R'.faultSupp noFault := by
      rintro ⟨j, t⟩ ⟨_, _, _, s, _, hne⟩
      exact hne rfl
    constructor
    · refine ⟨fun x => x, rfl, ?_⟩
      funext j
      have e := out_T2 R1 eout noFault (push ein (Enc x' : ι → Fq)) j (hmem 0 j) heout
        (hnf _) (hnf _)
      have h1 := congrFun hout (0, j)
      show runF R' noFault (push ein (Enc x' : ι → Fq)) (T + 2) (eout (0, j)) = _
      rw [e]
      simpa [outF, DCode.pow, DCode.ofLinear, DCode.ofSub] using h1
    · intro E hE p hp hptran
      obtain ⟨t, ht1, ht2, E0, hE0, hcard, rfl⟩ := hE
      simp only [Finset.mem_image] at hp
      obtain ⟨j, hj, rfl⟩ := hp
      rw [hR'T] at ht2
      by_cases htT : t ≤ T
      · apply hdet (E0.image fun j => (j, t)) ⟨t, ht1, htT, E0, by
          rw [extDet_le R1 eout E1 t htT] at hE0; exact hE0, hcard, by convert rfl⟩ (j, t)
          (by simp only [Finset.mem_image]; exact ⟨j, hj, rfl⟩)
        obtain ⟨h1, h2, h3⟩ := hptran
        refine ⟨htT, ?_, ?_⟩
        · rw [← ext_act_le R1 eout t htT]; exact h2
        · rw [← ext_run_le R1 eout noFault _ t htT]; exact h3
      · by_cases ht1' : t = T + 1
        · subst ht1'
          have hj' : j ∈ Finset.univ.image (fun i => eout (1, i)) := by
            have := hE0 hj
            rwa [extDet_T1 R1 eout E1] at this
          simp only [Finset.mem_image, Finset.mem_univ, true_and] at hj'
          obtain ⟨i, rfl⟩ := hj'
          obtain ⟨_, _, h3⟩ := hptran
          apply h3
          rw [out_T1 R1 eout noFault _ i (hmem 1 i) (hnf _)]
          have h1 := congrFun hout (1, i)
          simp only [outF] at h1
          refine h1.trans ?_
          simp [DCode.pow, DCode.ofLinear, hw]
        · have : t = T + 2 := by omega
          subst this
          have := hE0 hj
          rw [extDet_T2 R1 eout E1] at this
          simp at this
  · -- fault-detecting property
    intro x y hdev Fa _ hFa
    set x' : Kin → Fq := fun i => algebraMap Fr Fq (x i) with hx'
    have hFa1 := avoid_R1 R1 eout Fa lamRun hFa
    rcases hfd x' y hdev Fa trivial hFa1 with ⟨c, hc, havoid⟩ | hdet
    · left
      simp only [Set.image_singleton, Set.mem_singleton_iff] at hc
      subst hc
      have hb := card_of_avoids_pow (DCode.ofLinear Enc (lamIn - 2 * lamRun)) (lamIn - 2 * lamRun) rfl _ havoid 0
      refine ⟨(Enc x' : ι → Fq), by simp [DCode.ofSub, hx'], avoids_of_card _ _ ?_⟩
      have := hclose0 Fa y (Enc x' : ι → Fq) hFa (by
        simpa [outF, DCode.pow, DCode.ofLinear, Pi.sub_apply] using hb)
      simpa [Pi.sub_apply] using this
    · right
      exact det_R1 R1 eout E1 Fa (push ein y) lamDet hdet
  · -- mending property
    intro y Fa _ hFa
    have hFa1 := avoid_R1 R1 eout Fa lamRun hFa
    rcases hmend y Fa trivial hFa1 with ⟨x', c, hc, havoid⟩ | hdet
    · simp only [Set.image_singleton, Set.mem_singleton_iff] at hc
      subst hc
      by_cases hw : (fun j => x' j ^ Fintype.card Fr - x' j) = 0
      · -- the message lies in the subfield
        have hx : ∀ j, ∃ a : Fr, algebraMap Fr Fq a = x' j := by
          intro j
          apply frob_fixed
          have := congrFun hw j
          simpa [sub_eq_zero] using this
        choose x hx using hx
        have hxx : (fun i => algebraMap Fr Fq (x i)) = x' := funext hx
        left
        refine ⟨x, (Enc x' : ι → Fq), by simp [DCode.ofSub, hxx], avoids_of_card _ _ ?_⟩
        have hb := card_of_avoids_pow (DCode.ofLinear Enc (lamIn - 2 * lamRun)) (lamIn - 2 * lamRun) rfl _ havoid 0
        have := hclose0 Fa y (Enc x' : ι → Fq) hFa (by
          simpa [outF, DCode.pow, DCode.ofLinear, Pi.sub_apply] using hb)
        simpa [Pi.sub_apply] using this
      · -- the Frobenius block detects
        right
        by_cases h0 : lamDet ≤ 0
        · exact htriv Fa y h0
        push Not at h0
        have hD : 0 < D := by linarith
        set w : Kin → Fq := fun j => x' j ^ Fintype.card Fr - x' j with hwdef
        have hcw : (Enc w : ι → Fq) ≠ 0 := by
          intro h
          apply hw
          have : Enc w = 0 := Subtype.ext h
          exact (LinearEquiv.map_eq_zero_iff Enc).mp this
        have hwt := hC (Enc w : ι → Fq) (Enc w).2 hcw
        set G0 := Finset.univ.filter fun j => (Enc w : ι → Fq) j ≠ 0
        have hG0 : D ≤ (G0.card : ℝ) := hwt
        have hb := card_of_avoids_pow (DCode.ofLinear Enc (lamIn - 2 * lamRun)) (lamIn - 2 * lamRun) rfl _ havoid 1
        set Dev1 := Finset.univ.filter fun j =>
          runF R1 Fa (push ein y) T (eout (1, j)) - (Enc w : ι → Fq) j ≠ 0
        have hDev1 : (Dev1.card : ℝ) < lamIn - 2 * lamRun := by
          simpa [outF, DCode.pow, DCode.ofLinear, Pi.sub_apply, hwdef] using hb
        set J1 := Finset.univ.filter fun j => (eout (1, j), T + 1) ∈ R'.faultSupp Fa
        have hJ1 : (J1.card : ℝ) < lamRun := hJ Fa hFa 1 (T + 1) (by omega) (by omega)
        set G := G0 \ (Dev1 ∪ J1)
        have hG : ∀ j ∈ G, runF R' Fa (push ein y) (T + 1) (eout (1, j)) ≠ 0 := by
          intro j hj
          simp only [G, G0, Dev1, J1, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
            true_and, Finset.mem_union, not_or, not_not] at hj
          obtain ⟨hj0, hj1, hj2⟩ := hj
          rw [out_T1 R1 eout Fa _ j (hmem 1 j) hj2]
          rw [sub_eq_zero] at hj1
          rw [hj1]
          exact hj0
        have hGcard : (G0.card : ℝ) ≤ G.card + Dev1.card + J1.card := by
          have h1 : G0.card ≤ G.card + (Dev1 ∪ J1).card := Finset.card_le_card_sdiff_add_card
          have h2 := Finset.card_union_le Dev1 J1
          have : G0.card ≤ G.card + Dev1.card + J1.card := by omega
          exact_mod_cast this
        have hGl : lamDet ≤ (G.card : ℝ) := by
          rw [hin] at hDev1
          linarith
        refine ⟨(G.image fun j => eout (1, j)).image fun j => (j, T + 1),
          ⟨T + 1, by omega, by rw [hR'T]; omega, G.image fun j => eout (1, j), ?_, ?_,
            by convert rfl⟩, ?_⟩
        · intro q hq
          simp only [Finset.mem_image] at hq
          obtain ⟨j, _, rfl⟩ := hq
          show eout (1, j) ∈ extDet R1 E1 eout (R1.T + 1)
          rw [extDet_T1 R1 eout E1]
          simp
        · rw [Finset.card_image_of_injective _ (hinjb 1)]; exact hGl
        · intro p hp
          simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hp
          obtain ⟨q, ⟨j, hj, rfl⟩, rfl⟩ := hp
          refine ⟨by rw [hR'T]; omega, by rw [ext_act_T1]; exact hmem 1 j, hG j hj⟩
    · right
      exact det_R1 R1 eout E1 Fa (push ein y) lamDet hdet
