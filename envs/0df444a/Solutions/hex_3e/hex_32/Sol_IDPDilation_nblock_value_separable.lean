-- Prove2me | solution 1 for IDPDilation.nblock_value_separable
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:25:04.895979+00:00
-- url     : https://prove2.me/submissions/dd0bcea0-4bad-4c09-bf03-6728d03e79e7

import Mathlib
import Definitions.hex_6c.hex_0a.Def_FourBlockIP_FPT_ValueFunctions

open FourBlockIP.FPT

lemma nbv_two (S1 S2 : Set EReal) (c1 c2 : ℝ) (h1 : sInf S1 = c1) (h2 : sInf S2 = c2) :
    sInf (Set.image2 (· + ·) S1 S2) = ((c1 + c2 : ℝ) : EReal) := by
  apply le_antisymm
  · apply le_of_forall_gt_imp_ge_of_dense
    intro y hy
    induction y using EReal.rec with
    | bot => exact absurd hy (not_lt_bot)
    | top => exact le_top
    | coe y =>
      have hy' : c1 + c2 < y := EReal.coe_lt_coe_iff.mp hy
      set ε := (y - c1 - c2) / 2 with hε
      have hεpos : 0 < ε := by rw [hε]; linarith
      obtain ⟨a, ha, hal⟩ := sInf_lt_iff.mp (show sInf S1 < ((c1 + ε : ℝ) : EReal) by
        rw [h1]; exact EReal.coe_lt_coe_iff.mpr (by linarith))
      obtain ⟨b, hb, hbl⟩ := sInf_lt_iff.mp (show sInf S2 < ((c2 + ε : ℝ) : EReal) by
        rw [h2]; exact EReal.coe_lt_coe_iff.mpr (by linarith))
      have ha1 : (c1 : EReal) ≤ a := h1 ▸ sInf_le ha
      have hb1 : (c2 : EReal) ≤ b := h2 ▸ sInf_le hb
      have hab : sInf (Set.image2 (· + ·) S1 S2) ≤ a + b := sInf_le ⟨a, ha, b, hb, rfl⟩
      refine hab.trans ?_
      induction a using EReal.rec with
      | bot => exact absurd ha1 (by simp)
      | top => exact absurd hal (by simp)
      | coe a =>
        induction b using EReal.rec with
        | bot => exact absurd hb1 (by simp)
        | top => exact absurd hbl (by simp)
        | coe b =>
          have := EReal.coe_lt_coe_iff.mp hal
          have := EReal.coe_lt_coe_iff.mp hbl
          rw [← EReal.coe_add]
          exact EReal.coe_le_coe_iff.mpr (by linarith)
  · apply le_sInf
    rintro v ⟨a, ha, b, hb, rfl⟩
    rw [EReal.coe_add]
    exact add_le_add (h1 ▸ sInf_le ha) (h2 ▸ sInf_le hb)

lemma nbv_finset {ι : Type*} [DecidableEq ι] (S : ι → Set EReal) (c : ι → ℝ)
    (h : ∀ i, sInf (S i) = c i) (s : Finset ι) :
    sInf {v | ∃ a : ι → EReal, (∀ i ∈ s, a i ∈ S i) ∧ v = ∑ i ∈ s, a i} =
      ((∑ i ∈ s, c i : ℝ) : EReal) := by
  induction s using Finset.induction_on with
  | empty =>
    have : {v | ∃ a : ι → EReal, (∀ i ∈ (∅ : Finset ι), a i ∈ S i) ∧ v = ∑ i ∈ ∅, a i} =
        {0} := by
      ext v
      simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, Finset.sum_empty,
        true_and, Set.mem_setOf_eq, Set.mem_singleton_iff, exists_const]
    rw [this, sInf_singleton]
    simp
  | insert j s hj ih =>
    have hset : {v | ∃ a : ι → EReal, (∀ i ∈ insert j s, a i ∈ S i) ∧
        v = ∑ i ∈ insert j s, a i} =
        Set.image2 (· + ·) (S j) {v | ∃ a : ι → EReal, (∀ i ∈ s, a i ∈ S i) ∧
          v = ∑ i ∈ s, a i} := by
      ext v
      constructor
      · rintro ⟨a, ha, rfl⟩
        refine ⟨a j, ha j (Finset.mem_insert_self j s), ∑ i ∈ s, a i,
          ⟨a, fun i hi => ha i (Finset.mem_insert_of_mem hi), rfl⟩, ?_⟩
        rw [Finset.sum_insert hj]
      · rintro ⟨a0, ha0, t, ⟨a, ha, rfl⟩, rfl⟩
        refine ⟨Function.update a j a0, ?_, ?_⟩
        · intro i hi
          rcases Finset.mem_insert.mp hi with rfl | hi
          · simpa using ha0
          · have : i ≠ j := fun h => hj (h ▸ hi)
            rw [Function.update_of_ne this]
            exact ha i hi
        · rw [Finset.sum_insert hj, Function.update_self]
          congr 1
          apply Finset.sum_congr rfl
          intro i hi
          have : i ≠ j := fun h => hj (h ▸ hi)
          rw [Function.update_of_ne this]
    rw [hset, nbv_two _ _ (c j) (∑ i ∈ s, c i) (h j) ih, Finset.sum_insert hj]

lemma nbv_coe_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) :
    ((∑ i ∈ s, c i : ℝ) : EReal) = ∑ i ∈ s, ((c i : ℝ) : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, EReal.coe_add, ih]

theorem solution {n m nn R N : ℕ}
    (D : Fin n → Matrix (Fin m) (Fin nn) ℤ) (A : Matrix (Fin R) (Fin N) ℤ)
    (er : Fin n × Fin m ≃ Fin R) (ec : Fin n × Fin nn ≃ Fin N)
    (hA : ∀ i a i' b, A (er (i, a)) (ec (i', b)) = if i = i' then D i a b else 0)
    (fi : Fin n → SepConvexExt nn) (f : SepConvexExt N)
    (hf : ∀ i b, f.coord (ec (i, b)) = (fi i).coord b)
    (hfin : ∀ i, EverywhereFinite (D i) (fi i))
    (r z : Fin R → ℤ) (M : ℕ) :
    valueFn A f r M z =
      ∑ i, valueFn (D i) (fi i) (fun a => r (er (i, a))) M (fun a => z (er (i, a))) := by
  have hv : ∀ {m' n' : ℕ} (B : Matrix (Fin m') (Fin n') ℤ) (g : SepConvexExt n')
      (r' z' : Fin m' → ℤ), valueFn B g r' M z' = valueFn B g (r' + M • z') 0 0 := by
    intro m' n' B g r' z'
    unfold valueFn
    simp
  set b : Fin R → ℤ := r + M • z with hb
  have hbi : ∀ i, (fun a => r (er (i, a))) + M • (fun a => z (er (i, a))) =
      fun a => b (er (i, a)) := by
    intro i; funext a; simp [hb]
  rw [hv A]
  simp_rw [hv (D _), hbi]
  choose c hc using fun i => hfin i (fun a => b (er (i, a)))
  rw [Finset.sum_congr rfl (fun i _ => hc i), ← nbv_coe_sum]
  unfold valueFn at hc ⊢
  simp only [zero_smul, add_zero] at hc ⊢
  rw [← nbv_finset _ c hc Finset.univ]
  congr 1
  -- row and objective computations
  have hrow : ∀ (x : Fin N → ℤ) (i : Fin n) (a : Fin m),
      ∑ j, A (er (i, a)) j * x j = ∑ b', D i a b' * x (ec (i, b')) := by
    intro x i a
    rw [← Equiv.sum_comp ec, Fintype.sum_prod_type]
    simp [hA]
  have heval : ∀ x : Fin N → ℤ, f.eval (castVec x) =
      ∑ i, (fi i).eval (castVec (fun b' => x (ec (i, b')))) := by
    intro x
    unfold SepConvexExt.eval
    rw [← Equiv.sum_comp ec, Fintype.sum_prod_type]
    simp [castVec, hf]
  ext v
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨fun i => (fi i).eval (castVec (fun b' => x (ec (i, b')))), ?_, heval x⟩
    intro i _
    refine ⟨fun b' => x (ec (i, b')), ?_, rfl⟩
    funext a
    rw [← hrow]
    exact congrFun hx (er (i, a))
  · rintro ⟨w, hw, rfl⟩
    choose xs hxs hxv using fun i => hw i (Finset.mem_univ i)
    let x : Fin N → ℤ := fun col => xs (ec.symm col).1 (ec.symm col).2
    have hxe : ∀ i b', x (ec (i, b')) = xs i b' := by
      intro i b'; simp [x]
    refine ⟨x, ?_, ?_⟩
    · funext row
      obtain ⟨⟨i, a⟩, rfl⟩ := er.surjective row
      rw [hrow]
      simp_rw [hxe]
      exact congrFun (hxs i) a
    · rw [heval]
      simp_rw [hxe]
      exact Finset.sum_congr rfl (fun i _ => hxv i)
