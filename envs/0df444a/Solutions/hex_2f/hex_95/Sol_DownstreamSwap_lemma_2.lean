-- Prove2me | solution 1 for DownstreamSwap.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:18:41.798789+00:00
-- url     : https://prove2.me/submissions/8075a3d6-4c71-411d-b9a7-0c926d68152c

import Definitions.hex_d5.hex_16.Def_DownstreamSwap_Partitions
import Theorems.hex_3f.hex_64.Thm_UnderstandingML_vcDim_halfspaces
open DownstreamSwap Finset

private lemma chooseSum (m r : ℕ) :
    ∑ i ∈ range (r+1), m.choose i ≤ (m+1)^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ, pow_succ]
    have h : m.choose (r+1) ≤ (m+1)^r*m := calc
      _ ≤ m^(r+1) := Nat.choose_le_pow _ _
      _ ≤ _ := by rw [pow_succ]; gcongr <;> omega
    rw [Nat.mul_add, Nat.mul_one]
    omega

private lemma traceCard {X Z : Type*} [Fintype X] (f : X → Z)
    (H : Set (Z → Bool)) (A : Finset (Finset X)) (r : ℕ)
    (hA : ∀ U ∈ A, ∃ h ∈ H, ∀ x, x ∈ U ↔ h (f x) = true)
    (hr : UnderstandingML.vcDim H ≤ r) :
    A.card ≤ ∑ i ∈ range (r+1), (Fintype.card X).choose i := by
  classical
  have hs (S : Finset X) (hS : A.Shatters S) : S.card ≤ r := by
    have hinj : Set.InjOn f S := by
      intro x hx y hy hxy
      obtain ⟨U,hU,he⟩ := hS.exists_inter_eq_singleton hx
      obtain ⟨h,-,hh⟩ := hA U hU
      have hxU : x ∈ U := (mem_inter.mp (he ▸ mem_singleton_self x)).2
      have hyU := (hh y).2 (hxy ▸ (hh x).1 hxU)
      exact (mem_singleton.mp (he ▸ (mem_inter.mpr ⟨hy,hyU⟩ : y ∈ S ∩ U))).symm
    have hsh : UnderstandingML.Shatters H (S.image f) := by
      intro g
      let V := S.attach.filter (fun (x : S) => g ⟨f x,mem_image_of_mem _ x.property⟩ = true)
      obtain ⟨U,hU,he⟩ := hS (t := V.image Subtype.val) (by
        intro x hx; obtain ⟨v,-,rfl⟩ := mem_image.mp hx; exact v.property)
      obtain ⟨h,hh,hmem⟩ := hA U hU
      refine ⟨h,hh,?_⟩
      rintro ⟨z,hz⟩
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      apply Bool.eq_iff_iff.mpr
      rw [← hmem]
      have hiff : x ∈ U ↔ x ∈ V.image Subtype.val := by rw [← he, mem_inter]; simp [hx]
      rw [hiff]
      constructor
      · intro hv
        obtain ⟨⟨v,hv⟩,hh,rfl⟩ := mem_image.mp hv
        exact (mem_filter.mp hh).2
      · intro hg
        exact mem_image.mpr ⟨⟨x,hx⟩,mem_filter.mpr ⟨mem_attach _ _,hg⟩,rfl⟩
    have hh : ((S.image f).card : ℕ∞) ≤ UnderstandingML.vcDim H :=
      le_iSup_of_le (S.image f) (le_iSup_of_le hsh le_rfl)
    rw [card_image_of_injOn hinj] at hh
    exact_mod_cast hh.trans hr
  have hvc : A.vcDim ≤ r := Finset.sup_le fun S hS => hs S (mem_shatterer.mp hS)
  refine A.card_le_card_shatterer.trans (A.card_shatterer_le_sum_vcDim.trans ?_)
  apply sum_le_sum_of_subset_of_nonneg
  · intro i hi; exact mem_range.mpr (by have := mem_Iic.mp hi; omega)
  · simp

theorem solution :
    ∃ c : ℝ, 0 < c ∧ ∀ (d n : ℕ) (P : Finset (Fin d → ℝ)), (2 ≤ P.card ∨ n = 0) →
      ((halfspaceTraces P n).card : ℝ) ≤ (P.card : ℝ) ^ (c * n * d) := by
  classical
  refine ⟨4, by norm_num, ?_⟩
  intro d n P hP
  let f (x : P) : UnderstandingML.Vec d := WithLp.toLp 2 x.val
  let H := UnderstandingML.halfspaces d
  let A := (univ : Finset (Finset P)).filter (fun U => ∃ h ∈ H, ∀ x, x ∈ U ↔ h (f x) = true)
  have hcard := traceCard f H A (d+1) (fun _ hu => (mem_filter.mp hu).2)
    (by simp [H, UnderstandingML.vcDim_halfspaces])
  have hcA : A.card ≤ (P.card+1)^(d+1) := by
    simpa using hcard.trans (chooseSum (Fintype.card P) (d+1))
  let assemble (v : Fin n → A) := (P.attach.filter (fun x => ∀ j, x ∉ (v j).val)).image Subtype.val
  have hs : halfspaceTraces P n ⊆ univ.image assemble := by
    intro S hS
    obtain ⟨hsub,Hs,-,he⟩ := mem_filter.mp hS
    let hyp (j : Fin n) := UnderstandingML.halfspace (WithLp.toLp 2 (Hs j).1) (-(Hs j).2)
    let U (j : Fin n) := univ.filter (fun x : P => hyp j (f x) = true)
    have hU (j) : U j ∈ A := mem_filter.mpr ⟨mem_univ _,hyp j,⟨_,_,rfl⟩,by simp [U]⟩
    refine mem_image.mpr ⟨fun j => ⟨U j,hU j⟩, mem_univ _, ?_⟩
    ext x
    by_cases hx : x ∈ P
    · rw [he x hx]
      simp [assemble, U, hyp, f, UnderstandingML.halfspace, PiLp.inner_apply, Real.inner_apply,
        halfspace, mul_comm, sub_pos, ← sub_eq_add_neg, hx]
    · have hxs : x ∉ S := fun h => hx (mem_powerset.mp hsub h)
      simp [assemble, hx, hxs]
  have hn : (halfspaceTraces P n).card ≤ A.card^n := by
    simpa using (card_le_card hs).trans card_image_le
  rcases hP with hp|rfl
  · have hd : 1 ≤ d := by
      by_contra! h
      obtain rfl : d = 0 := by omega
      have := P.card_le_one_of_subsingleton
      omega
    have hbase : P.card+1 ≤ P.card^2 := by nlinarith [Nat.sub_add_cancel (show 1 ≤ P.card by omega)]
    have hh : (halfspaceTraces P n).card ≤ P.card ^ (4*n*d) := calc
      _ ≤ A.card^n := hn
      _ ≤ ((P.card^2)^(d+1))^n := by gcongr; exact hcA.trans (by gcongr)
      _ ≤ _ := by rw [← pow_mul, ← pow_mul]; apply Nat.pow_le_pow_right (by omega); nlinarith
    rw [show (4:ℝ)*n*d = ((4*n*d:ℕ):ℝ) by push_cast; ring, Real.rpow_natCast]
    exact (show ((halfspaceTraces P n).card:ℝ) ≤ (P.card:ℝ)^(4*n*d:ℕ) by exact_mod_cast hh)
  · simpa using (show ((halfspaceTraces P 0).card : ℝ) ≤ (A.card:ℝ)^0 by exact_mod_cast hn)
