-- Prove2me | solution 1 for GL2QFT.Circuits.stage_Bgate_uniform
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @marozols
-- created : 2026-11-30T01:45:12.354591+00:00
-- url     : https://prove2.me/submissions/48cd3fb4-0635-4705-b273-5d524990c392
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_83.hex_ea.Def_GL2QFT_Circuits_BranchPhases
import Theorems.hex_dd.hex_12.Thm_GL2QFT_Circuits_uniformlyImplementsOn_eq
import Theorems.hex_db.hex_0e.Thm_GL2QFT_Circuits_uniformlyImplementsOn_seq
import Theorems.hex_0b.hex_5c.Thm_GL2QFT_Circuits_uniformlyImplementsOn_frame
import Theorems.hex_05.hex_4a.Thm_GL2QFT_Circuits_fieldWidths_poly
import Theorems.hex_7c.hex_4e.Thm_GL2QFT_Circuits_branchTrivialChar_uniform
import Theorems.hex_95.hex_92.Thm_GL2QFT_Circuits_branchInputPhase_uniform
import Theorems.hex_b3.hex_2b.Thm_GL2QFT_Circuits_branchOutputPhase_uniform

noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Supplement.AGammaGates
open QAlgorithms QAlgorithms.Complexity
open Polynomial
open scoped Polynomial
set_option backward.isDefEq.respectTransparency false
namespace BranchingReduction

private theorem field_card (D : FieldData) : Fintype.card D.Fq = D.q := by
  rw [Module.card_eq_pow_finrank (K := ZMod D.p), ZMod.card,
    (AdjoinRoot.powerBasis' D.f_monic).finrank, AdjoinRoot.powerBasis'_dim, D.f_deg]
  rfl

private theorem frob_other_root (D : FieldData) (t : D.Fq) (z : D.Fq2)
    (hn : ¬ ∃ x : D.Fq, x ^ 2 - x + t = 0)
    (hz : z ^ 2 - z + algebraMap D.Fq D.Fq2 t = 0) : z ^ D.q ≠ z ∧ z ^ D.q = 1 - z := by
  have : IsDomain D.Fq2 := inferInstance
  have : NoZeroDivisors D.Fq2 := inferInstance
  let A := algebraMap D.Fq D.Fq2
  let F := FiniteField.frobeniusAlgHom D.Fq D.Fq2
  have hF : F z = z ^ D.q := by change z ^ Fintype.card D.Fq = _; rw [field_card]
  have hz' : (z ^ D.q) ^ 2 - z ^ D.q + A t = 0 := by
    have h := congrArg F hz
    simpa only [map_add, map_sub, map_pow, AlgHom.commutes, map_zero, hF, A] using h
  have hne : z ^ D.q ≠ z := by
    intro h
    have hs : (Polynomial.X ^ D.q - Polynomial.X : D.Fq[X]).Splits := by
      rw [← field_card, ← Nat.card_eq_fintype_card]
      exact Polynomial.splits_X_pow_nat_card_sub_X
    have hmem := hs.mem_range_of_isRoot (FiniteField.X_pow_card_sub_X_ne_zero D.Fq D.one_lt_q)
      (i := A) (x := z) (by simp [Polynomial.IsRoot, h])
    obtain ⟨x, hx⟩ := hmem
    apply hn
    refine ⟨x, A.injective ?_⟩
    rw [map_add, map_sub, map_pow, map_zero, hx]
    exact hz
  refine ⟨hne, ?_⟩
  have hp : (z ^ D.q - z) * (z ^ D.q + z - 1) = 0 := by
    linear_combination hz' - hz
  have := (mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr hne)
  linear_combination this

private theorem ratio_inverse {K : Type*} [Field K] (x : K) (hy : 1 - x ≠ 0) :
    (1 + x / (1 - x))⁻¹ = 1 - x ∧ (x / (1 - x)) / (1 + x / (1 - x)) = x := by
  have hs : 1 + x / (1 - x) = (1 - x)⁻¹ := by field_simp; ring
  rw [hs, inv_inv, div_inv_eq_mul, div_mul_cancel₀ _ hy]
  exact ⟨rfl, rfl⟩

private theorem split_ratio_ne_one (D : FieldData) {t x : D.Fq}
    (hs : ¬ (ringChar D.Fq ≠ 2 ∧ t = (4 : D.Fq)⁻¹))
    (hx : x ^ 2 - x + t = 0) (hy : 1 - x ≠ 0) : x / (1 - x) ≠ 1 := by
  intro he
  have hd : (2 : D.Fq) * x = 1 := by
    have := (div_eq_iff hy).mp he
    linear_combination this
  have htwo : (2 : D.Fq) ≠ 0 := by intro h; simp [h] at hd
  have hc : ringChar D.Fq ≠ 2 := by
    intro hc
    have : CharP D.Fq 2 := ringChar.of_eq hc
    exact htwo (by exact_mod_cast CharP.cast_eq_zero D.Fq 2)
  apply hs
  refine ⟨hc, ?_⟩
  have heq : x = (2 : D.Fq)⁻¹ := by exact eq_inv_of_mul_eq_one_left (by rwa [mul_comm x (2 : D.Fq)])
  rw [heq] at hx
  have hfour : (4 : D.Fq) ≠ 0 := by convert mul_ne_zero htwo htwo using 1; norm_num
  field_simp [htwo, hfour] at hx ⊢
  linear_combination hx

private theorem chi_trivial (D : FieldData) {x : D.Fq} (hx : x ≠ 0) : D.chi 0 x = 1 := by
  simp [FieldData.chi, hx]

private theorem theta_trivial (D : FieldData) {z : D.Fq2} (hz : z ≠ 0) :
    D.theta (theta0Lab D 0) z = 1 := by simp [FieldData.theta, theta0Lab, hz]

private theorem ratio_ne_neg_one {K : Type*} [Field K] (x : K) (hy : 1-x ≠ 0) :
    x / (1-x) ≠ -1 := by
  intro h
  have he := (div_eq_iff hy).mp h
  exact one_ne_zero (by linear_combination he : (1 : K) = 0)

private theorem phase_at_one (D : FieldData) (γ : D.Lab) (b : BranchSrc D)
    (h : b.val.2 = 1) : branchOutputPhase D (γ, b) = 1 := by simp [branchOutputPhase, h]

/-- The two diagonal phases recover every entry of the charged branching gate. -/
theorem entry_factor (D : FieldData) (γ : D.Lab) (b : BranchSrc D) (t : D.Fq) :
    BgateSub D γ b t =
      branchOutputPhase D (γ, b) * BgateSub D 0 b t * branchInputPhase D (γ, t) := by
  classical
  have : IsDomain D.Fq2 := inferInstance
  let A := algebraMap D.Fq D.Fq2
  simp only [BgateSub, Matrix.submatrix_apply, id_eq, Bgate, Matrix.of_apply]
  by_cases ht : t = 0
  · subst t
    by_cases hb : b.val.2 = 1
    · simp [hb, phase_at_one D γ b hb, branchInputPhase]
    · simp [hb]
  simp only [if_neg ht]
  by_cases hd : ringChar D.Fq ≠ 2 ∧ t = (4 : D.Fq)⁻¹
  · have h2 := Ring.two_ne_zero hd.1
    have hi := chi_trivial D (inv_ne_zero h2)
    by_cases hb : b.val.2 = 1
    · have hin : branchInputPhase D (γ, t) = D.chi γ (2 : D.Fq)⁻¹ := if_pos ⟨ht, hd⟩
      simp only [if_pos hd, if_pos hb, phase_at_one D γ b hb, hin, hi, mul_one, one_mul]
      ring
    · simp [hd, hb]
  simp only [if_neg hd]
  have hin : branchInputPhase D (γ, t) = 1 := by simp [branchInputPhase, ht, hd]
  rw [hin, mul_one]
  by_cases hs : ∃ x : D.Fq, x ^ 2 - x + t = 0
  · simp only [if_pos hs]
    by_cases hb : b.val.1 = true
    · simp [hb]
    simp only [if_neg hb]
    rw [mul_left_comm]
    apply congrArg (FieldData.isqrt 2 * ·)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    have hx' := (Finset.mem_filter.mp hx).2
    have hy : 1 - x ≠ 0 := by
      intro h
      have h1 : x = 1 := (sub_eq_zero.mp h).symm
      simp [h1, ht] at hx'
    by_cases hr : b.val.2 = A (x / (1 - x))
    · have hr1 : b.val.2 ≠ 1 := by
        rw [hr, ← A.map_one]
        exact fun h => split_ratio_ne_one D hd hx' hy (A.injective h)
      have hrm : b.val.2 ≠ -1 := by
        rw [hr, ← A.map_one, ← A.map_neg]
        exact fun e => ratio_ne_neg_one x hy (A.injective e)
      have hph : branchOutputPhase D (γ, b) = D.chi γ (1 - x) := by
        simp only [branchOutputPhase, if_neg (not_or.mpr ⟨hr1,hrm⟩), if_neg hb]
        rw [hr, branchRatio_coeff_base, (ratio_inverse x hy).1]
      rw [if_pos hr, if_pos hr, chi_trivial D hy, mul_one, hph]
    · simp [A] at hr
      simp [hr]
  · simp only [if_neg hs]
    by_cases hb : b.val.1 = true
    · simp only [if_pos hb, mul_neg, neg_inj]
      rw [mul_left_comm]
      apply congrArg (FieldData.isqrt 2 * ·)
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z hz
      have hz' := (Finset.mem_filter.mp hz).2
      have hf := frob_other_root D t z hs hz'
      have hzn : z ≠ 0 := by
        intro h
        simp [h, ht] at hz'
      have hpow := pow_ne_zero D.q hzn
      have hy : 1 - z ≠ 0 := hf.2 ▸ hpow
      by_cases hr : b.val.2 = z / z ^ D.q
      · have hr1 : b.val.2 ≠ 1 := by
          rw [hr]
          intro he
          exact hf.1 (by simpa using ((div_eq_iff hpow).mp he).symm)
        have hrm : b.val.2 ≠ -1 := by
          rw [hr, hf.2]
          exact ratio_ne_neg_one z hy
        have hph : branchOutputPhase D (γ, b) = D.theta (theta0Lab D γ) z := by
          simp only [branchOutputPhase, if_neg (not_or.mpr ⟨hr1,hrm⟩), if_pos hb]
          rw [hr, hf.2, (ratio_inverse z hy).2]
        rw [if_pos hr, if_pos hr, theta_trivial D hzn, mul_one, hph]
      · simp [hr]
    · simp [hb]


private theorem card_extension (D : FieldData) : Fintype.card D.Fq2 = D.q ^ 2 := by
  rw [Module.card_eq_pow_finrank (K := D.Fq), field_card,
    (AdjoinRoot.powerBasis' D.F_monic).finrank, AdjoinRoot.powerBasis'_dim, D.F_deg]

private theorem exists_extension_root (D : FieldData) (t : D.Fq)
    (hn : ¬ ∃ x : D.Fq, x ^ 2 - x + t = 0) :
    ∃ z : D.Fq2, z ^ 2 - z + algebraMap D.Fq D.Fq2 t = 0 := by
  have : IsDomain D.Fq2 := inferInstance
  let A := algebraMap D.Fq D.Fq2
  let p : D.Fq[X] := X ^ 2 - X + C t
  have hd : p.natDegree = 2 := by dsimp [p]; compute_degree!
  have hp0 : p ≠ 0 := by intro h; simp [h] at hd
  have hi : Irreducible p := by
    apply (irreducible_iff_roots_eq_zero_of_degree_le_three (by omega : 2 ≤ p.natDegree) (by omega)).2
    rw [Multiset.eq_zero_iff_forall_notMem]
    intro x hx
    apply hn
    exact ⟨x, by simpa [IsRoot, p] using (mem_roots hp0).mp hx⟩
  have hdiv := hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp (show p.natDegree ∣ 2 by simp [hd])
  have hs : (p.map A).Splits := by
    apply ((splits_X_pow_nat_card_sub_X (K := D.Fq2))).of_dvd
    · exact FiniteField.X_pow_card_sub_X_ne_zero _ Finite.one_lt_card
    · simpa [Nat.card_eq_fintype_card, card_extension, field_card] using Polynomial.map_dvd A hdiv
  have hd' : (p.map A).natDegree = 2 := by rw [natDegree_map, hd]
  obtain ⟨z, hz⟩ := hs.exists_eval_eq_zero (degree_ne_of_natDegree_ne (show (p.map A).natDegree ≠ 0 by omega))
  exact ⟨z, by simpa [p, A] using hz⟩

private theorem other_root {K : Type*} [Field K] {t x : K} (hx : x^2 - x + t = 0) :
    ∀ z : K, z^2 - z + t = 0 ↔ z = x ∨ z = 1-x := by
  intro z
  constructor
  · intro hz
    have h : (z-x)*(z-(1-x)) = 0 := by linear_combination hz - hx
    simpa [sub_eq_zero] using mul_eq_zero.mp h
  · rintro (rfl | rfl) <;> linear_combination hx

private theorem root_nonzero {K : Type*} [Field K] {t x : K} (ht : t ≠ 0)
    (hx : x^2 - x + t = 0) : x ≠ 0 ∧ 1-x ≠ 0 := by
  constructor
  · rintro rfl
    simp [ht] at hx
  · intro he
    have := (sub_eq_zero.mp he).symm
    simp [this, ht] at hx

private theorem ratio_fingerprint {K : Type*} [Field K] {t x : K} (hy : 1 - x ≠ 0)
    (hx : x^2 - x + t = 0) : (x / (1-x)) / (1 + x/(1-x))^2 = t := by
  have hs : 1 + x / (1-x) = (1-x)⁻¹ := by field_simp; ring
  rw [hs, inv_pow, div_inv_eq_mul]
  rw [pow_two, ← mul_assoc, div_mul_cancel₀ _ hy]
  linear_combination -hx

private theorem ratio_pow_one {K : Type*} [Field K] {z : K} {q : ℕ}
    (hz : z ≠ 0) (h : (z^q)^q = z) : (z/z^q)^(q+1) = 1 := by
  rw [pow_succ, div_pow, h]
  field_simp

private theorem norm_one_ratio (D : FieldData) (z : D.Fq2) (hz : z ≠ 0) :
    (z / z ^ D.q) ^ (D.q + 1) = 1 := by
  have : IsDomain D.Fq2 := inferInstance
  have h := FiniteField.pow_card z
  rw [card_extension, pow_two, pow_mul] at h
  exact ratio_pow_one hz h

private def splitRow (D : FieldData) (r : D.Fq) (hr : r ≠ 0) : BranchSrc D :=
  ⟨(false, algebraMap D.Fq D.Fq2 r), Or.inl ⟨rfl, r, hr, rfl⟩⟩

private def nonsplitRow (D : FieldData) (r : D.Fq2) (hr : r ≠ 0) (hn : r ^ (D.q+1) = 1) :
    BranchSrc D := ⟨(true,r), Or.inr ⟨rfl, hr, hn⟩⟩

private def oneRow (D : FieldData) (b : Bool) : BranchSrc D :=
  ⟨(b,1), by
    cases b
    · exact Or.inl ⟨rfl, 1, one_ne_zero, (map_one _).symm⟩
    · exact Or.inr ⟨rfl, one_ne_zero, one_pow _⟩⟩

private def pairVec {ι : Type} [DecidableEq ι] (a b : ι) (u v : ℂ) (i : ι) : ℂ :=
  (if i = a then u else 0) + (if i = b then v else 0)

private theorem eq_split (D : FieldData) (i : BranchSrc D) (r : D.Fq) (h) :
    i = splitRow D r h ↔ i.val.1 = false ∧ i.val.2 = algebraMap D.Fq D.Fq2 r := by
  simp [splitRow, Subtype.ext_iff, Prod.ext_iff]
private theorem eq_non (D : FieldData) (i : BranchSrc D) (r : D.Fq2) (h hn) :
    i = nonsplitRow D r h hn ↔ i.val.1 = true ∧ i.val.2 = r := by
  simp [nonsplitRow, Subtype.ext_iff, Prod.ext_iff]
private theorem eq_oneRow (D : FieldData) (i : BranchSrc D) (b : Bool) :
    i = oneRow D b ↔ i.val.1 = b ∧ i.val.2 = 1 := by
  simp [oneRow, Subtype.ext_iff, Prod.ext_iff]

private def finger (D : FieldData) (b : BranchSrc D) : D.Fq2 :=
  b.val.2 / (1 + b.val.2)^2
private def Good (D : FieldData) (t : D.Fq) (b : BranchSrc D) : Prop :=
  b.val.2 ≠ 1 ∧ finger D b = algebraMap D.Fq D.Fq2 t

private theorem regular_column (D : FieldData) (t : D.Fq) (ht : t ≠ 0)
    (hd : ¬ (ringChar D.Fq ≠ 2 ∧ t = (4 : D.Fq)⁻¹)) :
    ∃ a b : BranchSrc D, ∃ c : ℂ, a ≠ b ∧ Good D t a ∧ Good D t b ∧
      (c = FieldData.isqrt 2 ∨ c = -FieldData.isqrt 2) ∧
      ∀ i, BgateSub D 0 i t = pairVec a b c c i := by
  classical
  have : IsDomain D.Fq2 := inferInstance
  let A := algebraMap D.Fq D.Fq2
  by_cases hs : ∃ x : D.Fq, x^2 - x + t = 0
  · obtain ⟨x, hx⟩ := hs
    have hs : ∃ x : D.Fq, x^2 - x + t = 0 := ⟨x,hx⟩
    let y := 1-x
    have hxy := root_nonzero ht hx
    have hy : y^2 - y + t = 0 := (other_root hx y).2 (Or.inr rfl)
    have hyx : 1-y = x := by dsimp [y]; ring
    have hr := split_ratio_ne_one D hd hx hxy.2
    have hri : y/x ≠ 1 := by simpa only [hyx] using split_ratio_ne_one D hd hy (by rw [hyx]; exact hxy.1)
    have hneq : x ≠ y := by intro he; exact hr ((div_eq_one_iff_eq hxy.2).2 he)
    let a := splitRow D (x/y) (div_ne_zero hxy.1 hxy.2)
    let b := splitRow D (y/x) (div_ne_zero hxy.2 hxy.1)
    refine ⟨a,b,_, ?_, ?_, ?_, Or.inl rfl, ?_⟩
    · intro h
      have hh := congrArg (fun i : BranchSrc D => i.val.2) h
      have he := A.injective (show A (x/y) = A (y/x) from hh)
      have hf := congrArg (fun r : D.Fq => r/(1+r)) he
      have hy' := (ratio_inverse y (by rw [hyx]; exact hxy.1)).2
      rw [hyx] at hy'
      exact hneq (((ratio_inverse x hxy.2).2).symm.trans (hf.trans hy'))
    · refine ⟨fun h => hr (A.injective (h.trans A.map_one.symm)), ?_⟩
      change A (x/y) / (1 + A (x/y))^2 = A t
      simpa only [map_div₀, map_add, map_one, map_pow, y] using congrArg A (ratio_fingerprint hxy.2 hx)
    · refine ⟨fun h => hri (A.injective (h.trans A.map_one.symm)), ?_⟩
      change A (y/x) / (1 + A (y/x))^2 = A t
      simpa [A, hyx] using congrArg A (ratio_fingerprint (x := y) (by rw [hyx]; exact hxy.1) hy)
    · intro i
      have hset : Finset.univ.filter (fun s : D.Fq => s^2-s+t=0) = {x,y} := by
        ext v; simp [other_root hx, y]
      simp only [BgateSub, Matrix.submatrix_apply, Bgate, id_eq, Matrix.of_apply, if_neg ht,
        if_neg hd, if_pos hs, hset, Finset.sum_pair hneq, pairVec, a, b, eq_split]
      rw [chi_trivial D hxy.2, hyx, chi_trivial D hxy.1]
      cases hh : i.val.1 <;> simp [y, mul_add]
  · obtain ⟨z, hz⟩ := exists_extension_root D t hs
    let w := 1-z
    have hzw := root_nonzero ((_root_.map_ne_zero (algebraMap D.Fq D.Fq2)).mpr ht) hz
    have hw : w^2 - w + A t = 0 := (other_root hz w).2 (Or.inr rfl)
    have hwz : 1-w = z := by dsimp [w]; ring
    obtain ⟨hfix, hF⟩ := frob_other_root D t z hs hz
    have hFw : w^D.q = z := (frob_other_root D t w hs hw).2.trans hwz
    have hne : z ≠ w := fun he => hfix ((hF : z^D.q=w).trans he.symm)
    have h1 : z / w ≠ 1 := (div_eq_one_iff_eq hzw.2).not.mpr hne
    have h2 : w / z ≠ 1 := (div_eq_one_iff_eq hzw.1).not.mpr hne.symm
    let a := nonsplitRow D (z/w) (div_ne_zero hzw.1 hzw.2) (by simpa only [hF, w] using norm_one_ratio D z hzw.1)
    let b := nonsplitRow D (w/z) (div_ne_zero hzw.2 hzw.1) (by simpa only [hFw] using norm_one_ratio D w hzw.2)
    refine ⟨a,b,_, ?_, ⟨h1, ratio_fingerprint hzw.2 hz⟩, ⟨h2, ?_⟩, Or.inr rfl, ?_⟩
    · intro h
      have he := congrArg (fun i : BranchSrc D => i.val.2) h
      have hf := congrArg (fun r : D.Fq2 => r/(1+r)) (show z/w = w/z from he)
      have hw' := (ratio_inverse w (by rw [hwz]; exact hzw.1)).2
      rw [hwz] at hw'
      exact hne (((ratio_inverse z hzw.2).2).symm.trans (hf.trans hw'))
    · simpa only [finger, b, nonsplitRow, hwz] using ratio_fingerprint (x := w) (by rw [hwz]; exact hzw.1) hw
    · intro i
      have hset : Finset.univ.filter (fun s : D.Fq2 => s^2 - s + algebraMap D.Fq D.Fq2 t = 0) = {z,w} := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        exact other_root hz v
      simp only [BgateSub, Matrix.submatrix_apply, Bgate, id_eq, Matrix.of_apply, if_neg ht,
        if_neg hd, if_neg hs, hset, Finset.sum_pair hne, pairVec, a, b, eq_non,
        theta_trivial D hzw.1]
      rw [show z^D.q = w from hF, hFw]
      cases hh : i.val.1 <;>
        by_cases h : i.val.2 = z/w <;> by_cases h' : i.val.2 = w/z <;>
        simp [h, h', theta_trivial D (show w ≠ 0 from hzw.2)] <;> split_ifs <;> ring


private abbrev amp := FieldData.isqrt 2
private abbrev Special (D : FieldData) (t : D.Fq) :=
  t = 0 ∨ ringChar D.Fq ≠ 2 ∧ t = (4 : D.Fq)⁻¹

private theorem oneRow_ne (D : FieldData) : oneRow D false ≠ oneRow D true := by
  intro h; exact Bool.false_ne_true (congrArg (fun i : BranchSrc D => i.val.1) h)

private theorem special_column (D : FieldData) (t : D.Fq) (h : Special D t) (i : BranchSrc D) :
    BgateSub D 0 i t = pairVec (oneRow D false) (oneRow D true) amp (if t=0 then amp else -amp) i := by
  by_cases ht : t = 0
  · simp only [BgateSub, Matrix.submatrix_apply, Bgate, Matrix.of_apply, id_eq, if_pos ht, pairVec, eq_oneRow]
    cases h1 : i.val.1 <;> by_cases h2 : i.val.2=1 <;> simp [h2]
  · have hd := h.resolve_left ht
    have hc := chi_trivial D (inv_ne_zero (Ring.two_ne_zero hd.1))
    simp only [BgateSub, Matrix.submatrix_apply, Bgate, Matrix.of_apply, id_eq, if_neg ht, if_pos hd,
      hc, mul_one, pairVec, eq_oneRow]
    cases h1 : i.val.1 <;> by_cases h2 : i.val.2=1 <;> simp [h2]

private def overlap {ι : Type} [Fintype ι] (u v : ι → ℂ) : ℂ := ∑ i, star (u i) * v i

private theorem overlap_pair {ι : Type} [Fintype ι] [DecidableEq ι] {a b : ι} {u v : ℂ} (f : ι → ℂ) :
    overlap (pairVec a b u v) f = star u * f a + star v * f b := by
  simp only [overlap, pairVec, star_add, apply_ite star, star_zero, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib]
  simp

private theorem overlap_swap {ι : Type} [Fintype ι] (u v : ι → ℂ) :
    star (overlap u v) = overlap v u := by simp [overlap, star_sum, mul_comm]

private theorem amp_norm : star amp * amp + star amp * amp = 1 := by
  simp only [amp, FieldData.isqrt, Complex.ofReal_inv, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  norm_cast
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hn : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  field_simp
  nlinarith

private abbrev col (D : FieldData) (t : D.Fq) (i : BranchSrc D) := BgateSub D 0 i t

private theorem regular_off (D : FieldData) {t u : D.Fq} (hreg : ¬ Special D t) (htu : t ≠ u) :
    overlap (col D t) (col D u) = 0 := by
  classical
  obtain ⟨a,b,c,_,ha,hb,_,hcol⟩ := regular_column D t (fun h => hreg (.inl h)) (fun h => hreg (.inr h))
  have hz (i : BranchSrc D) (hi : Good D t i) : col D u i = 0 := by
    by_cases hsp : Special D u
    · rw [col, special_column D u hsp, pairVec]
      have hne (bit : Bool) : i ≠ oneRow D bit := fun h => hi.1 ((eq_oneRow D i bit).1 h).2
      simp [hne]
    · obtain ⟨v,w,d,_,hv,hw,_,hvec⟩ := regular_column D u (fun h => hsp (.inl h)) (fun h => hsp (.inr h))
      have hdiff (j : BranchSrc D) (hj : Good D u j) : i ≠ j := by
        rintro rfl
        exact htu ((algebraMap D.Fq D.Fq2).injective (hi.2.symm.trans hj.2))
      simp [col, hvec, pairVec, hdiff v hv, hdiff w hw]
  change overlap (col D t) (col D u) = 0
  rw [show col D t = pairVec a b c c from funext hcol, overlap_pair, hz a ha, hz b hb]
  ring

private theorem regular_diag (D : FieldData) {t : D.Fq} (hreg : ¬ Special D t) :
    overlap (col D t) (col D t) = 1 := by
  classical
  obtain ⟨a,b,c,hab,_,_,hc,hcol⟩ := regular_column D t (fun h => hreg (.inl h)) (fun h => hreg (.inr h))
  rw [show col D t = pairVec a b c c from funext hcol, overlap_pair]
  rcases hc with rfl | rfl <;> simpa [pairVec, hab, hab.symm] using amp_norm

/-- The split and nonsplit root pairs give orthonormal columns, including in characteristic two. -/
theorem trivial_isometry (D : FieldData) : (BgateSub D 0).conjTranspose * BgateSub D 0 = 1 := by
  classical
  ext t u
  rw [Matrix.mul_apply, Matrix.one_apply]
  change overlap (col D t) (col D u) = if t = u then 1 else 0
  by_cases ht : Special D t
  · by_cases hu : Special D u
    · have hct := funext (special_column D t ht)
      have hcu := funext (special_column D u hu)
      change col D t = _ at hct
      change col D u = _ at hcu
      rw [hct, hcu, overlap_pair]
      have hne := oneRow_ne D
      by_cases h0 : t=0 <;> by_cases h1 : u=0
      · subst t; subst u; simpa [pairVec, hne, hne.symm] using amp_norm
      · subst t; simp [pairVec, hne, hne.symm, h1, Ne.symm h1]
      · subst u; simp [pairVec, hne, hne.symm, h0]
      · have he := (ht.resolve_left h0).2.trans (hu.resolve_left h1).2.symm
        subst u; simpa [pairVec, hne, hne.symm, h0] using amp_norm
    · have htu : t ≠ u := fun e => hu (e ▸ ht)
      rw [if_neg htu, ← overlap_swap, regular_off D hu htu.symm, star_zero]
  · by_cases e : t=u
    · subst u; simpa using regular_diag D ht
    · rw [if_neg e]; exact regular_off D ht e


private theorem pack_label_injective (D : FieldData) :
    Function.Injective (fun γ : D.Lab => packNat 1 D.labW ![γ.val]) := by
  intro x y h
  apply ZMod.val_injective
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < D.labW
  · have hbit := congrFun h ⟨k, by simpa using hk⟩
    have hidx : (⟨k / D.labW, by rw [Nat.div_eq_of_lt hk]; decide⟩ : Fin 1) = 0 := Subsingleton.elim _ _
    simpa [packNat, Nat.mod_eq_of_lt hk, hidx] using hbit
  · have hq := D.one_lt_q
    have h1 : D.q - 1 ≤ D.q ^ 2 := by
      have : D.q ≤ D.q ^ 2 := by nlinarith
      omega
    have h2 : D.q - 1 ≤ 2 ^ k := h1.trans ((Nat.le_pow_clog (by decide : 1 < 2) _).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hk)))
    rw [Nat.testBit_eq_false_of_lt ((ZMod.val_lt x).trans_le h2),
        Nat.testBit_eq_false_of_lt ((ZMod.val_lt y).trans_le h2)]

private theorem norm_action_of_iso {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (M : Matrix Y X ℂ) (h : M.conjTranspose * M = 1) (ψ : EuclideanSpace ℂ X) :
    ‖WithLp.toLp 2 (M.mulVec ψ.ofLp)‖ ≤ ‖ψ‖ := by
  let T := M.toEuclideanLin
  have ht : T.adjoint (T ψ) = ψ := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    change WithLp.toLp 2 (M.conjTranspose.mulVec (M.mulVec ψ.ofLp)) = ψ
    rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec, WithLp.toLp_ofLp]
  have hi := LinearMap.adjoint_inner_left T ψ (T ψ)
  rw [ht, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hi
  have hn : ‖ψ‖ ^ 2 = ‖T ψ‖ ^ 2 := by exact_mod_cast hi
  change ‖T ψ‖ ≤ ‖ψ‖
  nlinarith [norm_nonneg ψ, norm_nonneg (T ψ)]

-- The framed Gram-matrix computation follows dmitry’s frameMat_iso in Prove2Me
-- submission b21c5de7-7614-4c40-845e-0dfba8fad98f (Apache-2.0).
private theorem trivial_frame_iso (D : FieldData) :
    (frameMat (A := D.Lab) (BgateSub D 0)).conjTranspose * frameMat (A := D.Lab) (BgateSub D 0) = 1 := by
  ext ⟨a, t⟩ ⟨b, u⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, frameMat,
    Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hab : a = b
  · subst b
    rw [Finset.sum_eq_single a]
    · simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
        congrFun (congrFun (trivial_isometry D) t) u
    · intro c _ hc
      simp [hc]
    · simp
  · simp [hab, Ne.symm hab]

private theorem input_phase_contract (D : FieldData) (ψ : EuclideanSpace ℂ (D.Lab × D.Fq)) :
    ‖WithLp.toLp 2 ((Matrix.diagonal (branchInputPhase D)).mulVec ψ.ofLp)‖ ≤ ‖ψ‖ := by
  have hsq : ‖WithLp.toLp 2 ((Matrix.diagonal (branchInputPhase D)).mulVec ψ.ofLp)‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ => by simp [Matrix.mulVec_diagonal, branchInputPhase_norm]
  nlinarith [norm_nonneg ψ]

end BranchingReduction

open BranchingReduction

theorem solution : UniformlyImplementsOn (fun D => 2 < D.q)
    (fun D => gammaFqCode D) (fun D => gammaFq2BranchCode D)
    (fun D => subMat (BgateSub D)) := by
  classical
  have hw : ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ D : FieldData, 2 < D.q → f D.encData = encNat (1 * D.labW) := by
    obtain ⟨f, hf, he⟩ := fieldWidths_poly.1
    exact ⟨f, hf, fun D _ => by simpa using he D⟩
  have hcore := uniformlyImplementsOn_frame (fun D (γ : D.Lab) => packNat 1 D.labW ![γ.val])
    branchTrivialChar_uniform (fun D _ => pack_label_injective D) hw
  have hpost := uniformlyImplementsOn_seq hcore branchOutputPhase_uniform
    (fun D _ => norm_action_of_iso _ (trivial_frame_iso D))
  apply uniformlyImplementsOn_eq (uniformlyImplementsOn_seq branchInputPhase_uniform hpost (fun D _ => input_phase_contract D))
  intro D _
  ext ⟨γ, b⟩ ⟨δ, t⟩
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : γ = δ
  · subst δ
    simpa [frameMat, subMat] using (entry_factor D γ b t).symm
  · simp [frameMat, subMat, h]
