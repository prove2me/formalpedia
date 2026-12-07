-- Prove2me | solution 1 for PWDB.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T11:38:22.723524+00:00
-- url     : https://prove2.me/submissions/a6aa16ef-4392-4449-9636-83839cbd0a76

import Mathlib
import Definitions.hex_96.hex_fe.Def_TensorAHPE_IsProperClosedConvex
import Definitions.hex_17.hex_c3.Def_PWDB_ConvexProgram

open scoped InnerProductSpace

namespace PWDB

lemma conj_ge {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g : E → EReal) (x w : E) : ((⟪x, w⟫_ℝ : ℝ) : EReal) - g x ≤ conj g w :=
  le_iSup (fun y : E => ((⟪y, w⟫_ℝ : ℝ) : EReal) - g y) x

lemma persp_ge {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g : E → EReal) (hg : ∀ y, g y ≠ ⊥) (x w : E) (t : ℝ) (ht : 0 ≤ t) (hx : g x ≤ 0) :
    ((⟪x, w⟫_ℝ : ℝ) : EReal) ≤ persp (conj g) w t := by
  unfold persp
  rcases ht.lt_or_eq with ht | ht
  · rw [if_pos ht]
    have h1 : ((⟪x, t⁻¹ • w⟫_ℝ : ℝ) : EReal) ≤ conj g (t⁻¹ • w) := by
      refine le_trans ?_ (conj_ge g x _)
      rw [sub_eq_add_neg]
      exact le_add_of_nonneg_right (EReal.neg_nonneg.mpr hx)
    have h2 := mul_le_mul_of_nonneg_left h1 (EReal.coe_nonneg.mpr ht.le)
    refine le_trans (le_of_eq ?_) h2
    rw [← EReal.coe_mul, inner_smul_right]
    congr 1
    field_simp
  · subst ht
    rw [if_neg (lt_irrefl _), if_pos rfl]
    unfold supportFn
    refine le_trans (le_of_eq ?_) (le_iSup₂ (f := fun y _ => ((⟪y, w⟫_ℝ : ℝ) : EReal)) x ?_)
    · rfl
    show conj (conj g) x ≠ ⊤
    have hfin : g x = ((g x).toReal : EReal) := (EReal.coe_toReal (hx.trans_lt EReal.zero_lt_top).ne (hg x)).symm
    apply ne_top_of_le_ne_top (EReal.coe_ne_top (g x).toReal)
    refine iSup_le fun v => ?_
    have h := conj_ge g x v
    rw [hfin, ← EReal.coe_sub] at h
    calc ((⟪v, x⟫_ℝ : ℝ) : EReal) - conj g v
        ≤ ((⟪v, x⟫_ℝ : ℝ) : EReal) - ((⟪x, v⟫_ℝ - (g x).toReal : ℝ) : EReal) :=
          EReal.sub_le_sub le_rfl h
      _ = ((g x).toReal : EReal) := by
          rw [← EReal.coe_sub, real_inner_comm]; congr 1; ring

end PWDB

open PWDB in
theorem solution {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι]
    (f₀ : E → EReal) (f : ι → E → EReal)
    (hf₀ : TensorAHPE.IsProperClosedConvex f₀) (hf : ∀ i, TensorAHPE.IsProperClosedConvex (f i)) :
    dVal f₀ f ≤ pVal f₀ f := by
  unfold dVal pVal
  refine iSup₂_le fun p hp => le_iInf₂ fun x hx => ?_
  obtain ⟨hsum, hlam, -⟩ := hp
  obtain ⟨hxf, hx0⟩ := hx
  set c : ℝ := (f₀ x).toReal
  have hc : f₀ x = (c : EReal) := (EReal.coe_toReal hx0 (hf₀.1 x)).symm
  have hA : (((⟪x, p.1⟫_ℝ - c : ℝ)) : EReal) ≤ conj f₀ p.1 := by
    have := conj_ge f₀ x p.1
    rwa [hc, ← EReal.coe_sub] at this
  have hB : ((∑ i, ⟪x, p.2.1 i⟫_ℝ : ℝ) : EReal) ≤ ∑ i, persp (conj (f i)) (p.2.1 i) (p.2.2 i) := by
    have hcs : ∀ s : Finset ι, ((∑ i ∈ s, ⟪x, p.2.1 i⟫_ℝ : ℝ) : EReal) =
        ∑ i ∈ s, ((⟪x, p.2.1 i⟫_ℝ : ℝ) : EReal) := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]
    rw [hcs]
    exact Finset.sum_le_sum fun i _ => persp_ge (f i) (hf i).1 x _ _ (hlam i) (hxf i)
  have hsum' : ⟪x, p.1⟫_ℝ + ∑ i, ⟪x, p.2.1 i⟫_ℝ = 0 := by
    rw [← inner_sum, ← inner_add_right, hsum, inner_zero_right]
  unfold dObj
  rw [hc]
  have := add_le_add hA hB
  rw [← EReal.coe_add] at this
  have h2 := EReal.neg_le_neg_iff.mpr this
  refine h2.trans (le_of_eq ?_)
  rw [← EReal.coe_neg]
  congr 1
  linarith
