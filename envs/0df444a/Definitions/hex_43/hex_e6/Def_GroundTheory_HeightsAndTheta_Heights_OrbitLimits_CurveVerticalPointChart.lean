-- Prove2me | Definitions.hex_43.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_CurveVerticalPointChart
-- name    : GroundTheory_HeightsAndTheta_Heights_OrbitLimits_CurveVerticalPointChart
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T16:09:25.290056+00:00
-- url     : https://prove2.me/theorems/43e6f915-4308-425a-bc5e-c88bcc39b8d8
-- title:
--   Curve Vertical Point Chart
-- statement:
--   Definitions and structural lemmas for Curve Vertical Point Chart, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/CurveVerticalPointChart.lean

import Mathlib
import Definitions.hex_8b.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveVertPointLengthSteps
import Definitions.hex_47.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_CurveCountObjects
import Definitions.hex_24.hex_b0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSmallSectionsNonzero
import Definitions.hex_f6.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AvoidRing
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_eb.hex_72.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionsNonzero_aeval_chartMono_8c0de3177c79
import Theorems.hex_0f.hex_f2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionsNonzero_exists_form_of_mem_chartRingZ_b86dab2a6667
import Theorems.hex_01.hex_3f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionsNonzero_isMultiHomog_chartMono_c4a5b89c464f
import Theorems.hex_54.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionsNonzero_isMultiHomog_mul_50a9cdf7986e
import Theorems.hex_f4.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_Inter_AvoidRing_isMultiHomog_mul_92fa4aba8533
import Theorems.hex_4e.hex_f0.Thm_P2M_GroundTheory_Heights__Heights_mem_curveRing_46da28e9018f
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_7b.hex_72.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_isMultiHomog_mul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply


set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
set_option linter.unusedSectionVars false
namespace CurveVerticalPointChart
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
theorem prod_pow_add (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (e f : K → ℕ) :
    ∏ k, y ⟨k, c k⟩ ^ (e + f) k = (∏ k, y ⟨k, c k⟩ ^ e k) * ∏ k, y ⟨k, c k⟩ ^ f k := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun k _ => by rw [Pi.add_apply, pow_add]
theorem form_add {f g : MRing ι} {a : K → ℕ} (hf : IsMultiHomog f a) (hg : IsMultiHomog g a) :
    IsMultiHomog (f + g) a := by
  classical
  intro m hm k
  rcases Finset.mem_union.mp (support_add hm) with h | h
  · exact hf m h k
  · exact hg m h k
theorem exists_rep (y : (Σ k, ι k) → Ω) {c : ∀ k, ι k} (hyc : ∀ k, y ⟨k, c k⟩ ≠ 0) {r : Ω}
    (hr : r ∈ chartRingZ y c) :
    ∃ (e : K → ℕ) (k : MRing ι), IsMultiHomog k e ∧ r * ∏ k, y ⟨k, c k⟩ ^ e k = aeval y k := by
  obtain ⟨e, k, hk, he⟩ :=
    HilbertSamuel.SmallSectionsNonzero.exists_form_of_mem_chartRingZ y c hyc hr
  exact ⟨e, k, hk, he.symm⟩
theorem mem_chart (y : (Σ k, ι k) → Ω) {c : ∀ k, ι k} (hyc : ∀ k, y ⟨k, c k⟩ ≠ 0) (b : curveRing y) :
    (b : Ω) ∈ chartRingZ y c :=
  mem_curveRing.mp b.2 c hyc
def chartPrime (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (W : Ideal (MRing ι)) : Set Ω :=
  {r | ∃ (e : K → ℕ) (g : MRing ι), IsMultiHomog g e ∧ g ∈ W ∧ r * ∏ k, y ⟨k, c k⟩ ^ e k = aeval y g}
theorem chartPrime_add (y : (Σ k, ι k) → Ω) {c : ∀ k, ι k} {W : Ideal (MRing ι)} {r r' : Ω}
    (hr : r ∈ chartPrime y c W) (hr' : r' ∈ chartPrime y c W) : r + r' ∈ chartPrime y c W := by
  obtain ⟨d, g, hg, hgW, hd⟩ := hr
  obtain ⟨e, g', hg', hg'W, he⟩ := hr'
  have h1 := Inter.AvoidRing.isMultiHomog_mul hg (HilbertSamuel.SmallSectionsNonzero.isMultiHomog_chartMono c e)
  have h2 := Inter.AvoidRing.isMultiHomog_mul hg' (HilbertSamuel.SmallSectionsNonzero.isMultiHomog_chartMono c d)
  rw [add_comm e d] at h2
  refine ⟨d + e, _, form_add h1 h2, W.add_mem (W.mul_mem_right _ hgW) (W.mul_mem_right _ hg'W), ?_⟩
  simp only [map_add, map_mul, HilbertSamuel.SmallSectionsNonzero.aeval_chartMono]
  rw [prod_pow_add]
  linear_combination (∏ k, y ⟨k, c k⟩ ^ e k) * hd + (∏ k, y ⟨k, c k⟩ ^ d k) * he
theorem chartPrime_mul (y : (Σ k, ι k) → Ω) {c : ∀ k, ι k} (hyc : ∀ k, y ⟨k, c k⟩ ≠ 0)
    {W : Ideal (MRing ι)} {a r : Ω} (ha : a ∈ chartRingZ y c) (hr : r ∈ chartPrime y c W) :
    a * r ∈ chartPrime y c W := by
  obtain ⟨d, g, hg, hgW, hd⟩ := hr
  obtain ⟨e, k, hk, hae⟩ := exists_rep y hyc ha
  refine ⟨e + d, k * g, Inter.AvoidRing.isMultiHomog_mul hk hg, W.mul_mem_left _ hgW, ?_⟩
  rw [map_mul, prod_pow_add]
  linear_combination (r * ∏ k, y ⟨k, c k⟩ ^ d k) * hae + (aeval y k) * hd
def chartPrimeB (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (W : Ideal (MRing ι))
    (hyc : ∀ k, y ⟨k, c k⟩ ≠ 0) : Ideal (curveRing y) where
  carrier := {b | (b : Ω) ∈ chartPrime y c W}
  add_mem' {a b} ha hb := by
    change ((a : Ω) + b) ∈ chartPrime y c W
    exact chartPrime_add y ha hb
  zero_mem' := ⟨0, 0, fun m hm => by simp at hm, W.zero_mem, by simp⟩
  smul_mem' a b hb := by
    change ((a : Ω) * b) ∈ chartPrime y c W
    exact chartPrime_mul y hyc (mem_chart y hyc a) hb
def locSub (y : (Σ k, ι k) → Ω) (m : Ideal (curveRing y)) (hm : m.IsPrime) : Subring Ω where
  carrier := {r | ∃ a b : curveRing y, b ∉ m ∧ (b : Ω) * r = a}
  mul_mem' {r r'} := by
    rintro ⟨a, b, hb, h⟩ ⟨a', b', hb', h'⟩
    refine ⟨a * a', b * b', fun h'' => (hm.mem_or_mem h'').elim hb hb', ?_⟩
    rw [Subring.coe_mul, Subring.coe_mul]
    linear_combination ((b' : Ω) * r') * h + (a : Ω) * h'
  one_mem' := ⟨1, 1, (Ideal.ne_top_iff_one m).mp hm.ne_top, by simp⟩
  add_mem' {r r'} := by
    rintro ⟨a, b, hb, h⟩ ⟨a', b', hb', h'⟩
    refine ⟨a * b' + b * a', b * b', fun h'' => (hm.mem_or_mem h'').elim hb hb', ?_⟩
    rw [Subring.coe_add, Subring.coe_mul, Subring.coe_mul, Subring.coe_mul]
    linear_combination (b' : Ω) * h + (b : Ω) * h'
  zero_mem' := ⟨0, 1, (Ideal.ne_top_iff_one m).mp hm.ne_top, by simp⟩
  neg_mem' {r} := by
    rintro ⟨a, b, hb, h⟩
    refine ⟨-a, b, hb, ?_⟩
    rw [Subring.coe_neg]
    linear_combination -h
end CurveVerticalPointChart
end
end GroundTheory.Heights₂.Heights.Targets


