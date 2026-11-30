-- Prove2me | Definitions.hex_09.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PVertPointChart
-- name    : GroundTheory_HeightsAndTheta_Heights_HeightKernels_PVertPointChart
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T16:10:45.853945+00:00
-- url     : https://prove2.me/theorems/09c9743e-d10d-5569-aeaa-2064a372d89e
-- title:
--   PVert Point Chart
-- statement:
--   Definitions and structural lemmas for PVert Point Chart, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PVertPointChart.lean

import Mathlib
import Definitions.hex_5f.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsVertPointLengthSteps
import Definitions.hex_24.hex_b0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSmallSectionsNonzero
import Definitions.hex_fc.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_CharacterNondegenerate
import Definitions.hex_33.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_PCurveDivVertical
import Definitions.hex_f6.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AvoidRing
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_a5.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_isMultiHomog_X_ea0bbc06efc1
import Theorems.hex_f3.hex_5b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_isMultiHomog_one_62c28c716664
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_0f.hex_f2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionsNonzero_exists_form_of_mem_chartRingZ_b86dab2a6667
import Theorems.hex_54.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionsNonzero_isMultiHomog_mul_50a9cdf7986e
import Theorems.hex_1e.hex_7f.Thm_P2M_GroundTheory_Heights__Heights_Inter_AvoidRing_isMultiHomog_X_cf870dae9c4f
import Theorems.hex_f4.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_Inter_AvoidRing_isMultiHomog_mul_92fa4aba8533
import Theorems.hex_c9.hex_4f.Thm_P2M_GroundTheory_Heights__Heights_Inter_AvoidRing_isMultiHomog_one_6a94195931fa
import Theorems.hex_4e.hex_f0.Thm_P2M_GroundTheory_Heights__Heights_mem_curveRing_46da28e9018f
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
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
namespace GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
namespace VerticalPointChart
variable {T : Type} [Fintype T] {K' : Type} [Field K']
theorem form_X (t : T) : IsMultiHomog (X ⟨(), t⟩ : MRing (fun _ : Unit => T)) (fun _ => 1) := by
  have h := Inter.AvoidRing.isMultiHomog_X (R := ℤ) (ι := fun _ : Unit => T) () t
  convert h using 1
  funext u
  cases u
  simp
theorem form_mul {f g : MRing (fun _ : Unit => T)} {a b : ℕ} (hf : IsMultiHomog f (fun _ => a))
    (hg : IsMultiHomog g (fun _ => b)) : IsMultiHomog (f * g) (fun _ => a + b) :=
  Inter.AvoidRing.isMultiHomog_mul hf hg
theorem form_X_pow (t : T) (n : ℕ) :
    IsMultiHomog ((X ⟨(), t⟩ : MRing (fun _ : Unit => T)) ^ n) (fun _ => n) := by
  induction n with
  | zero => rw [pow_zero]; exact Inter.AvoidRing.isMultiHomog_one
  | succ n ih => rw [pow_succ]; exact form_mul ih (form_X t)
theorem form_add {f g : MRing (fun _ : Unit => T)} {a : ℕ} (hf : IsMultiHomog f (fun _ => a))
    (hg : IsMultiHomog g (fun _ => a)) : IsMultiHomog (f + g) (fun _ => a) := by
  classical
  intro m hm k
  rcases Finset.mem_union.mp (support_add hm) with h | h
  · exact hf m h k
  · exact hg m h k
theorem form_zero (a : ℕ) : IsMultiHomog (0 : MRing (fun _ : Unit => T)) (fun _ => a) := by
  intro m hm
  simp at hm
theorem exists_rep (y : (Σ _ : Unit, T) → K') {t : T} (hyt : y ⟨(), t⟩ ≠ 0) {r : K'}
    (hr : r ∈ chartRingZ y (fun _ => t)) :
    ∃ (e : ℕ) (k : MRing (fun _ : Unit => T)), IsMultiHomog k (fun _ => e) ∧
      r * y ⟨(), t⟩ ^ e = aeval y k := by
  obtain ⟨δ, k, hk, he⟩ :=
    HilbertSamuel.SmallSectionsNonzero.exists_form_of_mem_chartRingZ y (fun _ => t) (fun _ => hyt) hr
  have hδ : δ = fun _ => δ () := funext fun u => by cases u; rfl
  rw [hδ] at hk
  refine ⟨δ (), k, hk, ?_⟩
  rw [he, Fintype.prod_unique]
omit [Fintype T] in

theorem mem_chart (y : (Σ _ : Unit, T) → K') {t : T} (hyt : y ⟨(), t⟩ ≠ 0) (b : curveRing y) :
    (b : K') ∈ chartRingZ y (fun _ => t) :=
  mem_curveRing.mp b.2 (fun _ => t) (fun _ => hyt)
def chartPrime (y : (Σ _ : Unit, T) → K') (t : T) (W : Ideal (MRing (fun _ : Unit => T))) : Set K' :=
  {r | ∃ (d : ℕ) (g : MRing (fun _ : Unit => T)), IsMultiHomog g (fun _ => d) ∧ g ∈ W ∧
    r * y ⟨(), t⟩ ^ d = aeval y g}
theorem chartPrime_add (y : (Σ _ : Unit, T) → K') {t : T} {W : Ideal (MRing (fun _ : Unit => T))} {r r' : K'}
    (hr : r ∈ chartPrime y t W) (hr' : r' ∈ chartPrime y t W) : r + r' ∈ chartPrime y t W := by
  obtain ⟨d, g, hg, hgW, hd⟩ := hr
  obtain ⟨e, g', hg', hg'W, he⟩ := hr'
  have h1 := form_mul (form_X_pow t e) hg
  rw [add_comm e d] at h1
  have h2 : IsMultiHomog (X ⟨(), t⟩ ^ e * g + X ⟨(), t⟩ ^ d * g') (fun _ => d + e) :=
    form_add h1 (form_mul (form_X_pow t d) hg')
  have h3 : X ⟨(), t⟩ ^ e * g + X ⟨(), t⟩ ^ d * g' ∈ W :=
    W.add_mem (W.mul_mem_left _ hgW) (W.mul_mem_left _ hg'W)
  have h4 : (r + r') * y ⟨(), t⟩ ^ (d + e) = aeval y (X ⟨(), t⟩ ^ e * g + X ⟨(), t⟩ ^ d * g') := by
    simp only [map_add, map_mul, map_pow, aeval_X]
    linear_combination (y ⟨(), t⟩ ^ e) * hd + (y ⟨(), t⟩ ^ d) * he
  exact ⟨d + e, _, h2, h3, h4⟩
theorem chartPrime_mul (y : (Σ _ : Unit, T) → K') {t : T} (hyt : y ⟨(), t⟩ ≠ 0)
    {W : Ideal (MRing (fun _ : Unit => T))} {c r : K'} (hc : c ∈ chartRingZ y (fun _ => t))
    (hr : r ∈ chartPrime y t W) : c * r ∈ chartPrime y t W := by
  obtain ⟨d, g, hg, hgW, hd⟩ := hr
  obtain ⟨e, k, hk, hce⟩ := exists_rep y hyt hc
  refine ⟨e + d, k * g, form_mul hk hg, W.mul_mem_left _ hgW, ?_⟩
  rw [map_mul]
  linear_combination (r * y ⟨(), t⟩ ^ d) * hce + (aeval y k) * hd
def chartPrimeB (y : (Σ _ : Unit, T) → K') (t : T) (W : Ideal (MRing (fun _ : Unit => T)))
    (hyt : y ⟨(), t⟩ ≠ 0) : Ideal (curveRing y) where
  carrier := {b | (b : K') ∈ chartPrime y t W}
  add_mem' {a b} ha hb := by
    change ((a : K') + b) ∈ chartPrime y t W
    exact chartPrime_add y ha hb
  zero_mem' := ⟨0, 0, form_zero 0, W.zero_mem, by simp⟩
  smul_mem' c b hb := by
    change ((c : K') * b) ∈ chartPrime y t W
    exact chartPrime_mul y hyt (mem_chart y hyt c) hb
def locSub (y : (Σ _ : Unit, T) → K') (m : Ideal (curveRing y)) (hm : m.IsPrime) : Subring K' where
  carrier := {r | ∃ a b : curveRing y, b ∉ m ∧ (b : K') * r = a}
  mul_mem' {r r'} := by
    rintro ⟨a, b, hb, h⟩ ⟨a', b', hb', h'⟩
    refine ⟨a * a', b * b', fun h'' => (hm.mem_or_mem h'').elim hb hb', ?_⟩
    rw [Subring.coe_mul, Subring.coe_mul]
    linear_combination ((b' : K') * r') * h + (a : K') * h'
  one_mem' := ⟨1, 1, (Ideal.ne_top_iff_one m).mp hm.ne_top, by simp⟩
  add_mem' {r r'} := by
    rintro ⟨a, b, hb, h⟩ ⟨a', b', hb', h'⟩
    refine ⟨a * b' + b * a', b * b', fun h'' => (hm.mem_or_mem h'').elim hb hb', ?_⟩
    rw [Subring.coe_add, Subring.coe_mul, Subring.coe_mul, Subring.coe_mul]
    linear_combination (b' : K') * h + (b : K') * h'
  zero_mem' := ⟨0, 1, (Ideal.ne_top_iff_one m).mp hm.ne_top, by simp⟩
  neg_mem' {r} := by
    rintro ⟨a, b, hb, h⟩
    refine ⟨-a, b, hb, ?_⟩
    rw [Subring.coe_neg]
    linear_combination -h
end VerticalPointChart
end
end GroundTheory.Heights₂.Heights


