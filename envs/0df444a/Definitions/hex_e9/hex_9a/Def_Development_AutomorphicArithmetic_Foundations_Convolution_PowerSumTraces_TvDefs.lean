-- Prove2me | Definitions.hex_e9.hex_9a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_TvDefs
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_TvDefs
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-19T02:10:31.52692+00:00
-- url     : https://prove2.me/theorems/e99afebd-0388-50be-b192-31701d8b2f55
-- title:
--   Tv Defs
-- statement:
--   Definitions and structural lemmas for Tv Defs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/PowerSumTraces/TvDefs.lean

import Definitions.hex_f7.hex_f8.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_TwistFactor
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain Filter GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.CuspidalSpectrum GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets GlobalTheory.PRep Formalism.BasicNotions GlobalTheory.CuspRep GlobalTheory.SmGL PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Geo GroundTheory.Global GroundTheory.Global.SemiLocal UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.L1 UpperTheory.ConvolutionTheory.C
open scoped ComplexConjugate Classical InnerProductSpace
namespace UpperTheory.ConvolutionTheory.C
section
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E ≃ₐ[F] E} {n : ℕ} {q : Pl F} {w₀ : PlacesOver E q}
def nsS (T : Ty σ n q w₀) : Finset (Pl F) := T.S.filter fun v => ¬ GM.Split E v
def offN (μ : Measure (normOneGL E n)) [μ.IsHaarMeasure] (T : Ty σ n q w₀) : Submodule ℂ (LL μ) :=
  ⨅ (w : Pl E) (_ : w.under (𝓞 F) ∉ (nsS T : Set (Pl F))), eigL μ w (T.J w) (T.χ w)
def lvN (T : Ty σ n q w₀) (L : GM.Loc σ n q w₀) (v : Pl F) : Subgroup (Gw n (T.mk' v).1) :=
  (L.UE v).map (GM.cmp (T.mk' v))
end
def kerChr {G : Type} [Group G] [TopologicalSpace G] (J : Subgroup G) (χ : G → ℂ) (h : IsChr J χ) : Subgroup G where
  carrier := {x | x ∈ J ∧ χ x = 1}
  one_mem' := by
    have h1 := h.2.2 1 J.one_mem 1 J.one_mem
    have h2 : χ 1 ≠ 0 := fun h0 => by
      have := h.2.1 1 J.one_mem
      rw [h0, norm_zero] at this
      exact zero_ne_one this
    rw [mul_one] at h1
    exact ⟨J.one_mem, mul_left_cancel₀ h2 (by rw [← h1, mul_one])⟩
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨J.mul_mem ha hb, by rw [h.2.2 a ha b hb, ha', hb', one_mul]⟩
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    have h1 := h.2.2 1 J.one_mem 1 J.one_mem
    have h2 : χ 1 ≠ 0 := fun h0 => by
      have := h.2.1 1 J.one_mem
      rw [h0, norm_zero] at this
      exact zero_ne_one this
    rw [mul_one] at h1
    have h3 : χ 1 = 1 := mul_left_cancel₀ h2 (by rw [← h1, mul_one])
    refine ⟨J.inv_mem ha, ?_⟩
    have h4 := h.2.2 a ha a⁻¹ (J.inv_mem ha)
    rwa [mul_inv_cancel, h3, ha', one_mul, eq_comm] at h4
end UpperTheory.ConvolutionTheory.C


