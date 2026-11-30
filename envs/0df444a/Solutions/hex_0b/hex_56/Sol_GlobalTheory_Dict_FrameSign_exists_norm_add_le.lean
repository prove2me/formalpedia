-- Prove2me | solution 1 for GlobalTheory.Dict.FrameSign.exists_norm_add_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:51:17.458556+00:00
-- url     : https://prove2.me/submissions/995547c8-748f-4443-94df-37cfef4c93af

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_73.hex_b3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnChartAsm
import Definitions.hex_57.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianFormAtFrameLaws
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_78.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_TripleProductTorusPeriodicBounded
import Definitions.hex_79.hex_90.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AnalyticFibrePrincipalBundleSignEq
import Theorems.hex_d1.hex_ef.Thm_GlobalTheory_IsLatticeEmb_finite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.FrameSign
open GlobalTheory.CubeValues GlobalTheory.SelfCube
namespace GlobalTheory.Dict.FrameSign
theorem _root_.solution {g : ℕ} (Λ : AddSubgroup (Fin g → ℂ))
    (h : Submodule.span ℝ (Λ : Set (Fin g → ℂ)) = ⊤) :
    ∃ R : ℝ, ∀ z : Fin g → ℂ, ∃ l ∈ (Λ : Set (Fin g → ℂ)), ‖z + l‖ ≤ R := by
  obtain ⟨s, hs, hsp, hli⟩ := exists_linearIndependent ℝ (Λ : Set (Fin g → ℂ))
  haveI : Finite s := hli.finite
  haveI : Fintype s := Fintype.ofFinite s
  let b : Module.Basis s ℝ (Fin g → ℂ) := Module.Basis.mk hli (by rw [Subtype.range_coe, hsp, h])
  have hb : Submodule.span ℤ (Set.range b) ≤ Λ.toIntSubmodule := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [Module.Basis.mk_apply]
    exact hs i.2
  refine ⟨∑ i, ‖b i‖, fun z => ⟨-(ZSpan.floor b z : Fin g → ℂ), Λ.neg_mem (hb (ZSpan.floor b z).2), ?_⟩⟩
  rw [← sub_eq_add_neg, ← ZSpan.fract_apply]
  exact ZSpan.norm_fract_le b z
end GlobalTheory.Dict.FrameSign
