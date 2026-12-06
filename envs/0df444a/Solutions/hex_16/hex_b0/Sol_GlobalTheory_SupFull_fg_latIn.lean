-- Prove2me | solution 1 for GlobalTheory.SupFull.fg_latIn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:47:40.248129+00:00
-- url     : https://prove2.me/submissions/d528de0d-2e03-4283-b0c6-dd6937e911dd

import Mathlib
import Definitions.hex_62.hex_f4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_KappaLatticeEvaluation
import Definitions.hex_2d.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmulShortNonneg
import Definitions.hex_45.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMetricOfIsOrtho
import Definitions.hex_a3.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BddMemSpanShortGen
import Definitions.hex_1f.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FgIntOfForallIsIntegral
import Definitions.hex_d5.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDetNeZeroEvalFrNeZero
import Definitions.hex_30.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGoodCmPtFrPolyNeZero
import Definitions.hex_84.hex_76.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsRankOneCuspLatticeDataOfPrincipal
import Definitions.hex_91.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CuspFormsFiniteDimensionalOfGoodEmb
import Definitions.hex_b5.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MemHolSubIff
import Definitions.hex_82.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CongrOfDvdModulus
import Definitions.hex_78.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsHermCoordOfDatum
import Definitions.hex_5c.hex_72.Def_Formalism_LocalToGlobal_ProjectiveLattices_DatProofs
import Definitions.hex_16.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmulNonnegOfPow
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_88.hex_51.Thm_GlobalTheory_fg_of_integral_functionals
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.MainNotions Formalism.BasicNotions
open GlobalTheory.IndefiniteRowSideFullHecke.KappaLatticeEvaluation
open GlobalTheory GlobalTheory.SupFull
variable {K : Type} [Field K] [NumberField K] {R : Type} [CommRing R] [Algebra K R] [Algebra (𝓞 K) R]
  [IsScalarTower (𝓞 K) K R]
namespace GlobalTheory.SupFull
theorem _root_.solution (C : Submodule K R) [FiniteDimensional K C] (Vs : HeightOneSpectrum (𝓞 K) → Set (R → EReal))
    (hV : ∀ la, ∀ v ∈ Vs la, IsVal la v)
    (h : ∀ x ∈ C, x ≠ 0 → ∃ (K' : Type) (_ : Field K') (_ : NumberField K') (_ : Algebra K K') (φ : R →ₗ[K] K'),
      φ x ≠ 0 ∧ ∀ y ∈ C, (∀ la, ∀ v ∈ Vs la, 0 ≤ v y) → IsIntegral ℤ (φ y)) : (latIn C Vs hV).FG := by
  refine Submodule.FG.map _ (GlobalTheory.fg_of_integral_functionals K C _ fun x hx => ?_)
  obtain ⟨K', _, _, _, φ, h0, h1⟩ := h x.1 x.2 fun e => hx (Subtype.ext e)
  exact ⟨K', inferInstance, inferInstance, inferInstance, φ ∘ₗ C.subtype, h0, fun y hy => h1 y.1 y.2 hy⟩
end GlobalTheory.SupFull
