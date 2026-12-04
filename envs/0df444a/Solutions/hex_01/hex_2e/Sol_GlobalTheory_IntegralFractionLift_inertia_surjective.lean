-- Prove2me | solution 1 for GlobalTheory.IntegralFractionLift.inertia_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T15:51:57.926065+00:00
-- url     : https://prove2.me/submissions/4134bd3f-890b-4161-b66a-10e2119424ef

import Mathlib
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_3c.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralOfForall
import Theorems.hex_36.hex_a6.Thm_GlobalTheory_IntegralFractionLift_exists_lift
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_c8.hex_11.Thm_GlobalTheory_SecAff_exists_lift
import Theorems.hex_1c.hex_e2.Thm_GlobalTheory_SmallExtLift_exists_lift
import Theorems.hex_91.hex_6c.Thm_GlobalTheory_SmoothDescent_exists_lift
import Theorems.hex_f1.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TWO_exists_lift


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open scoped Pointwise
open GlobalTheory GlobalTheory.IntegralFractionLift
namespace GlobalTheory.IntegralFractionLift
theorem _root_.solution : ∀ (R K Ω : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
    (V : ValuationSubring Ω), GlobalTheory.Published.AbVarRed.IsAbove R K (ValuationSubring.toSubring V) →
    ∀ (L : IntermediateField K Ω) [FiniteDimensional K ↥L] [IsGalois K ↥L],
    ∀ τ ∈ GlobalTheory.Published.AbVarRed.inertia K (ValuationSubring.comap V (algebraMap (↥L) Ω)),
      ∃ σ ∈ GlobalTheory.Published.AbVarRed.inertia K V,
        ∀ (y : ↥L), (σ : Ω → Ω) (↑y : Ω) = (↑((τ : ↥L → ↥L) y) : Ω) := by
  intro R K Ω _ _ _ _ _ _ _ _ _ V _ L _ _ τ hτ
  exact exists_lift V L τ hτ
end GlobalTheory.IntegralFractionLift
