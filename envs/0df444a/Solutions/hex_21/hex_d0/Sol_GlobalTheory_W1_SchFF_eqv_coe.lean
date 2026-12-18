-- Prove2me | solution 1 for GlobalTheory.W1.SchFF.eqv_coe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T01:21:26.895481+00:00
-- url     : https://prove2.me/submissions/bbae4f72-eaf4-4eab-a269-1c6ab5133ccb

import Mathlib
import Definitions.hex_63.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_KaehlerOneFormsToExtensionDeRhamMulSelf
import Definitions.hex_d9.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAffCoverSpec
import Definitions.hex_d7.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDimensionalOfFiniteSubringFractionStatement
import Definitions.hex_60.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralClosureOfFiniteMapIntegrallyClosedSubrinStatement
import Definitions.hex_1a.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FormallyUnramifiedDifferentialsSpan
import Definitions.hex_5f.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntegrallyClosedSectionsOfSmoothComplexStatement
import Definitions.hex_7d.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteEtaleFunctionFieldIntegralClosureDifferent
import Theorems.hex_5c.hex_cd.Thm_GlobalTheory_NormSum_Pair_eqv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.W1 GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
noncomputable section
open GlobalTheory GlobalTheory.W1 GlobalTheory.W1.SchFF
namespace GlobalTheory.W1.SchFF
theorem _root_.solution {A K σ : Type} [CommRing A] [CommRing K] [SetLike σ K] [SubringClass σ K] (g : A →+* K)
    (hg : Function.Injective g) (S : σ) (hS : ∀ y, y ∈ S ↔ ∃ f, g f = y) (a : A) :
    ((eqv g hg S hS a : S) : K) = g a := rfl
end GlobalTheory.W1.SchFF
