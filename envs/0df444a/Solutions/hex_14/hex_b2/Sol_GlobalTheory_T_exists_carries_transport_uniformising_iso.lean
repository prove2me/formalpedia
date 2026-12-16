-- Prove2me | solution 1 for GlobalTheory.T.exists_carries_transport_uniformising_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T13:36:52.741698+00:00
-- url     : https://prove2.me/submissions/59cbac69-28c0-4f71-b799-4b3ee24e7f63

import Mathlib
import Definitions.hex_fa.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCarriesTransportUniformisingIso
import Mathlib
import Definitions.hex_31.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsLeadOfUnif
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_08.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SeriesFrame
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
import Definitions.hex_cf.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCarriesTransportUniformisingIsoStatement
import Theorems.hex_0a.hex_cd.Thm_GlobalTheory_Mum_Trait_exists_carries
import Theorems.hex_b9.hex_6f.Thm_GlobalTheory_ZH_ParTranslate_exists_carries


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] (D : DegData R (maximalIdeal R)) (C : LabCover D) (W : Type) [CommRing W] [IsDomain W] [IsLocalRing W] (T : Trait C W) (k : ℕ) (u : W) (σ' : H0 T.U.LG.L k), ∃ σ'' : SecK C.P.L.L T.β k, T.Carries u σ' σ'' := by
  first | exact @GlobalTheory.Mum.Trait.exists_carries | exact GlobalTheory.Mum.Trait.exists_carries | (intros; apply GlobalTheory.Mum.Trait.exists_carries <;> assumption)
end _root_.GlobalTheory.T
