-- Prove2me | Definitions.hex_b3.hex_c4.Def_Development_WeilBound_ThetaLifts_LocalTheory_UnramifiedCohomology_UnramifiedDeterminedBySphericalHolds
-- name    : Development_WeilBound_ThetaLifts_LocalTheory_UnramifiedCohomology_UnramifiedDeterminedBySphericalHolds
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-08T00:50:50.435395+00:00
-- url     : https://prove2.me/theorems/b3c4ca08-afaa-52ae-836b-c4fa1af5de9a
-- title:
--   Unramified Determined By Spherical Holds
-- statement:
--   Definitions and structural lemmas for Unramified Determined By Spherical Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/UnramifiedCohomology/UnramifiedDeterminedBySphericalHolds.lean

import Definitions.hex_3c.hex_76.Def_Development_WeilBound_ThetaLifts_LocalTheory_UnramifiedMultiplicityOneProportional
import Definitions.hex_0c.hex_83.Def_Development_WeilBound_ThetaLifts_LocalTheory_UnramifiedCohomology_MemLatWIff
import Definitions.hex_ca.hex_6a.Def_Development_WeilBound_ThetaLifts_TowerModels_LeviAd
import Definitions.hex_89.hex_aa.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_Locrep
import Definitions.hex_7a.hex_2c.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_Vaceigen
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.ThKG.Loc
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKH.Iwas PositivityTheory.ThKG.Tow.Levi
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {B : Base F E} {d d₁ : ℕ} {W : Spc F E d} {W₁ : Spc F E d₁} {H : Plane E d d₁} {i₀ i₁ r s : ℕ} {v : Pl F}
end PositivityTheory.ThKG.Loc
end


