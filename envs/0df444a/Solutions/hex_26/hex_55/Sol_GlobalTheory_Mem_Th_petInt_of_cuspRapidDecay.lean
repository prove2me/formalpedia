-- Prove2me | solution 1 for GlobalTheory.Mem.Th.petInt_of_cuspRapidDecay
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T22:56:37.064561+00:00
-- url     : https://prove2.me/submissions/f638bc70-a11f-43c5-9346-3c5faa81ac48

import Mathlib
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_8d.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteVolumeAdelicUnitaryQuotient
import Definitions.hex_84.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PetIntOfCuspRapidDecay
import Theorems.hex_70.hex_b9.Thm_GlobalTheory_CuspDecay_integrableOn_star_mul
import Theorems.hex_59.hex_07.Thm_GlobalTheory_Mem_VolFin_finVol


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Th
namespace GlobalTheory.Mem.Th
theorem _root_.solution (hP : GlobalTheory.Published.CuspRapidDecay) (D : D7) : PetInt D :=
  fun _ hθ _ μ 𝓕 hq _ _ hψ hφ =>
    GlobalTheory.CuspDecay.integrableOn_star_mul hP GlobalTheory.Mem.VolFin.finVol hθ μ 𝓕 hq.1 hq.2 hψ hφ.1 hφ.2
end GlobalTheory.Mem.Th
