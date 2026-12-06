-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.Bump.at_lin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:38:05.381912+00:00
-- url     : https://prove2.me/submissions/aefc6d0e-52c7-4250-8901-063a70956d6a

import Definitions.hex_29.hex_83.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_TracePiReal
import Definitions.hex_c4.hex_23.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_DictIrr
import Definitions.hex_1a.hex_39.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_TensOfEval
import Definitions.hex_3b.hex_22.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_ArchHeisOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Bump
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open PositivityTheory.ThKG.Loc.Cone
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open scoped Classical
variable {κ : Type} [Fintype κ]
namespace PositivityTheory.ThKG.Loc.Bump
theorem _root_.solution {M N : Type} [AddCommGroup M] [Module (AF F) M] [AddCommGroup N] [Module (AF F) N] (T : M →ₗ[AF F] N) {z : M}
    (h : At (evI F) z) : At (evI F) (T z) := fun u hu => by rw [← map_smul, h u hu, map_zero]
end PositivityTheory.ThKG.Loc.Bump
