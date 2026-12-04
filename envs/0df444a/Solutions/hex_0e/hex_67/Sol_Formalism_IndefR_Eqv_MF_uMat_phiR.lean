-- Prove2me | solution 1 for Formalism.IndefR.Eqv.MF.uMat_phiR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T16:32:21.360405+00:00
-- url     : https://prove2.me/submissions/6b29c6fc-7cab-45f2-ab80-e2b9de2fe344

import Definitions.hex_86.hex_03.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_LevelA
import Definitions.hex_01.hex_cf.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_MeasUpq
import Definitions.hex_1a.hex_d4.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_MeasFr
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open Formalism Formalism.IndefR Formalism.IndefR.Eqv Formalism.IndefR.Eqv.MF
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D}
set_option quotPrecheck false in
local notation "ρv" v => (Formalism.L2.Host.tauPl D).symm v
namespace Formalism.IndefR.Eqv.MF
theorem _root_.solution (F : FrA V) (v : InfinitePlace D.host.F)
    (b : UpqT (V.sig (tauE D (ρv v))).1 (V.sig (tauE D (ρv v))).2) :
    (uMat (phiR F v b) : Matrix (Fin V.rank) (Fin V.rank) ℂ) = (UpqT.mat b).submatrix (F.e (ρv v)) (F.e (ρv v)) := by
  show reindex _ _ (UpqT.mat b) = _
  rw [reindex_apply, Equiv.symm_symm]
end Formalism.IndefR.Eqv.MF
