-- Prove2me | solution 1 for Formalism.L2.S.S7.ZsCovInf.umat_ofInUJ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:56:01.965726+00:00
-- url     : https://prove2.me/submissions/0cc532eb-7218-4c5b-812d-a21a24011e46

import Definitions.hex_36.hex_24.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_MeasLev
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_19.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_ZsCovInf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Matrix Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.S7 Formalism.L2.S.S7.ZsCovInf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {n : ℕ} (ε : Fin n → Bool)
namespace Formalism.L2.S.S7.ZsCovInf
theorem _root_.solution {C : Matrix (Fin n) (Fin n) ℂ} (h : Cᴴ * Formalism.REAL.Jm ε * C = Formalism.REAL.Jm ε) :
    PI.CdHaarScale.umat (ofInUJ ε h) = C := rfl
end Formalism.L2.S.S7.ZsCovInf
