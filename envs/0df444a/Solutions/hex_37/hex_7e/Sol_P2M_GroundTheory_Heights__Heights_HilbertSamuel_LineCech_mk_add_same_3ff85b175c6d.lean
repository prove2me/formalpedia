-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_mk_add_same_3ff85b175c6d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:22:04.54424+00:00
-- url     : https://prove2.me/submissions/3d576027-100e-4381-a6db-50720e422fda

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_ed.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftModel
import Definitions.hex_3a.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_LiftModelLineInhabitant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.HilbertSamuel.LineCech
noncomputable section
variable (S : Type) [CommRing S]
variable {S}
variable (S)
variable {S}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.LineCech
theorem _root_.solution {R : Type} [CommRing R] {T : Submonoid R} {M : Type} [AddCommGroup M] [Module R M]
    (a b : M) (t : T) :
    LocalizedModule.mk (a + b) t = LocalizedModule.mk a t + LocalizedModule.mk b t := by
  rw [LocalizedModule.mk_add_mk, ← smul_add, LocalizedModule.mk_cancel_common_left]
end GroundTheory.Heights₂.Heights.HilbertSamuel.LineCech
