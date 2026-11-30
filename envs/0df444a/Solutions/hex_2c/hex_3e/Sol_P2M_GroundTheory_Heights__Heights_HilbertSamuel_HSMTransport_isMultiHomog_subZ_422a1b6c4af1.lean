-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_HSMTransport_isMultiHomog_subZ_422a1b6c4af1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:42:46.313103+00:00
-- url     : https://prove2.me/submissions/514b3ace-fe8c-47bf-85f3-d13e2368257e

import Mathlib
import Definitions.hex_8d.hex_72.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_StepTStB
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_ff.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsHSMTransport
import Definitions.hex_24.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKrullDimMatAct
import Definitions.hex_d7.hex_8c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PHSMTransport
import Theorems.hex_20.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_HSMTransport_isHomogeneous_subZ_f332c192b3cd
import Theorems.hex_88.hex_da.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_HSMTransport_blk_isMultiHomog_iff_753467061c1a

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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M MeasureTheory Filter Topology
open scoped ComplexConjugate
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.HSMTransport
variable {κ : Type} [Fintype κ]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.HSMTransport
theorem _root_.solution (M : Ix κ → Ix κ → ℤ) {f : MRing (GlobalTheory κ)} {a : Unit → ℕ}
    (h : IsMultiHomog (ι := GlobalTheory κ) f a) : IsMultiHomog (ι := GlobalTheory κ) (subZ M f) a :=
  (blk_isMultiHomog_iff _ _).2 (isHomogeneous_subZ M ((blk_isMultiHomog_iff _ _).1 h))
end GroundTheory.Heights₂.Heights.HilbertSamuel.HSMTransport
