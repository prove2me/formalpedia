-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreSectionLift_hyps_inhabited_a36a7509774d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:48:29.486124+00:00
-- url     : https://prove2.me/submissions/293ff7e7-babc-4b22-b183-1c97f607e5dd

import Mathlib
import Definitions.hex_ed.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftModel
import Definitions.hex_39.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenOnFibres
import Definitions.hex_70.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFibreSectionLift
import Theorems.hex_20.hex_47.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_cechC_one_subsingleton_d39e1fac166f
import Theorems.hex_78.hex_58.Thm_P2M_GroundTheory_Heights__Heights_unitPoint_isArithVar_bee5c872afd6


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
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace FibreSectionLift
theorem _root_.solution :
    IsArithVar (mCoordIdeal (ι := PtIdx) unitPoint) (0 + 1) ∧ Nat.Prime 2 ∧
      Subsingleton (KH.cechHc PtIdx (KH.quotPart (ZMod 2) (fibreIdeal (ι := PtIdx) 2 unitPoint))
        (fun _ => (1 : ℤ)) 1) := by
  refine ⟨unitPoint_isArithVar, Nat.prime_two, ?_⟩
  have := cechC_one_subsingleton (ZMod 2)
    (MRingOver (ZMod 2) PtIdx ⧸ fibreIdeal (ι := PtIdx) 2 unitPoint)
  refine ⟨fun a b => ?_⟩
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  rw [Subsingleton.elim a b]
end FibreSectionLift
end GroundTheory.Heights₂.Heights.HilbertSamuel
