-- Prove2me | solution 1 for PositivityTheory.Xgn.TestGroupPoint.exists_alpha
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:49:12.424373+00:00
-- url     : https://prove2.me/submissions/1ea9d319-8bb6-4f96-8f37-37c599e161af

import Mathlib
import Definitions.hex_af.hex_cd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_IsDerAt0
import Definitions.hex_81.hex_ef.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ExtTensor
import Definitions.hex_25.hex_07.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatBcTors
import Definitions.hex_e0.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueTangentDualNumberStatement
import Definitions.hex_1b.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsDenominatorRegular
import Definitions.hex_6a.hex_20.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ValAtSpecMap
import Theorems.hex_01.hex_c1.Thm_PositivityTheory_Xgn_TestGroupPoint_liftSurj_apply
import Theorems.hex_3a.hex_ce.Thm_PositivityTheory_Xgn_TestGroupPoint_qhom_surj
import Theorems.hex_7a.hex_23.Thm_PositivityTheory_Xgn_TestGroupPoint_qhom_eq_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.Num.FamEx
noncomputable section
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TestGroupPoint
namespace PositivityTheory.Xgn.TestGroupPoint
theorem _root_.solution {E : Type} [Field E] [NumberField E] (N p m : ℕ) (hm : 1 ≤ m) :
    ∃ α : TorsT E N p →* TorsT E N (p ^ m), ∀ x, α (qmk p x) = qmk (p ^ m) (p ^ (m - 1) • x) := by
  refine ⟨liftSurj (qhom N p) (qhom_surj _ _) ((qhom N (p ^ m)).comp
    (AddMonoidHom.toMultiplicative (nsmulAddMonoidHom (p ^ (m - 1))))) fun z hz => ?_, fun x => ?_⟩
  · obtain ⟨z', hz'⟩ := (qhom_eq_one N p (Multiplicative.toAdd z)).1 hz
    refine (qhom_eq_one N (p ^ m) (p ^ (m - 1) • Multiplicative.toAdd z)).2 ⟨z', ?_⟩
    rw [hz', smul_smul, ← pow_succ, Nat.sub_add_cancel hm]
  · exact liftSurj_apply (qhom N p) _ _ _ (Multiplicative.ofAdd x)
end PositivityTheory.Xgn.TestGroupPoint
