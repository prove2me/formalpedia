-- Prove2me | solution 1 for GlobalTheory.Core.AtG.BuiltModel.exists_builtG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:38:39.631006+00:00
-- url     : https://prove2.me/submissions/b31fe069-cf87-474f-9798-8b4f6cc75756

import Mathlib
import Definitions.hex_dd.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_BuiltGIntro
import Definitions.hex_93.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsOkPins
import Definitions.hex_f8.hex_14.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelNotMemRowSG
import Definitions.hex_a4.hex_44.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsBuiltAndNot
import Theorems.hex_ae.hex_3b.Thm_GlobalTheory_Core_AtG_BuiltModel_builtG_errOf
import Theorems.hex_2b.hex_fe.Thm_GlobalTheory_KerT_JetsInhab_exists_colIn_jets
import Theorems.hex_6d.hex_29.Thm_GlobalTheory_Mem_Col2_TrueColsTest_later
import Theorems.hex_8a.hex_d5.Thm_GlobalTheory_Mem_Col2_TrueColsTest_laws


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.ThetaMove GlobalTheory.IndefiniteRowSideFullHecke.IndexExponentDegree GlobalTheory.Mem GlobalTheory.Mem.Col2
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.AtG GlobalTheory.Core.AtG.BuiltModel
attribute [local instance] GlobalTheory.Mem.Col2.starE
variable {B : GlobalTheory.Mem.Base} {X : PreX B.toPre}
namespace GlobalTheory.Core.AtG.BuiltModel
theorem _root_.solution : ∃ (D : D7) (EX : ErrX D), BuiltG D EX := by
  obtain ⟨B, X, I, hL, h, hJ⟩ := GlobalTheory.KerT.JetsInhab.exists_colIn_jets
  obtain ⟨Z⟩ := TrueColsTest.later (TrueColsTest.laws (I := I) h) hL
  exact ⟨_, _, builtG_errOf I h hJ _ Z⟩
end GlobalTheory.Core.AtG.BuiltModel
