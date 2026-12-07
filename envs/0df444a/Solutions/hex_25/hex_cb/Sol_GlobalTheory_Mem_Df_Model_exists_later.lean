-- Prove2me | solution 1 for GlobalTheory.Mem.Df.Model.exists_later
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:24:38.028107+00:00
-- url     : https://prove2.me/submissions/c26a7d69-1a84-4e67-a79b-0dd50fc4b0cf

import Mathlib
import Definitions.hex_69.hex_87.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SameForm
import Definitions.hex_93.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsOkPins
import Definitions.hex_40.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteDetermining
import Definitions.hex_a8.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResCharConj
import Definitions.hex_2e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevOkTwists
import Definitions.hex_9b.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNonnegShaOK
import Definitions.hex_8b.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyNStageProvisional
import Definitions.hex_78.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPrimeWindow
import Definitions.hex_53.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteBaseDataAdmissible
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_bb.hex_e4.Def_Formalism_LocalToGlobal_Columns_RowFormsNZ
import Definitions.hex_f0.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NontrivialReferenceForms
import Theorems.hex_9c.hex_ba.Thm_Formalism_HC_Der_eta
import Theorems.hex_fa.hex_71.Thm_GlobalTheory_MemN_goodChi
import Theorems.hex_5a.hex_e0.Thm_GlobalTheory_MemN_nonempty_nStage_provisional
import Theorems.hex_54.hex_45.Thm_GlobalTheory_Mem_Col2_TrueColsTest_ipC_herm
import Theorems.hex_dc.hex_77.Thm_GlobalTheory_Mem_Col2_TrueColsTest_ipC_pos
import Theorems.hex_8e.hex_b0.Thm_GlobalTheory_Mem_DivInhab_exists_divStage
import Theorems.hex_1e.hex_53.Thm_GlobalTheory_Mem_GJInhab_nonempty_stage
import Theorems.hex_30.hex_51.Thm_GlobalTheory_Mem_SStageInhab_nonempty_sStage
import Theorems.hex_2d.hex_a7.Thm_GlobalTheory_Mem_StagesInhab_ipC_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.RowsRestModel
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Df GlobalTheory.Mem.Df.Model
attribute [local instance] GlobalTheory.Mem.Col2.starE
variable {B : Base} {X : PreX B.toPre} (I : TC B X) (l : I.Laws) (hX : B.fields.Ok)
namespace GlobalTheory.Mem.Df.Model
theorem _root_.solution (hB : StagesInhab.HasLetters B.toPre) (Rw : RowsDef I l hX) : ∃ Z : TC.Later B (I.cols l), Z.W = Rw.W := by
  obtain ⟨Del, letter, hD, hinj, gap, hu⟩ := hB
  obtain ⟨N⟩ := GlobalTheory.MemN.nonempty_nStage_provisional B _ Rw.W (fun _ _ _ => 1) Rw.std.sha (fun j w _ _ => Rw.std.eta j w)
    (Or.inl (GlobalTheory.MemN.goodChi _ _))
  obtain ⟨V, -⟩ := DivInhab.exists_divStage B _ Rw.W
  obtain ⟨S⟩ := SStageInhab.nonempty_sStage B _ Rw.W Del hD gap letter hinj hu
    (fun u x _ y _ => TrueColsTest.ipC_herm l u x y) (fun u x hx h => TrueColsTest.ipC_pos l u x hx h)
    (by rw [Rw.std.drows]; exact Nat.zero_le _)
  obtain ⟨G⟩ := GJInhab.nonempty_stage B (I.cols l)
  exact ⟨⟨Rw.W, V, S, N, G⟩, rfl⟩
end GlobalTheory.Mem.Df.Model
