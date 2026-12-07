-- Prove2me | solution 1 for GlobalTheory.Core.AtG.BuiltModel.nonempty_cls
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:58:25.355835+00:00
-- url     : https://prove2.me/submissions/08a0384b-45aa-478e-8bc2-41cac5ca311e

import Mathlib
import Definitions.hex_dd.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_BuiltGIntro
import Definitions.hex_93.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsOkPins
import Definitions.hex_f8.hex_14.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelNotMemRowSG
import Definitions.hex_a4.hex_44.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsBuiltAndNot
import Theorems.hex_38.hex_03.Thm_Formalism_ELL_VeluCoordinateMaps_mem
import Theorems.hex_23.hex_af.Thm_Formalism_L2_Col_BasePi_mem
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_bc.hex_96.Thm_GlobalTheory_Core_AtG_builtG_ind
import Theorems.hex_08.hex_7c.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_idx0
import Theorems.hex_15.hex_de.Thm_GlobalTheory_PtTie_PtTieF_base
import Theorems.hex_56.hex_45.Thm_GlobalTheory_PtTie_SecTieF_base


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
theorem _root_.solution {D : D7} {EX : ErrX D} (h : BuiltG D EX) (u : D.what₂.Word) : Nonempty ((D.mem u).C.cls 0) := by
  refine builtG_ind (Q := fun D _ => ∀ u : D.what₂.Word, Nonempty ((D.mem u).C.cls 0)) ?_ h u
  intro B X I l Z _ _ _ _ _ u
  obtain ⟨b⟩ := l.idx0 I.mu0
  have : NeZero (B.R.N 0) := ⟨by have := B.R.m_add_three_le_k; unfold Ranks.N; omega⟩
  obtain ⟨p, -⟩ := exists_ptAt (R := B.R) I.sel (I.tup I.mu0) (I.cst I.mu0) (u := u) (j := 0) (DecoF.base _ _ _ _ _)
  exact ⟨(I.stp u I.mu0 0).cl b p⟩
end GlobalTheory.Core.AtG.BuiltModel
