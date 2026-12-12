-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CapScal.capS_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T07:16:44.744858+00:00
-- url     : https://prove2.me/submissions/3f78253f-e689-4ef6-bf9b-e6b882816981

import Mathlib
import Definitions.hex_bd.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_LeviCommutantWordReduction
import Definitions.hex_75.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommutingHeckeCapelliOperators
import Definitions.hex_e9.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ScalarActionFifthReal
import Theorems.hex_a2.hex_c1.Thm_GlobalTheory_CompanionTheory_CapScal_qminor_eq_qdet
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_61.hex_ea.Thm_GlobalTheory_FiltrationEquivalenceRelation_blk
import Theorems.hex_13.hex_42.Thm_GlobalTheory_GKExtLevel_lev
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CapScal
open Polynomial
variable {H : Type} [AddCommGroup H] [Module ℂ H] {n : ℕ}
namespace GlobalTheory.CompanionTheory.CapScal
theorem _root_.solution {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ} (F : Fin n → Fin n → Module.End ℂ V) (lev : Fin n → ℕ)
    (j : ℕ) (u : ℂ) : capS F lev j u = Formalism.REAL.qdet (fun p q => F (blkE lev j p) (blkE lev j q))
      (u + (((blk lev j).card : ℂ) - 1) / 2) :=
  qminor_eq_qdet F _ ((blk lev j).orderEmbOfFin rfl).injective _
end GlobalTheory.CompanionTheory.CapScal
