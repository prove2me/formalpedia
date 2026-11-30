-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.FamRec.FieldEq.s
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:03:40.036404+00:00
-- url     : https://prove2.me/submissions/d1924684-b7be-43bc-9a0c-aa9e13583f16

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
import Theorems.hex_81.hex_51.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_fd
import Theorems.hex_e9.hex_5d.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_fmuN

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
open Formalism.D5 Formalism.RankGapBounds.WeightedMeanData Formalism.LFunctionChainParameters.WeightedSlopeBounds Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.ThickSetMeanBounds Formalism.LFunctionChainParameters.LErr Formalism.LFunctionChainParameters.LHost
open Formalism.L2.GlobalTheoryTheory.FamRec.FieldEq
variable {U0 : Type} [Fintype U0] {W : U0 → Type} [∀ u0, Fintype (W u0)] [∀ u0, Nonempty (W u0)] {Top Top' : Type}
  [Fintype Top] [Fintype Top'] {m f f' : ℕ} {A : Data U0 W Top m f} {B : Data U0 W Top' m f'} {eT : Top ≃ Top'}
  {eF : Fin f ≃ Fin f'}
variable (h : FieldEq A B eT eF)
include h
namespace Formalism.L2.GlobalTheoryTheory.FamRec.FieldEq
theorem _root_.solution (u0 : U0) : A.s u0 = B.s u0 := by unfold Data.s; rw [h.fd, h.fmuN, h.fh]
end Formalism.L2.GlobalTheoryTheory.FamRec.FieldEq
