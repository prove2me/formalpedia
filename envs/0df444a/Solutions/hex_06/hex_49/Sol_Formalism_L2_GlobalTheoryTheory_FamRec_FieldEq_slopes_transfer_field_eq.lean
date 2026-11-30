-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.FamRec.FieldEq.slopes_transfer_field_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:59:54.054967+00:00
-- url     : https://prove2.me/submissions/ed9e0a28-600d-4d47-a5ad-e08af361e00b

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
import Theorems.hex_e9.hex_5d.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_fmuN
import Theorems.hex_66.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_fmuMaxN
import Theorems.hex_eb.hex_d6.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_fmuM
import Theorems.hex_00.hex_ca.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_fmuMaxM
import Theorems.hex_ad.hex_ed.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_fGa
import Theorems.hex_cc.hex_20.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_Ee
import Theorems.hex_11.hex_8b.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_Lo5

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
theorem _root_.solution (C : Consts) (Xpp : ℝ) (hA : QuotientSlopeBoundsWith A C Xpp) : QuotientSlopeBoundsWith B C Xpp := by
  intro u0 u
  have h1 := hA u0 u
  rw [h.fmuMaxN, h.fmuMaxM, h.fGa, h.fFo, h.Ee, h.B0, h.fmuM, h.Lo5, h.fmuN] at h1
  exact h1
end Formalism.L2.GlobalTheoryTheory.FamRec.FieldEq
