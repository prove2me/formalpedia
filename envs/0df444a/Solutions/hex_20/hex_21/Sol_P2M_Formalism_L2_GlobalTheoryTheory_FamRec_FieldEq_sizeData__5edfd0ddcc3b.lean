-- Prove2me | solution 1 for P2M_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_sizeData__5edfd0ddcc3b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T12:49:52.267583+00:00
-- url     : https://prove2.me/submissions/4c465b62-e401-448d-acd6-b9251d23b1d4

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
import Theorems.hex_d9.hex_65.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_setting
import Theorems.hex_8d.hex_43.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_eComp5
import Theorems.hex_f4.hex_3f.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_hComp
import Theorems.hex_0d.hex_93.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_count5
import Theorems.hex_1f.hex_fc.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_slopes
import Theorems.hex_06.hex_49.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_slopes_transfer_field_eq
import Theorems.hex_7b.hex_66.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_losses5
import Theorems.hex_8b.hex_3e.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_slopeIneq
import Theorems.hex_4d.hex_95.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_hhBound
import Theorems.hex_6d.hex_3c.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_fParams
import Theorems.hex_2e.hex_c6.Thm_Formalism_HN_slopeIneq
import Theorems.hex_39.hex_f8.Thm_Formalism_LFunctionChainParameters_LatticeToWeightTransfer_Model_setting
import Theorems.hex_ac.hex_cd.Thm_Formalism_LFunctionChainParameters_LatticeToWeightTransfer_Model_slopes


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
theorem _root_.solution (C : Consts) (Xpp : ℝ) (hA : LChain.SizeData₂ A C Xpp) : LChain.SizeData₂ B C Xpp := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := hA
  exact ⟨h.setting C a1, h.div C a2, h.eComp5 C a3, h.hComp C a4, h.count5 C a5, h.slopes C a6, h.slopes_transfer_field_eq C Xpp a7,
    h.losses5 C a8, h.slopeIneq a9, h.hhBound C a10, h.fParams a11⟩
end Formalism.L2.GlobalTheoryTheory.FamRec.FieldEq
