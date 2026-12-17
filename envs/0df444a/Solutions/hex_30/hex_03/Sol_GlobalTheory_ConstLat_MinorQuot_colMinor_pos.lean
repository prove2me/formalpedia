-- Prove2me | solution 1 for GlobalTheory.ConstLat.MinorQuot.colMinor_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T11:39:47.906619+00:00
-- url     : https://prove2.me/submissions/b7cc85bb-accd-447b-8fe6-a5582c3fe189

import Mathlib
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
import Definitions.hex_da.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColumnMinorNormInequality
import Theorems.hex_62.hex_80.Thm_GlobalTheory_ConstLat_MinorQuot_exists_le_colMinor_insert
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_0c.hex_67.Thm_GlobalTheory_ChowHt_IsChowFormInt_pos
import Theorems.hex_a5.hex_be.Thm_GlobalTheory_CompHt_IsImageDeg_pos
import Theorems.hex_55.hex_73.Thm_GlobalTheory_ConstLat_colMinor_empty
import Theorems.hex_c2.hex_fa.Thm_GlobalTheory_ConstLat_le_supN
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_76.hex_12.Thm_GlobalTheory_ProjVar_CxExt_induction
import Theorems.hex_84.hex_28.Thm_GlobalTheory_SS_Smoothening_Cov_empty
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_f4.hex_45.Thm_ReciprocityTheory_PGsh_IsIntegralMat_mulVec
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.WholeFlag GlobalTheory.ConstLat
open scoped Classical
open GlobalTheory GlobalTheory.ConstLat GlobalTheory.ConstLat.MinorQuot
variable {K : Type} [Field K] (w : AbsoluteValue K ℝ) {n g : ℕ} (H : Matrix (Fin n) (Fin g) K)
namespace GlobalTheory.ConstLat.MinorQuot
theorem _root_.solution (hH : Function.Injective H.mulVec) (S : Finset (Fin g)) : 0 < colMinor w H S := by
  induction S using Finset.induction_on with
  | empty => rw [colMinor_empty]; exact one_pos
  | insert i S hi ih =>
    obtain ⟨u, hu1, -, h⟩ := exists_le_colMinor_insert w H S hi ih
    refine lt_of_lt_of_le (mul_pos ih ?_) h
    have hne : H.mulVec u ≠ 0 := by
      intro h0
      have : u = 0 := hH (by rw [h0, Matrix.mulVec_zero])
      rw [this] at hu1
      exact zero_ne_one hu1
    obtain ⟨r, hr⟩ := Function.ne_iff.1 hne
    exact (w.pos hr).trans_le (le_supN w _ r)
end GlobalTheory.ConstLat.MinorQuot
