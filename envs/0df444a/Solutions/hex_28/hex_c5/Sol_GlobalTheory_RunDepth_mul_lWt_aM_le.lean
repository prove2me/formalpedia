-- Prove2me | solution 1 for GlobalTheory.RunDepth.mul_lWt_aM_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:14:19.526022+00:00
-- url     : https://prove2.me/submissions/bd2865bc-87af-4f31-80e8-dd2279811cb7

import Mathlib
import Definitions.hex_83.hex_42.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmQuadraticFormEqAlternatingForm
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_18.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MulRowsScaledWeightLeKappaRows
import Theorems.hex_d9.hex_a9.Thm_GlobalTheory_RunDepth_mul_toNat_fdiv_le
import Theorems.hex_a9.hex_6a.Thm_GlobalTheory_RunDepth_gapZ_nonneg_of_antitone
import Theorems.hex_83.hex_95.Thm_GlobalTheory_RunDepth_mul_ofGaps_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.DIV Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.L2.Indef.Tree.DepthCond Formalism.DivisionValues Formalism.EigenvalueLevelCeiling
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff)
open ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF (AvFSt HTFSt UpFSt)
open GlobalTheory.RunDepth GlobalTheory.CharDepth
open GlobalTheory GlobalTheory.RunDepth
namespace GlobalTheory.RunDepth
theorem _root_.solution (D : D7) {j : ℕ} (ka : WeightFamilies.Wt D j) (T nW : ℕ) (hW : Even nW) (τ : D.what₂.Tau)
    (i : Fin (D.R.sigW j).2) : T * (lWt D ka T nW hW).aM τ i ≤ ka.aM τ i := by
  refine mul_ofGaps_le T (lGapM D ka T τ) (ka.aM τ) (fun i => ?_) i
  have h0 := gapZ_nonneg_of_antitone (ka.aM_anti τ) i
  unfold lGapM WeightAlgebra.Tp
  split_ifs with h
  · exact mul_toNat_fdiv_le _ _ _ _ h0 le_rfl
  · refine mul_toNat_fdiv_le _ _ _ _ h0 ?_
    unfold WeightAlgebra.gapZ
    rw [dif_neg h]
    linarith
end GlobalTheory.RunDepth
