-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.gaG_sum_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:18:17.52086+00:00
-- url     : https://prove2.me/submissions/bd1adc87-2d99-4955-98ab-7c2221efd3bc

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_07.hex_6e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AmplitudeAndVolumeBounds
import Definitions.hex_e3.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliaryNormPrimes
import Definitions.hex_46.hex_07.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_DetMulEqSumProdMulDetSubmatrix
import Definitions.hex_57.hex_58.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_ExponentInequalityNondegenerateMid
import Definitions.hex_8b.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyPacketOfEquivalentStatement
import Theorems.hex_e6.hex_7d.Thm_Formalism_MainNotions_BridgeLemma_norm_pval_le
import Theorems.hex_d4.hex_c6.Thm_Formalism_MainNotions_BridgeLemma_gaG_nonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Classical
variable {D : D7} {large₂ : SizeData₂ D} (X : TermTie D) {u u' : D.what₂.Word} {C1 : ℝ} (Y : LoopTie D large₂ X u u' C1)
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (hF : UnitaryVolumeMass.FormAt D u) {Q : D.s.Pair u u' → Prop} {B : ℝ} (h : RowBound X Y Q B)
    (S : Finset (D.s.Pair u u')) (hS : ∀ p ∈ S, Q p) :
    gaG D * ∑ p ∈ S, ‖D.s.pval p‖ ≤ (D.duS u : ℝ) * B := by
  have h1 : ∑ p ∈ S, ‖D.s.pval p‖ ≤ ∑ p ∈ S, wP X p := Finset.sum_le_sum fun p _ => norm_pval_le X p
  have h2 := hF Y.F0 Y.flag_e_eq_hyperbolic Y.formsAtZero Y.what₂ Y.isRows
  calc gaG D * ∑ p ∈ S, ‖D.s.pval p‖ ≤ gaG D * (massRows D Y.F0 Y.what₂ * dimPi (hc := D.hcW) u * B) :=
        mul_le_mul_of_nonneg_left (h1.trans (h S hS)) (gaG_nonneg D)
    _ = (D.duS u : ℝ) * B := by rw [← h2]; ring
end Formalism.MainNotions.BridgeLemma
