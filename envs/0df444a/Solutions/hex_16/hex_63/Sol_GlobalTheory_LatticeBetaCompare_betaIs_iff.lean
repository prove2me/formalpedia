-- Prove2me | solution 1 for GlobalTheory.LatticeBetaCompare.betaIs_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T08:03:20.510764+00:00
-- url     : https://prove2.me/submissions/9c299c38-145e-4ca4-81d2-a4222f01857c

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_ad.hex_e5.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_ReflexNormIndexIdeal
import Definitions.hex_13.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsMulMemOfMemSpan
import Definitions.hex_9d.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsCoeEqSpanDetOfIntVecLe
import Definitions.hex_e5.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MultAddMultConjugate
import Theorems.hex_da.hex_36.Thm_GlobalTheory_LatticeBetaCompare_isUnit_detSpan
import Theorems.hex_04.hex_3b.Thm_GlobalTheory_LatticeBetaCompare_span_eq_coeI_iff
import Theorems.hex_c8.hex_b3.Thm_GlobalTheory_LatticeBetaCompare_idealAt_eq
import Theorems.hex_fe.hex_9a.Thm_GlobalTheory_LatticeBetaCompare_idealAt_inter
import Theorems.hex_92.hex_fa.Thm_GlobalTheory_LatticeBetaCompare_coeI_reflexIdeal
import Theorems.hex_e7.hex_53.Thm_GlobalTheory_GenusLatCompare_ln_eq
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_c0.hex_69.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_succ
import Theorems.hex_18.hex_09.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.I2.actE_apply
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_succ
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_zero



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LatticeBetaCompare
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.AdmissibleHarmonicLattice GlobalTheory.IndefiniteRowSideFullHecke.ReflexNormIndexIdeal GlobalTheory.GenusLatCompare
open scoped nonZeroDivisors Pointwise
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable {H : Host E} (Dw : Datum H) {l : Level H} (c : Coeff l)
namespace GlobalTheory.LatticeBetaCompare
theorem _root_.solution (Λ : Lat E n) (β : c.F) : BetaIs (Dw := Dw) c (toGen Λ) β ↔
    ∃ b : 𝓞 c.F, (b : c.F) = β ∧ Ideal.span {b} = reflexIdeal Dw c (latIdeal Λ) := by
  have hu : IsUnit (∏ τ : E →+* ℂ, idealAt c Λ.L τ ^ Dw.mult τ) :=
    IsUnit.prod_iff.2 fun τ _ => by rw [idealAt_eq]; exact ((isUnit_detSpan Λ).map _).pow _
  rw [← span_eq_coeI_iff, coeI_reflexIdeal, BetaIs, ln_eq]
  simp only [idealAt_inter, mul_pow, Finset.prod_mul_distrib]
  exact hu.mul_left_inj
end GlobalTheory.LatticeBetaCompare
