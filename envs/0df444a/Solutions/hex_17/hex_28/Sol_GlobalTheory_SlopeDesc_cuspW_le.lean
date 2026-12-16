-- Prove2me | solution 1 for GlobalTheory.SlopeDesc.cuspW_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T16:53:25.901497+00:00
-- url     : https://prove2.me/submissions/454b5188-b794-4252-9e64-2443ec84d110

import Mathlib
import Definitions.hex_ce.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_La1sqEqOfUnXEq
import Definitions.hex_41.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSecReadingDecreasingIntegerExponents
import Definitions.hex_a9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocalRingTrivSqZeroExt
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
import Definitions.hex_d6.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPnormEq
import Theorems.hex_02.hex_da.Thm_GlobalTheory_SlopeDesc_rdU_mem_holSub
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3f.hex_62.Thm_GlobalTheory_AllWt_mem_cuspW
import Theorems.hex_8b.hex_23.Thm_GlobalTheory_FlatTw_Hol_isSec_modelWt_rdU
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SlopeDesc
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.LamCM Formalism.L2.Pj
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CM GlobalTheory.Frames GlobalTheory.LamT GlobalTheory.OrthoMetric GlobalTheory.SupFull GlobalTheory.CuspUnif GlobalTheory.AllWt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ}
namespace GlobalTheory.SlopeDesc
theorem _root_.solution {U U' : ∀ σ : c.F →+* ℂ, Unf Xo c σ r} {xr : ℝ} (hU : UnifOf U xr) (hU' : UnifOf U' xr)
    (hκ : Nonempty (GlobalTheory.ShFam.KeySec Xo c)) (hpq : 1 ≤ Dw.p + Dw.q) {G : WTZ E} (hG : Decr Dw G) :
    cuspW Xo c U G ≤ cuspW Xo c U' G := fun f hf => by
  rw [mem_cuspW] at hf ⊢
  exact ⟨hf.1, fun σ hσ => rdU_mem_holSub hσ (hU σ hσ).1 (hU' σ hσ).1 hpq (hU σ hσ).2 (hU' σ hσ).2 hf.1
    (GlobalTheory.FlatTw.Hol.isSec_modelWt_rdU E H Dw l Xo c σ r (U' σ) hκ hσ (hU' σ hσ).1 hpq G hG.1 hG.2 f hf.1) (hf.2 σ hσ)⟩
end GlobalTheory.SlopeDesc
