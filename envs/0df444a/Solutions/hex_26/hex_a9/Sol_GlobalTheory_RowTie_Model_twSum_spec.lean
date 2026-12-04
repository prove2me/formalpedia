-- Prove2me | solution 1 for GlobalTheory.RowTie.Model.twSum_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:41:36.453427+00:00
-- url     : https://prove2.me/submissions/bd9a4943-79ad-4562-ae58-cca2db77734e

import Mathlib
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RankOneUnitary
import Definitions.hex_db.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Mono0OfLpDimEqOne
import Definitions.hex_27.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivOfMapEq
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Definitions.hex_cc.hex_f7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlacesOverNcardOfSplitInj
import Definitions.hex_0a.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NotIsobaricRigid
import Theorems.hex_fb.hex_f9.Thm_GlobalTheory_WeilDeligne_WD_frobEig_lpSum
import Theorems.hex_45.hex_04.Thm_GlobalTheory_WeilDeligne_WD_frobEig_tw
import Theorems.hex_25.hex_d6.Thm_GlobalTheory_WeilDeligne_WD_frobEig_zero
import Theorems.hex_83.hex_b6.Thm_GlobalTheory_WeilDeligne_WD_lpZero_unr
import Theorems.hex_42.hex_40.Thm_GlobalTheory_WeilDeligne_WD_unr_sum
import Theorems.hex_4e.hex_cd.Thm_GlobalTheory_WeilDeligne_WD_unr_tw


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RowTie GlobalTheory.RowTie.Model
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
open GlobalTheory.WeilDeligne GlobalTheory.ThetaExh
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R}
variable (N : NData R H what₂) [IsEmpty N.Loc] (A₀ : NAut N)
    (τ : ∀ k, Fb (H.g k) (H.g_prime k) →* ℂ) (γ : Fin 2 → PlE H → G H.E N.Om)
namespace GlobalTheory.RowTie.Model
theorem _root_.solution (w : PlE H) (L : List ((Σ a : ℕ, (wdAut N A₀ τ γ).CG a) × ℝ)) :
    WD.unr (twSum N (wdAut N A₀ τ γ) L w) ∧
      WD.frobEig (twSum N (wdAut N A₀ τ γ) L w) = ((L.map (ev w) : List ℂ) : Multiset ℂ) := by
  induction L with
  | nil => exact ⟨WD.lpZero_unr, WD.frobEig_zero⟩
  | cons p L ih =>
    have e : twSum N (wdAut N A₀ τ γ) (p :: L) w =
      WD.lpSum (WD.lpTw (sg N p.1.2.1 w) p.2) (twSum N (wdAut N A₀ τ γ) L w) := rfl
    rw [e]
    refine ⟨(WD.unr_sum _ _).2 ⟨(WD.unr_tw _ _).2 (sg_spec N _ w).1, ih.1⟩, ?_⟩
    refine (WD.frobEig_lpSum _ _).trans ?_
    refine (congrArg₂ (· + ·) ((WD.frobEig_tw _ _ (sg_spec N _ w).1).trans
      (congrArg _ (sg_spec N _ w).2.1)) ih.2).trans ?_
    rfl
end GlobalTheory.RowTie.Model
