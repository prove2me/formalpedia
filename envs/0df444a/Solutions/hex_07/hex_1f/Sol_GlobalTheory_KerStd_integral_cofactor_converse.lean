-- Prove2me | solution 1 for GlobalTheory.KerStd.integral_cofactor_converse
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:38:28.160597+00:00
-- url     : https://prove2.me/submissions/72074d4d-8efb-485e-8413-4d3f0513b8ce

import Mathlib
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_StdBases
import Definitions.hex_82.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BeData
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_e5.hex_79.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementB
import Definitions.hex_49.hex_60.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionHypothesesOfLevelOne
import Definitions.hex_47.hex_d4.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_OneLetterJetKernel
import Definitions.hex_10.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIntegralOrbitSeries
import Theorems.hex_d4.hex_81.Thm_GlobalTheory_KerStd_CofactorConverse_exists_cofactor
import Theorems.hex_f9.hex_7a.Thm_Formalism_MainNotions_DIV_Bridge_OneLetterJetKernel_hasSubst_CX
import Theorems.hex_ba.hex_5b.Thm_Formalism_MainNotions_DIV_Bridge_OneLetterJetKernel_hasSubst_jetLogG
import Theorems.hex_e9.hex_13.Thm_Formalism_MainNotions_DIV_Bridge_OneLetterJetKernel_jetLogG_eq_entLog


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open GlobalTheory GlobalTheory.KerStd
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.KerStd Classical
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.D (F1 F2 OwOK TrDual addC thetaInZ sumE)
open Formalism.InvariantFactorPaths.G7 (UnrOK IsLawOfLog cob)
namespace GlobalTheory.KerStd
theorem _root_.solution : ∀ (Lc : product_zeroth_first_parts.Loc) (ep : ℂ_[Lc.l]) (σ : MaximalUnramifiedExtension Lc.l →+* MaximalUnramifiedExtension Lc.l) (F be0 : MvPowerSeries (Fin 2) (MaximalUnramifiedExtension Lc.l)) (om oms : Fin (Lc.d / 2) → MaximalUnramifiedExtension Lc.l) (ζ : MaximalUnramifiedExtension Lc.l), BeData Lc.l Lc.d σ F be0 om oms ζ → OrbitPlaces.OrbitThetaExpansion Lc ep (-1) (beOf Lc.l Lc.d σ be0 om oms ζ) → ∃ U0 : MvPowerSeries (Bool × Fin (Lc.d / 2) × Fin Lc.N0 × Fin Lc.N1) ℂ_[Lc.l], Formalism.DworkPowerSeriesWeights.Integral U0 ∧ (MvPowerSeries.subst (fun v : ZMod Lc.d × Fin Lc.N0 × Fin Lc.N1 => (MvPowerSeries.C ep * MvPowerSeries.X v : MvPowerSeries (ZMod Lc.d × Fin Lc.N0 × Fin Lc.N1) ℂ_[Lc.l])) Lc.Th : MvPowerSeries (ZMod Lc.d × Fin Lc.N0 × Fin Lc.N1) ℂ_[Lc.l]) = thetaInZ (d := Lc.d) Lc.l (MaximalUnramifiedExtension Lc.l).subtype σ om oms (Formalism.DworkPowerSeriesWeights.mvExp (-(sumE (MvPowerSeries.map (MaximalUnramifiedExtension Lc.l).subtype be0))) * U0) := by
  intro Lc ep σ F be0 om oms ζ hD hB0
  obtain ⟨hUn, hF, hF1, hF2, hOw, hTr, hζ⟩ := hD
  obtain ⟨U, hU, hTh⟩ := hB0
  have hlg := Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel.hasSubst_jetLogG Lc.l Lc.d (β := Fin Lc.N0 × Fin Lc.N1)
  have hfun : Formalism.BasicNotions.jetLogG Lc.l Lc.d (β := Fin Lc.N0 × Fin Lc.N1) =
      Formalism.DworkPowerSeriesWeights.entLog (K := ℂ_[Lc.l]) (d := Lc.d) (N0 := Lc.N0) (N1 := Lc.N1) Lc.l :=
    funext fun v => Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel.jetLogG_eq_entLog Lc.l Lc.d Lc.N0 Lc.N1 v
  refine CofactorConverse.exists_cofactor Lc.l Lc.d Lc.N0 Lc.N1 σ (MaximalUnramifiedExtension Lc.l).subtype hUn (fun a => rfl)
    Lc.J.two_le_d Lc.J.d_even F hF be0 hF1 hF2 (Fin (Lc.d / 2)) om oms hOw hTr ζ hζ _ U hU ?_
  have h1 : Lc.Tht ep = MvPowerSeries.subst (Formalism.BasicNotions.jetLogG Lc.l Lc.d (β := Fin Lc.N0 × Fin Lc.N1))
      (MvPowerSeries.subst (fun v : ZMod Lc.d × Fin Lc.N0 × Fin Lc.N1 =>
        (MvPowerSeries.C ep * MvPowerSeries.X v : MvPowerSeries (ZMod Lc.d × Fin Lc.N0 × Fin Lc.N1) ℂ_[Lc.l])) Lc.Th) := by
    unfold product_zeroth_first_parts.Loc.Tht
    rw [MvPowerSeries.subst_comp_subst_apply (Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel.hasSubst_CX ep) hlg]
    congr 1
    funext v
    rw [MvPowerSeries.subst_mul hlg, MvPowerSeries.subst_C, MvPowerSeries.subst_X hlg]
  rw [← hfun, ← h1, hTh]
  have e : (-1 : ℂ_[Lc.l]) • Lc.beSum (beOf Lc.l Lc.d σ be0 om oms ζ) =
      -∑ ab : Fin Lc.N0 × Fin Lc.N1, MvPowerSeries.subst (fun s : ZMod Lc.d =>
        (MvPowerSeries.X (s, ab.1, ab.2) : MvPowerSeries (Formalism.DworkPowerSeriesWeights.ZV Lc.d Lc.N0 Lc.N1) ℂ_[Lc.l]))
        (MvPowerSeries.map (MaximalUnramifiedExtension Lc.l).subtype (Formalism.L2.Th1.D.beMean (d := Lc.d) Lc.l σ be0 om oms ζ)) := by
    rw [neg_smul, one_smul]
    congr 1
    unfold product_zeroth_first_parts.Loc.beSum
    rw [Fintype.sum_prod_type]
    rfl
  rw [e]
  rfl
end GlobalTheory.KerStd
