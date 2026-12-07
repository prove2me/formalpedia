-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Eis.leftInv_of_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T21:20:56.459747+00:00
-- url     : https://prove2.me/submissions/c7bf8e8f-5bd6-4caf-8464-0cfa06df8d72

import Mathlib
import Definitions.hex_eb.hex_49.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PrinInf
import Definitions.hex_c0.hex_60.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsThetaFam
import Definitions.hex_be.hex_8f.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SkewGramHalfModule
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_64.hex_7b.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HeckeLPartialContinuationHolds
import Definitions.hex_26.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CoeffAtNegOneZetaOfEisCoeffAt
import Definitions.hex_8d.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelEisensteinContinuationAndPoles
import Definitions.hex_a1.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZetaIntegralEisensteinResidue
import Theorems.hex_40.hex_e9.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_continuousOn
import Theorems.hex_61.hex_19.Thm_GlobalTheory_HasQExpansion_tendsto


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate Matrix NNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec)
open GlobalTheory.Mem.Th (CptF)
open GlobalTheory.Core.Rk.IP
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Rk.Exh GlobalTheory.RegSW
open Filter Topology Set Metric GlobalTheory.Eis
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Eis
variable {D : D7} {V : HSp D}
namespace GlobalTheory.CompanionTheory.Eis
theorem _root_.solution {Φ : ℂ → GA D (dblSp V) → ℂ} (hinvE : ∀ s, LeftInv (GQ (dblSp V)) (eisCont V Φ s))
    {H : ℂ → GA D (dblSp V) → ℂ} {s₁ : ℂ} {r : ℝ} {k : ℕ} (hr : 0 < r)
    (e : ∀ s ∈ ball s₁ r, s ≠ s₁ → ∀ g, H s g = (s - s₁) ^ k * eisCont V Φ s g)
    (hd : ∀ g, DifferentiableOn ℂ (H · g) (ball s₁ r)) : ∀ s ∈ ball s₁ r, LeftInv (GQ (dblSp V)) (H s) := by
  intro s hs γ hγ g
  rcases eq_or_ne s s₁ with rfl | h0
  · have t1 := ((hd (γ * g)).continuousOn.continuousAt (ball_mem_nhds _ hr)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := {s}ᶜ))
    have t2 := ((hd g).continuousOn.continuousAt (ball_mem_nhds _ hr)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := {s}ᶜ))
    refine tendsto_nhds_unique t1 (t2.congr' ?_)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds s hr)] with w h1 h2
    rw [e w h2 h1, e w h2 h1, hinvE w γ hγ g]
  · rw [e s hs h0, e s hs h0, hinvE s γ hγ g]
end GlobalTheory.CompanionTheory.Eis
