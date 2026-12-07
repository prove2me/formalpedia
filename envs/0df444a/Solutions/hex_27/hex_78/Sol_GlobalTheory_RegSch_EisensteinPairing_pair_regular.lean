-- Prove2me | solution 1 for GlobalTheory.RegSch.EisensteinPairing.pair_regular
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T20:52:03.055642+00:00
-- url     : https://prove2.me/submissions/629150b8-0c8b-4ef0-abbc-7a4b53a52ed9

import Mathlib
import Definitions.hex_eb.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegrableUnitaryQuotientHeightPowMulRapidlyDecr
import Definitions.hex_55.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StabilizerInductionLaw
import Definitions.hex_e3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FderivIntegralApplyOfHolomorphicOfDominated
import Definitions.hex_aa.hex_82.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_EisRegularAtOfEisPoleLE
import Definitions.hex_aa.hex_f0.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_MeanPair
import Definitions.hex_6b.hex_97.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__RegularisingElement_c4d0484ca0a42e44
import Definitions.hex_bb.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__EisensteinResidue_55541319c20c5c51
import Definitions.hex_a1.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__FirstTermIdentitySchrodinger_d294fa2642a8bb3e
import Definitions.hex_af.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__EisensteinMaximalParabolic_ba70374362366937
import Definitions.hex_c2.hex_37.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelEisensteinPolesStd_3ec38415b2a08096
import Definitions.hex_18.hex_f3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelEisensteinSimplePoleOfDoublingMethod_eea702fa33a2d0b6
import Definitions.hex_87.hex_79.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__WeilThetaConvergence_fa24687589fc1f8b
import Definitions.hex_2a.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DifferentiableOneP
import Definitions.hex_27.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MeanPairingEisensteinSimplePole
import Theorems.hex_2c.hex_bb.Thm_GlobalTheory_RegSch_EisensteinPairing_eisenstein_left_invariant_rational
import Theorems.hex_d0.hex_27.Thm_GlobalTheory_RegSch_EisensteinPairing_meanPair_const_mul
import Theorems.hex_46.hex_1b.Thm_GlobalTheory_RegSch_EisensteinPairing_pair_family
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal TensorProduct Classical
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.Eis GlobalTheory.MixModel GlobalTheory.RegSW GlobalTheory.RegSch
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (swSec sZero IsKFinVec)
open GlobalTheory.Core.Rk.SW (sch)
open GlobalTheory.Mem.AutSpace (SmFun)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Filter Topology Set Metric
open GlobalTheory GlobalTheory.RegSch GlobalTheory.RegSch.EisensteinPairing
variable {D : D7} {T T₀ : HSp D} {r : ℕ} {d : HypDec T T₀ r} {b : GL (Fin T.rank) (AE D)} {s₀ : ℂ} {j k : ℕ}
namespace GlobalTheory.RegSch.EisensteinPairing
theorem _root_.solution (hI : HasIw d (Kmax T b)) {m : Measure (GA D T)} (hm : m.IsHaarMeasure) {F : GA D T → ℂ}
    (hF : GlobalTheory.Grow.RapidDec T F) (hk : EisensteinRegularAt d b s₀ k) :
    ∃ (M : ℂ → ℂ) (E : GA D T → ℂ), AnalyticAt ℂ M s₀ ∧ M s₀ = meanPair T m F E ∧
      Integrable (descend (GQ T) fun h => F h * E h) (autMeasure T m) ∧
      (∀ h, Tendsto (fun s => (s - s₀) ^ k * cont (sphericalEisenstein d b h) s) (𝓝[≠] s₀) (𝓝 (E h))) ∧
      M =ᶠ[𝓝[≠] s₀] fun s => (s - s₀) ^ k * meanPair T m F fun h => cont (sphericalEisenstein d b h) s := by
  obtain ⟨ε, H, hr, e, hd, hc, C, N, hb⟩ := hk
  have ht : ∀ h, Tendsto (fun s => (s - s₀) ^ k * cont (sphericalEisenstein d b h) s) (𝓝[≠] s₀) (𝓝 (H s₀ h)) := fun h => by
    refine (((hd h).continuousOn.continuousAt (ball_mem_nhds _ hr)).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds s₀ hr)] with w h1 h2
    exact e w h2 h1 h
  have hinv : ∀ s ∈ ball s₀ ε, ∀ γ ∈ GQ T, ∀ h, H s (γ * h) = H s h := by
    intro s hs γ hγ g
    rcases eq_or_ne s s₀ with rfl | h0
    · have h1 := ht (γ * g)
      rw [eisenstein_left_invariant_rational hI hγ] at h1
      exact tendsto_nhds_unique h1 (ht g)
    · rw [e s hs h0, e s hs h0, eisenstein_left_invariant_rational hI hγ]
  obtain ⟨hi, hdiff⟩ := pair_family hm hF hinv hd hc hb
  refine ⟨_, H s₀, hdiff.analyticAt (ball_mem_nhds _ hr), rfl, hi s₀ (mem_ball_self hr), ht, ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds s₀ hr)] with w h1 h2
  rw [← meanPair_const_mul]
  exact congrArg _ (funext (e w h2 h1))
end GlobalTheory.RegSch.EisensteinPairing
