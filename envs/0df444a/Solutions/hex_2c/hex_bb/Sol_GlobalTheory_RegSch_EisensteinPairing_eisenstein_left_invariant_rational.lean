-- Prove2me | solution 1 for GlobalTheory.RegSch.EisensteinPairing.eisenstein_left_invariant_rational
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T20:48:51.508311+00:00
-- url     : https://prove2.me/submissions/3a1d6999-58ac-454f-8c90-b6083bb63770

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
import Theorems.hex_39.hex_12.Thm_GlobalTheory_Doubling_IsIwasawa_iwAbs_left
import Theorems.hex_ca.hex_41.Thm_GlobalTheory_Doubling_absE_inclR
import Theorems.hex_de.hex_ce.Thm_GlobalTheory_EisCont_det_onX_rat
import Theorems.hex_09.hex_d6.Thm_GlobalTheory_Eis_leftInv_cosetSum
import Theorems.hex_92.hex_2f.Thm_GlobalTheory_RegSW_HasIw_isIwasawa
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
theorem _root_.solution (hI : HasIw d (Kmax T b)) {γ : GA D T} (hγ : γ ∈ GQ T) (h : GA D T) :
    sphericalEisenstein d b (γ * h) = sphericalEisenstein d b h := by
  funext s
  have hL : GlobalTheory.AutomorphicL2Unitary.LeftInv (stab d ⊓ GQ T) (sphericalSection d b s) := by
    intro δ hδ g
    obtain ⟨u, hu⟩ := GlobalTheory.EisCont.det_onX_rat d ⟨δ, hδ.1⟩ hδ.2
    have h1 : absDet d ⟨δ, hδ.1⟩ = 1 := by
      rw [absDet, MonoidHom.comp_apply, MonoidHom.comp_apply, ← hu]
      exact absE_inclR u
    have h2 := hI.isIwasawa.iwAbs_left ⟨δ, hδ.1⟩ g
    rw [h1, one_mul] at h2
    exact congrArg (npow · _) h2
  exact GlobalTheory.Eis.leftInv_cosetSum hL γ hγ h
end GlobalTheory.RegSch.EisensteinPairing
