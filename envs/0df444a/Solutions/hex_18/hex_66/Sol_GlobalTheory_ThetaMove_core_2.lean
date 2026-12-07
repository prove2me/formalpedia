-- Prove2me | solution 2 for GlobalTheory.ThetaMove.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:00:52.609315+00:00
-- url     : https://prove2.me/submissions/de33142e-685f-41cd-a0e3-0c41ea202386

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_07.hex_c5.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_IndexExponentDegree
import Definitions.hex_f3.hex_09.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EmbHInjective
import Definitions.hex_7a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralDensEqZero
import Definitions.hex_50.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDivLatticeQuotient
import Definitions.hex_75.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PerOComponents
import Definitions.hex_dc.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SmulMemLocPPerO
import Definitions.hex_32.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsSdLatTwOExpS
import Definitions.hex_e6.hex_74.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsNatMulIntegral
import Definitions.hex_96.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelIndexEqProdLocP
import Definitions.hex_f4.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CrdSurjective
import Definitions.hex_93.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelIndexLocPNeZero
import Definitions.hex_e0.hex_34.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsTransvSurjInv
import Definitions.hex_a6.hex_30.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_XiIndEqInter
import Definitions.hex_f4.hex_80.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SignedLiftWEq
import Definitions.hex_05.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LatSumReindexOfLeSup
import Definitions.hex_a3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_JetOpIdentityOfEntire
import Definitions.hex_0d.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AbsNormEqOfSplit
import Definitions.hex_28.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SplitOfConjPNe
import Definitions.hex_bb.hex_98.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NotDvdDifferent
import Definitions.hex_8c.hex_43.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnderEqIffMapLe
import Definitions.hex_6a.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsLocalIdele
import Definitions.hex_f8.hex_14.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelNotMemRowSG
import Definitions.hex_bf.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DeltaNeZero
import Definitions.hex_b8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemMulLatIff
import Theorems.hex_2c.hex_7c.Thm_GlobalTheory_ThetaMove_negS_bound
import Theorems.hex_81.hex_6d.Thm_GlobalTheory_ThetaMove_tw_congr
import Theorems.hex_02.hex_60.Thm_GlobalTheory_ThetaMove_norm_pos
import Theorems.hex_7a.hex_df.Thm_GlobalTheory_ThetaMove_pair_eq
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_09.hex_35.Thm_GlobalTheory_NormSum_Pair_sq_nonneg
import Theorems.hex_4e.hex_44.Thm_GlobalTheory_ThetaMove_CommonRef_common_refinement
import Theorems.hex_ab.hex_a6.Thm_GlobalTheory_ThetaMove_TwistSd_isSdLat_twO_expS
import Theorems.hex_28.hex_ee.Thm_GlobalTheory_ThetaMove_expS_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.ThetaMove
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.IndexExponentDegree
variable {X : Fields} {A : Amb X} {a b : ℕ} {S : Finset (HeightOneSpectrum (𝓞 X.E))}
namespace GlobalTheory.ThetaMove
theorem _root_.solution (hA : Moves A a b) (hS : ∀ P ∈ S, conjPrime₂ P ∉ S) (hU : A.AAUnit S)
    {N₁ N₂ : Submodule (𝓞 X.E) (Sp X.E a)} {N₁' N₂' : Submodule (𝓞 X.E) (Sp X.E b)} (h₁ : IsSdLat N₁) (h₂ : IsSdLat N₂)
    (h₁' : IsSdLat N₁') (h₂' : IsSdLat N₂')
    (ag : ∀ Q, Q ∉ S → conjPrime₂ Q ∉ S → localization₂ Q.asIdeal N₁ = localization₂ Q.asIdeal N₂)
    (ag' : ∀ Q, Q ∉ S → conjPrime₂ Q ∉ S → localization₂ Q.asIdeal N₁' = localization₂ Q.asIdeal N₂') {cA c : ℕ} (hcA : 0 < cA) (hc : 0 < c)
    {Ξ : HomE X.E a b → ℂ} (b₁ : InBox S cA c N₁ N₁' Ξ) (b₂ : InBox S cA c N₂ N₂' Ξ) {ρ : ℝ} (hρ : 0 < ρ)
    (hρ2 : ρ ^ 2 = ∏ P ∈ S, ((Ideal.absNorm P.asIdeal : ℕ) : ℝ) ^ (volExp P N₂ N₂' - volExp P N₁ N₁')) (z : VCx X.Tau a b) :
    latSum (divLat cA (homAt S N₁ N₁')) (mulLat c (homAt S N₁ N₁'))
        (fun x => Ξ x * ((A.chiF a b N₁ N₁')⁻¹ * A.thInd S N₁ N₁' c x z)) =
      (ρ : ℂ) * latSum (divLat cA (homAt S N₂ N₂')) (mulLat c (homAt S N₂ N₂'))
        (fun x => Ξ x * ((A.chiF a b N₂ N₂')⁻¹ * A.thInd S N₂ N₂' c x z)) := by
  obtain ⟨G, F, g, f, dG₁, dG₂, dF₁, dF₂⟩ := GlobalTheory.ThetaMove.CommonRef.common_refinement X.E a N₁ N₂ S hS h₁ h₂ ag
  obtain ⟨F', -, f', -, dF₁', dF₂', -, -⟩ := GlobalTheory.ThetaMove.CommonRef.common_refinement X.E b _ _ S hS (GlobalTheory.ThetaMove.TwistSd.isSdLat_twO_expS X.E b N₁' c S hS h₁' hc).1
    (GlobalTheory.ThetaMove.TwistSd.isSdLat_twO_expS X.E b N₂' c S hS h₂' hc).1 fun Q h h' => tw_congr hc (expS_bound S) (ag' Q h h')
  obtain ⟨-, G', -, g', -, -, dG₁', dG₂'⟩ := GlobalTheory.ThetaMove.CommonRef.common_refinement X.E b _ _ S hS (GlobalTheory.ThetaMove.TwistSd.isSdLat_twO_expS X.E b N₁' cA S hS h₁' hcA).2
    (GlobalTheory.ThetaMove.TwistSd.isSdLat_twO_expS X.E b N₂' cA S hS h₂' hcA).2 fun Q h h' => tw_congr hcA negS_bound (ag' Q h h')
  rw [pair_eq hA hS hU h₁ h₁' f f' g g' hcA hc dG₁ dF₁ dG₁' dF₁' b₁, pair_eq hA hS hU h₂ h₂' f f' g g' hcA hc dG₂ dF₂ dG₂' dF₂' b₂,
    ← mul_assoc]
  congr 1
  have e : ∏ P ∈ S, ((Ideal.absNorm P.asIdeal : ℕ) : ℝ) ^ (volExp P N₂ N₂' - volExp P F F') =
      ρ ^ 2 * ∏ P ∈ S, ((Ideal.absNorm P.asIdeal : ℕ) : ℝ) ^ (volExp P N₁ N₁' - volExp P F F') := by
    rw [hρ2, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun P _ => ?_
    rw [← zpow_add₀ (norm_pos P).ne']
    congr 1
    ring
  rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hρ.le, Complex.ofReal_mul, mul_inv,
    mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 hρ.ne')]
end GlobalTheory.ThetaMove
