-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpOverLocFibreFinite_blowUpLocRing_isLocal_0629024c2fc4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:52:03.669124+00:00
-- url     : https://prove2.me/submissions/a30c90cc-9167-4233-b1f2-48901cf1a8ef

import Mathlib
import Definitions.hex_2e.hex_dc.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBlowUpOverLocFamilyFiniteCut
import Definitions.hex_ac.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpLocRingIso
import Definitions.hex_9b.hex_8a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpLocalChart
import Definitions.hex_ab.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_LiftFormNotMemBlowUpOf
import Definitions.hex_50.hex_b9.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpOverLocInChart
import Definitions.hex_52.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PHomLocRingIsLocal
import Definitions.hex_88.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PHomLocRingNoetherian
import Definitions.hex_49.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PHomLocRingDimLe
import Definitions.hex_f2.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PMinimalPrimeMultiHomog
import Definitions.hex_96.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSupSpanMultiHomog
import Definitions.hex_33.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_AssemblyDimensionInequality
import Definitions.hex_31.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpOverLocFibreFinite
import Theorems.hex_7d.hex_b5.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpDecomposition_proof_b4e6cb9e488f
import Theorems.hex_64.hex_db.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpLocRingIso_proof_5cfc45b6210d
import Theorems.hex_80.hex_2b.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpLocalChart_proof_fd5cbf2af6f5
import Theorems.hex_f3.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpModel_proof_fb0e574579b4
import Theorems.hex_0b.hex_f1.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpOverLocInChart_proof_2078caeb67c4
import Theorems.hex_1d.hex_63.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DimensionInequalityOneGenerator_proof_93f0813fac2e
import Theorems.hex_4a.hex_84.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DimensionInequality_proof_859d4d5804d4
import Theorems.hex_99.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_HomLocRingDimLe_proof_8968aad88494
import Theorems.hex_26.hex_15.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_HomLocRingIsLocal_proof_8e011bebbdfd
import Theorems.hex_27.hex_c5.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_HomLocRingLocal_proof_56cc4fc2aa55
import Theorems.hex_1b.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_HomLocRingMem_proof_dab172b54b86
import Theorems.hex_34.hex_82.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_HomLocRingNoetherian_proof_9857bc3e5586
import Theorems.hex_06.hex_57.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_MinimalPrimeMultiHomog_proof_00f169244e2b
import Theorems.hex_41.hex_40.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_MultAtPrimeAtMinimal_proof_af70a5a37a53
import Theorems.hex_62.hex_fb.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_MultiHomogPrimeCriterion_proof_5052a3ab7930
import Theorems.hex_8f.hex_a7.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PolynomialDimensionInequality_proof_89ba4b9d3891
import Theorems.hex_e8.hex_c0.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PolynomialPrimeOverZeroHeight_proof_17c289546d57
import Theorems.hex_9e.hex_d8.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_QuotientHeightAddOne_proof_4b05c001e684
import Theorems.hex_70.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_ReesAlgebraDim_proof_1bf2fe786d2b
import Theorems.hex_27.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialIdealCorresp_proof_bd738eb41ba7
import Theorems.hex_0c.hex_05.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SupSpanMultiHomog_proof_861d53cbe2c3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
noncomputable section
universe u
open GroundTheory.Heights₂.Heights.NumbersDVR.BlowUpOverLocFibreFinite
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} {J : Type} {R : Type u} [CommRing R]
namespace GroundTheory.Heights₂.Heights.NumbersDVR.BlowUpOverLocFibreFinite
theorem _root_.solution (P : Ideal (MRing ι R)) [P.IsPrime] (u : J → MRing ι R)
    (Q : Ideal (MRing (extIdx ι J) R)) (hQ : Q.IsPrime) (hle : blowUpOf P u ≤ Q) :
    IsLocalRing (blowUpLocRing P u Q) ∧
      ∀ (z : blowUpLocRing P u Q) (b : Option K → ℕ) (F G : MRing (extIdx ι J) R), IsMultiHomog F b →
        IsMultiHomog G b → G ∉ Q →
        (z : FractionRing (MRing ι R ⧸ P)) =
          algebraMap (MRing ι R ⧸ P) (FractionRing (MRing ι R ⧸ P)) (blowUpEval P u F) /
            algebraMap (MRing ι R ⧸ P) (FractionRing (MRing ι R ⧸ P)) (blowUpEval P u G) →
        (IsUnit z ↔ F ∉ Q) := by
  have : (blowUpOf P u).IsPrime := RingHom.ker_isPrime _
  obtain ⟨φ, hφ⟩ := BlowUpLocRingIso.proof R K ι J P u Q hle
  obtain ⟨-, hunit⟩ := HomLocRingIsLocal.proof HomLocRingMem.proof R (Option K) (extIdx ι J)
    (blowUpOf P u) Q hQ hle
  have := (HomLocRingIsLocal.proof HomLocRingMem.proof R (Option K) (extIdx ι J)
    (blowUpOf P u) Q hQ hle).1
  refine ⟨φ.isLocalRing, fun z b F G hF hG hGQ hz => ?_⟩
  have e : z = φ ⟨_, Subring.subset_closure ⟨b, F, G, hF, hG, hGQ, rfl⟩⟩ :=
    (Subtype.ext ((hφ b F G hF hG hGQ).trans hz.symm)).symm
  rw [e]
  exact (MulEquiv.isUnit_map φ.toMulEquiv).trans (hunit b F G hF hG hGQ _)
end GroundTheory.Heights₂.Heights.NumbersDVR.BlowUpOverLocFibreFinite
