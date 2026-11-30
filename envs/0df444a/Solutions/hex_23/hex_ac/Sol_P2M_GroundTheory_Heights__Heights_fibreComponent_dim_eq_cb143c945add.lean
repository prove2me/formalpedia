-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_fibreComponent_dim_eq_cb143c945add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:09:48.167831+00:00
-- url     : https://prove2.me/submissions/b9284316-0e5c-4c9f-8911-71eace274991

import Mathlib
import Definitions.hex_ac.hex_a9.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_StatementsFibreCompDimZ
import Definitions.hex_04.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_VerticalDivisors_OfChartPointSecPointSpecChart
import Definitions.hex_c0.hex_97.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_FiniteIntegralClosureCharZero
import Definitions.hex_87.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PFibreCompDimZ
import Theorems.hex_de.hex_48.Thm_P2M_GroundTheory_Heights__Heights_ChowFormBirational_full_a1a443495caf
import Theorems.hex_b4.hex_42.Thm_P2M_GroundTheory_Heights__Heights_ChowFormMultiHomog_full_170d305c33fb
import Theorems.hex_87.hex_07.Thm_P2M_GroundTheory_Heights__Heights_ConeDimComponent_full_3c77610d8bea
import Theorems.hex_98.hex_da.Thm_P2M_GroundTheory_Heights__Heights_FGNullstellensatz_full_c041cab9ec81
import Theorems.hex_ba.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_GenericLinearTrdeg_full_e01f5bc142f0
import Theorems.hex_49.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_IncIdealPrime_full_6783f27ff1f2
import Theorems.hex_45.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_IncidenceGeneric_full_2ed6f60b95ac
import Theorems.hex_50.hex_55.Thm_P2M_GroundTheory_Heights__Heights_LengthQuotientDet_full_fd16d306f769
import Theorems.hex_80.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_MinimalPrimeHomog_full_c65cd628d2cf
import Theorems.hex_bf.hex_87.Thm_P2M_GroundTheory_Heights__Heights_OrdPolynomialLocalization_full_a5b1dec7ff9b
import Theorems.hex_9e.hex_51.Thm_P2M_GroundTheory_Heights__Heights_ProjNullstellensatz_full_95d9082050e7
import Theorems.hex_b6.hex_50.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ChartDomain_full_63404e90a7dd
import Theorems.hex_c8.hex_06.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ChartTorsion_full_eff1c51b0103
import Theorems.hex_e5.hex_35.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ChowFormHomog_full_65ad1b6457fc
import Theorems.hex_fe.hex_3a.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ChowSecDvd_full_b65f56a48535
import Theorems.hex_c4.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_Vertical_CodimOnePrimeAvoid_full_4c3c2858927e
import Theorems.hex_a3.hex_58.Thm_P2M_GroundTheory_Heights__Heights_Vertical_FibreClosedComponent_full_9b72a19dbb39
import Theorems.hex_ff.hex_23.Thm_P2M_GroundTheory_Heights__Heights_Vertical_FibreCompDim_full_c1ccb373b3b3
import Theorems.hex_16.hex_4e.Thm_P2M_GroundTheory_Heights__Heights_Vertical_FibreCut_full_53bf62ae21fa
import Theorems.hex_c8.hex_e8.Thm_P2M_GroundTheory_Heights__Heights_Vertical_FiniteOrd_full_de3687cec453
import Theorems.hex_b5.hex_f8.Thm_P2M_GroundTheory_Heights__Heights_Vertical_GaussDVR_full_7bc826b94cd6
import Theorems.hex_37.hex_95.Thm_P2M_GroundTheory_Heights__Heights_Vertical_GenChowIrreducible_full_e2edc04f07c1
import Theorems.hex_90.hex_2b.Thm_P2M_GroundTheory_Heights__Heights_Vertical_GenSecDomain_full_aacdd22029c9
import Theorems.hex_47.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_Vertical_GenSecKer_full_af1f18264478
import Theorems.hex_f0.hex_07.Thm_P2M_GroundTheory_Heights__Heights_Vertical_GenericFibreDrop_full_959c0db1119a
import Theorems.hex_1e.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_Vertical_IncidenceNull_full_c0388e22a0dc
import Theorems.hex_82.hex_67.Thm_P2M_GroundTheory_Heights__Heights_Vertical_LengthDecomp_full_8c462bc5a676
import Theorems.hex_c7.hex_7f.Thm_P2M_GroundTheory_Heights__Heights_Vertical_NormFormDvd_full_799e373b4e84
import Theorems.hex_e2.hex_e8.Thm_P2M_GroundTheory_Heights__Heights_Vertical_NormFormEval_full_81cff2ee7885
import Theorems.hex_b8.hex_28.Thm_P2M_GroundTheory_Heights__Heights_Vertical_NormFormIrreducible_full_5caaa0159231
import Theorems.hex_72.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_Vertical_NormFormLocalization_full_1e813d5473c2
import Theorems.hex_e7.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_Vertical_NormLength_full_787411ed14ea
import Theorems.hex_35.hex_81.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ParAlgIndep_full_2806eb7d8526
import Theorems.hex_f8.hex_de.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ParDVRIsDVR_full_cba5bd2e1390
import Theorems.hex_3e.hex_26.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ParFracIsFractionRing_full_98a638335fb7
import Theorems.hex_52.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_Vertical_PrimitiveScale_full_2b8f4f38918e
import Theorems.hex_f2.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_Vertical_PrimitiveUnit_full_f1284a905258
import Theorems.hex_b2.hex_d5.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ResidueAlgIndep_full_bf95dcbe41bb
import Theorems.hex_f0.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SecAlgFieldChange_full_f3233ff86989
import Theorems.hex_73.hex_e6.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SecAlgField_full_4fee2338bcc2
import Theorems.hex_f2.hex_66.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SecAlgFinite_full_935894b0c4a4
import Theorems.hex_b1.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SecBFinite_full_a62b2d10049c
import Theorems.hex_9d.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SecBGeneric_full_5970e19a3861
import Theorems.hex_aa.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SecBTorsionFree_full_e6d4f7fde531
import Theorems.hex_9d.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SecIdealOfPrime_full_a1cfa439293b
import Theorems.hex_41.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SpecCompDim_full_3408a2e6d272
import Theorems.hex_47.hex_48.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SpecFirstNeField_full_7383cad05322
import Theorems.hex_89.hex_05.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SpecMax_full_884e12acb501
import Theorems.hex_db.hex_c5.Thm_P2M_GroundTheory_Heights__Heights_Vertical_VertSpec_full_3835caba40f9
import Theorems.hex_bf.hex_7f.Thm_P2M_GroundTheory_Heights__Heights_Vertical_VertTermEq_full_44bafdd0e674
import Theorems.hex_99.hex_28.Thm_P2M_GroundTheory_Heights__Heights_Vertical_exists_ringKrullDim_quotient_eq_nat_52c672d92a95


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial IsDedekindDomain
variable {σ : Type} [Fintype σ] {P : Ideal (MvPolynomial σ ℤ)}
namespace GroundTheory.Heights₂.Heights
theorem _root_.solution (hP : P.IsPrime) (hPC : P.comap (C : ℤ →+* MvPolynomial σ ℤ) = ⊥)
    {p : ℕ} (hp : p.Prime) {W : Ideal (MvPolynomial σ ℤ)}
    (hW : W ∈ (P ⊔ Ideal.span {(C (p : ℤ) : MvPolynomial σ ℤ)}).minimalPrimes) :
    ∃ m : ℕ, ringKrullDim (MvPolynomial σ ℤ ⧸ W) = m ∧ ∀ q : ℕ, q.Prime →
      ∀ W' ∈ (P ⊔ Ideal.span {(C (q : ℤ) : MvPolynomial σ ℤ)}).minimalPrimes,
        ringKrullDim (MvPolynomial σ ℤ ⧸ W') = m := by
  have := hP
  obtain ⟨n, f, hfC⟩ : ∃ (n : ℕ) (f : MvPolynomial σ ℤ ≃+* MvPolynomial (Fin n) ℤ),
      ∀ a : ℤ, f (C a) = C a :=
    ⟨_, (renameEquiv ℤ (Fintype.equivFin σ)).toRingEquiv, fun a => rename_C _ _⟩
  have hPn : (P.map (f : MvPolynomial σ ℤ →+* MvPolynomial (Fin n) ℤ)).IsPrime :=
    Ideal.map_isPrime_of_equiv f
  have hPnC : (P.map (f : MvPolynomial σ ℤ →+* MvPolynomial (Fin n) ℤ)).comap (C : ℤ →+* MvPolynomial _ ℤ) = ⊥ := by
    ext a
    rw [Ideal.mem_comap, Ideal.map_comap_of_equiv, Ideal.mem_comap,
      show f.symm (C a) = C a from f.symm_apply_eq.mpr (hfC a).symm, ← Ideal.mem_comap, hPC]
  have key : ∀ q : ℕ, q.Prime →
      ∀ W ∈ (P ⊔ Ideal.span {(C (q : ℤ) : MvPolynomial σ ℤ)}).minimalPrimes,
        ringKrullDim (MvPolynomial σ ℤ ⧸ W) = ringKrullDim (MvPolynomial (Fin n) ℚ ⧸
          (P.map (f : MvPolynomial σ ℤ →+* MvPolynomial (Fin n) ℤ)).map (MvPolynomial.map (algebraMap ℤ ℚ))) ∧
        ∃ m : ℕ, ringKrullDim (MvPolynomial σ ℤ ⧸ W) = m := by
    intro q hq W hW
    clear hp
    let v : HeightOneSpectrum ℤ := ⟨Ideal.span {(q : ℤ)},
      (Ideal.span_singleton_prime (by exact_mod_cast hq.ne_zero)).mpr (Nat.prime_iff_prime_int.mp hq),
      by simpa using hq.ne_zero⟩
    have hmap : (P ⊔ Ideal.span {(C (q : ℤ) : MvPolynomial σ ℤ)}).map (f : MvPolynomial σ ℤ →+* MvPolynomial (Fin n) ℤ) =
        P.map (f : MvPolynomial σ ℤ →+* MvPolynomial (Fin n) ℤ) ⊔ Ideal.map (C : ℤ →+* MvPolynomial _ ℤ) v.asIdeal := by
      rw [Ideal.map_sup, Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton,
        RingEquiv.coe_toRingHom, hfC]
    have hWn : W.map (f : MvPolynomial σ ℤ →+* MvPolynomial (Fin n) ℤ) ∈
        (P.map (f : MvPolynomial σ ℤ →+* MvPolynomial (Fin n) ℤ) ⊔ Ideal.map C v.asIdeal).minimalPrimes := by
      rw [← hmap, Ideal.minimalPrimes_map_of_surjective (f := (f : MvPolynomial σ ℤ →+* MvPolynomial (Fin n) ℤ)) f.surjective,
        RingHom.ker_coe_equiv, sup_bot_eq]
      exact ⟨W, hW, rfl⟩
    have hle := le_sup_right.trans hWn.1.2
    have hiso : ringKrullDim (MvPolynomial σ ℤ ⧸ W) =
        ringKrullDim (MvPolynomial (Fin n) ℤ ⧸ W.map (f : MvPolynomial σ ℤ →+* MvPolynomial (Fin n) ℤ)) :=
      ringKrullDim_eq_of_ringEquiv (Ideal.quotientEquiv W _ f rfl)
    refine ⟨?_, ?_⟩
    · rw [hiso, ringKrullDim_eq_of_ringEquiv (Vertical.quotientResidueEquiv v _ hle)]
      exact Vertical.FibreCompDim.full ℤ ℚ _ _ _ v hPn hPnC hWn
    · rw [hiso]
      exact Vertical.exists_ringKrullDim_quotient_eq_nat v _ hWn.1.1 hle
  obtain ⟨h1, m, hm⟩ := key p hp W hW
  exact ⟨m, hm, fun q hq W' hW' => (key q hq W' hW').1.trans (h1.symm.trans hm)⟩
end GroundTheory.Heights₂.Heights
