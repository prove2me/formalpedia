-- Prove2me | solution 1 for GlobalTheory.OverCompare.map_eq_primeOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:13:05.289876+00:00
-- url     : https://prove2.me/submissions/5c14b71e-1c24-451b-9a50-9ca81c6c6f7e

import Mathlib
import Definitions.hex_6b.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SplittingProjection
import Definitions.hex_04.hex_72.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_OverPlaceIntegralForm
import Definitions.hex_d2.hex_86.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsGlobalUniformizerResidueRepresentatives
import Definitions.hex_39.hex_3d.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SplitUnitaryGroupIso
import Definitions.hex_ef.hex_96.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Transport
import Definitions.hex_8e.hex_04.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stabstd
import Definitions.hex_93.hex_80.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValuedAlgebraMapLtOneIff
import Theorems.hex_a9.hex_50.Thm_GlobalTheory_OverCompare_coe_toIntV
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_ae.hex_02.Thm_GlobalTheory_QNorm_exists_uniformizer_and_residue_representatives
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.OverCompare
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {v : HeightOneSpectrum (𝓞 F)}
namespace GlobalTheory.OverCompare
theorem _root_.solution (p : E ⊗[F] v.adicCompletion F →+* v.adicCompletion F)
    (hp : ∀ x ∈ intV E v, Valued.v (p x) ≤ 1)
    (h1 : ∀ a : v.adicCompletion F, p ((1 : E) ⊗ₜ[F] a) = a)
    (q : E ⊗[F] v.adicCompletion F →+* v.adicCompletion F)
    (hq : ∀ x ∈ intV E v, Valued.v (q x) ≤ 1)
    (hsur : ∀ a b, Valued.v a ≤ 1 → Valued.v b ≤ 1 → ∃ x ∈ intV E v, p x = a ∧ q x = b)
    (hinj : ∀ x y, p x = p y → q x = q y → x = y)
    (P Q : HeightOneSpectrum (𝓞 E)) (hne : P ≠ Q)
    (hP : ∀ a : 𝓞 E, a ∈ P.asIdeal ↔ Valued.v (p ((a : E) ⊗ₜ[F] (1 : v.adicCompletion F))) < 1)
    (hQ : ∀ a : 𝓞 E, a ∈ Q.asIdeal ↔ Valued.v (q ((a : E) ⊗ₜ[F] (1 : v.adicCompletion F))) < 1) :
    P.asIdeal.map (GlobalTheory.IndefiniteRowSideFullHecke.OverPlaceIntegralForm.toIntV E v) = GlobalTheory.IndefiniteRowSideFullHecke.SplittingProjection.primeOf p := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    exact Ideal.subset_span ((hP a).1 ha)
  · rw [GlobalTheory.IndefiniteRowSideFullHecke.SplittingProjection.primeOf, Ideal.span_le]
    intro x hx
    have hx' : Valued.v (p x) < 1 := hx
    obtain ⟨π, hπ⟩ := v.intValuation_exists_uniformizer
    set π' := algebraMap F (v.adicCompletion F) (π : F) with hπ'
    have hv : Valued.v π' = WithZero.exp (-1) := by
      rw [hπ', (GlobalTheory.QNorm.exists_uniformizer_and_residue_representatives F v).2.1, ← hπ]
      exact v.valuation_of_algebraMap π
    have hπ0 : π' ≠ 0 := by
      intro h; rw [h, map_zero] at hv; exact WithZero.exp_ne_zero hv.symm
    have hπP : algebraMap (𝓞 F) (𝓞 E) π ∈ P.asIdeal := by
      rw [hP, tmul_algebraMap, h1, ← hπ', hv, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
    have hnle : ¬ P.asIdeal ≤ Q.asIdeal := fun h =>
      hne (HeightOneSpectrum.ext (P.isMaximal.eq_of_le Q.isPrime.ne_top h))
    obtain ⟨a, haP, haQ⟩ := Set.not_subset.1 hnle
    have hu : Valued.v (q ((a : E) ⊗ₜ[F] (1 : v.adicCompletion F))) = 1 :=
      le_antisymm (hq _ (tmul_mem_intV a)) (not_lt.1 fun h => haQ ((hQ a).2 h))
    have hu0 : q ((a : E) ⊗ₜ[F] (1 : v.adicCompletion F)) ≠ 0 := by
      intro h; rw [h, map_zero] at hu; exact zero_ne_one hu
    obtain ⟨y, hy, hy1, hy2⟩ := hsur (p x / π') 0 (by
      rw [map_div₀, hv, div_le_one₀ (by simp)]
      exact WithZero.lt_mul_exp_iff_le (by simp) |>.1 (by simpa using hx')) (by simp)
    obtain ⟨z, hz, hz1, hz2⟩ := hsur 0 (q x / q ((a : E) ⊗ₜ[F] (1 : v.adicCompletion F))) (by simp) (by
      rw [map_div₀, hu, div_one]; exact hq _ x.2)
    have : x = ⟨y, hy⟩ * GlobalTheory.IndefiniteRowSideFullHecke.OverPlaceIntegralForm.toIntV E v (algebraMap (𝓞 F) (𝓞 E) π) +
        ⟨z, hz⟩ * GlobalTheory.IndefiniteRowSideFullHecke.OverPlaceIntegralForm.toIntV E v a := by
      apply Subtype.ext
      apply hinj
      · simp only [Subring.coe_add, Subring.coe_mul, map_add, map_mul, coe_toIntV, hy1, hz1,
          tmul_algebraMap, h1, ← hπ', zero_mul, add_zero, div_mul_cancel₀ _ hπ0]
      · simp only [Subring.coe_add, Subring.coe_mul, map_add, map_mul, coe_toIntV, hy2, hz2,
          zero_mul, zero_add, div_mul_cancel₀ _ hu0]
    rw [this]
    exact add_mem (Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hπP))
      (Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ haP))
end GlobalTheory.OverCompare
