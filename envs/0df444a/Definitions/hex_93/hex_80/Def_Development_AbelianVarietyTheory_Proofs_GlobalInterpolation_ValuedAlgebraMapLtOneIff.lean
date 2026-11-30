-- Prove2me | Definitions.hex_93.hex_80.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValuedAlgebraMapLtOneIff
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValuedAlgebraMapLtOneIff
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T06:18:51.322627+00:00
-- url     : https://prove2.me/theorems/93803a8c-b2f7-5778-837e-ab2f6aa681a7
-- title:
--   Valued Algebra Map Lt One Iff
-- statement:
--   Definitions and structural lemmas for Valued Algebra Map Lt One Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ValuedAlgebraMapLtOneIff.lean

import Mathlib
import Definitions.hex_6b.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SplittingProjection
import Definitions.hex_04.hex_72.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_OverPlaceIntegralForm
import Definitions.hex_d2.hex_86.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsGlobalUniformizerResidueRepresentatives
import Definitions.hex_39.hex_3d.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SplitUnitaryGroupIso
import Definitions.hex_ef.hex_96.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Transport
import Definitions.hex_8e.hex_04.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stabstd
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
namespace GlobalTheory.OverCompare
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions
open scoped TensorProduct
section Unitary
end Unitary
section Primes
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {v : HeightOneSpectrum (𝓞 F)}
theorem tmul_mem_intV (a : 𝓞 E) : ((a : E) ⊗ₜ[F] (1 : v.adicCompletion F)) ∈ intV E v :=
  (GlobalTheory.IndefiniteRowSideFullHecke.OverPlaceIntegralForm.toIntV E v a).2
theorem tmul_algebraMap (b : 𝓞 F) :
    (((algebraMap (𝓞 F) (𝓞 E) b : 𝓞 E) : E) ⊗ₜ[F] (1 : v.adicCompletion F)) =
      (1 : E) ⊗ₜ[F] (algebraMap F (v.adicCompletion F) (b : F)) := by
  have : ((algebraMap (𝓞 F) (𝓞 E) b : 𝓞 E) : E) = (b : F) • (1 : E) := by
    rw [Algebra.smul_def, mul_one]; rfl
  rw [this, TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
theorem valued_algebraMap_lt_one_iff (b : 𝓞 F) :
    Valued.v (algebraMap F (v.adicCompletion F) (b : F)) < 1 ↔ b ∈ v.asIdeal := by
  rw [(GlobalTheory.QNorm.exists_uniformizer_and_residue_representatives F v).2.1]
  exact v.valuation_lt_one_iff_mem _
def primeE (p : E ⊗[F] v.adicCompletion F →+* v.adicCompletion F)
    (hp : ∀ x ∈ intV E v, Valued.v (p x) ≤ 1)
    (h1 : ∀ a : v.adicCompletion F, p ((1 : E) ⊗ₜ[F] a) = a) : HeightOneSpectrum (𝓞 E) where
  asIdeal :=
    { carrier := {a | Valued.v (p ((a : E) ⊗ₜ[F] (1 : v.adicCompletion F))) < 1}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb => by
        show Valued.v (p (((a + b : 𝓞 E) : E) ⊗ₜ[F] (1 : v.adicCompletion F))) < 1
        rw [show ((a + b : 𝓞 E) : E) = (a : E) + (b : E) from rfl, TensorProduct.add_tmul, map_add]
        exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ha hb)
      smul_mem' := fun c a ha => by
        show Valued.v (p (((c * a : 𝓞 E) : E) ⊗ₜ[F] (1 : v.adicCompletion F))) < 1
        have : (((c * a : 𝓞 E) : E) ⊗ₜ[F] (1 : v.adicCompletion F)) =
            ((c : E) ⊗ₜ[F] (1 : v.adicCompletion F)) * ((a : E) ⊗ₜ[F] (1 : v.adicCompletion F)) := by
          simp
        rw [this, map_mul, map_mul]
        exact mul_lt_one_of_nonneg_of_lt_one_right (hp _ (tmul_mem_intV c)) zero_le' ha }
  isPrime := by
    refine ⟨?_, fun {a b} hab => ?_⟩
    · rw [Ideal.ne_top_iff_one]
      show ¬ Valued.v (p (((1 : 𝓞 E) : E) ⊗ₜ[F] (1 : v.adicCompletion F))) < 1
      rw [show ((1 : 𝓞 E) : E) = 1 from rfl, h1]; simp
    · have hab' : Valued.v (p (((a * b : 𝓞 E) : E) ⊗ₜ[F] (1 : v.adicCompletion F))) < 1 := hab
      have : (((a * b : 𝓞 E) : E) ⊗ₜ[F] (1 : v.adicCompletion F)) =
          ((a : E) ⊗ₜ[F] (1 : v.adicCompletion F)) * ((b : E) ⊗ₜ[F] (1 : v.adicCompletion F)) := by
        simp
      rw [this, map_mul, map_mul] at hab'
      by_contra hc
      rw [not_or] at hc
      have ha : 1 ≤ Valued.v (p ((a : E) ⊗ₜ[F] (1 : v.adicCompletion F))) := not_lt.1 hc.1
      have hb : 1 ≤ Valued.v (p ((b : E) ⊗ₜ[F] (1 : v.adicCompletion F))) := not_lt.1 hc.2
      exact absurd hab' (not_lt.2 (one_le_mul ha hb))
  ne_bot := by
    obtain ⟨b, hb, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
    refine Submodule.ne_bot_iff _ |>.2 ⟨algebraMap (𝓞 F) (𝓞 E) b, ?_, ?_⟩
    · show Valued.v (p (((algebraMap (𝓞 F) (𝓞 E) b : 𝓞 E) : E) ⊗ₜ[F] (1 : v.adicCompletion F))) < 1
      rw [tmul_algebraMap, h1, valued_algebraMap_lt_one_iff]; exact hb
    · simpa using hb0
end Primes
section Frame
variable {K : Type} [Field K] {O : ValuationSubring K} {n : Type} [Fintype n] [DecidableEq n]
def IsFrame (Λ : Submodule O (n → K)) (b : GL n K) : Prop :=
  ∀ y : n → K, (b : Matrix n n K) *ᵥ y ∈ Λ ↔ ∀ i, y i ∈ O
def rowEval (φ : n → O ⧸ IsLocalRing.maximalIdeal O) (z : n → O) : O ⧸ IsLocalRing.maximalIdeal O :=
  ∑ i, φ i * Ideal.Quotient.mk _ (z i)
def IsRow {Λ : Submodule O (n → K)} (b : GL n K) (f : Λ →ₗ[O] IsLocalRing.ResidueField O)
    (φ : n → O ⧸ IsLocalRing.maximalIdeal O) : Prop :=
  ∀ (y : Λ) (z : n → O), (y : n → K) = (b : Matrix n n K) *ᵥ (fun i => (z i : K)) →
    f y = rowEval φ z
end Frame
section Part
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {v : HeightOneSpectrum (𝓞 F)} {n : Type}
variable {σ : E →ₐ[F] E}
  {s : E ⊗[F] v.adicCompletion F ≃+* v.adicCompletion F × v.adicCompletion F}
end Part
end GlobalTheory.OverCompare
end


