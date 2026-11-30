-- Prove2me | solution 1 for GlobalTheory.Sandwich.lower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T20:33:09.542396+00:00
-- url     : https://prove2.me/submissions/851ad1c3-8adc-41aa-97d4-abf32ce777c7

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_13.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusIntegralityTensorAinfCoefficientsStatement
import Definitions.hex_d9.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeSandwichAinf
import Theorems.hex_6f.hex_6e.Thm_GlobalTheory_Sandwich_repr_phi
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open TensorProduct Module
noncomputable section
open GlobalTheory GlobalTheory.Sandwich
variable {O RA RW M : Type} [CommRing O] [CommRing RA] [CommRing RW] [Algebra O RA] [Algebra O RW]
  [AddCommGroup M] [Module O M]
namespace GlobalTheory.Sandwich
theorem _root_.solution {κ ι : Type} [Fintype κ] [Fintype ι] (tb : Basis κ O M) (incl : RA →ₐ[O] RW)
    (φ : RW →ₐ[O] RW)
    (hA : ∀ (p q : Type) [Fintype p] [Fintype q] (Z : Matrix p q RW) (S : Matrix p p RA)
      (S' : Matrix q q RA) (Y : Matrix p q RA),
      Z.map φ = S.map incl * Z * S'.map incl + Y.map incl → ∀ a b, Z a b ∈ Set.range incl)
    (x ξ : RW) (hx : φ x = x * ξ) (m : ℕ) (nb : Basis ι RW (RW ⊗[O] M)) (R : Matrix ι ι RA)
    (hR : ∀ i, ξ ^ m • nb i =
      ∑ j, incl (R i j) • TensorProduct.map φ.toLinearMap (LinearMap.id : M →ₗ[O] M) (nb j))
    (k : κ) : ∃ c : ι → RA, x ^ m • ((1 : RW) ⊗ₜ[O] tb k) = ∑ j, incl (c j) • nb j := by
  classical
  set tt := Algebra.TensorProduct.basis RW tb with htt
  set Y : Matrix ι κ RW := Matrix.of fun i k => tt.repr (nb i) k with hY
  set U : Matrix κ ι RW := Matrix.of fun k i => nb.repr (tt k) i with hU
  have hYU : Y * U = 1 := by
    ext i j
    have := congrArg (fun z => nb.repr z j) (tt.sum_repr (nb i))
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, map_sum, Finsupp.finsetSum_apply] at this
    rw [Matrix.mul_apply]
    simp only [hY, hU, Matrix.of_apply]
    rw [this, nb.repr_self, Matrix.one_apply, Finsupp.single_apply]
  have hUY : U * Y = 1 := by
    ext i j
    have := congrArg (fun z => tt.repr z j) (nb.sum_repr (tt i))
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, map_sum, Finsupp.finsetSum_apply] at this
    rw [Matrix.mul_apply]
    simp only [hY, hU, Matrix.of_apply]
    rw [this, tt.repr_self, Matrix.one_apply, Finsupp.single_apply]
  have hφ : Y.map φ * U.map φ = 1 := by
    rw [← Matrix.map_mul, hYU, Matrix.map_one _ (map_zero _) (map_one _)]
  have h1 : ξ ^ m • Y = R.map incl * Y.map φ := by
    ext i k
    have h1 := congrArg (fun z => tt.repr z k) (hR i)
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, map_sum, Finsupp.finsetSum_apply] at h1
    simp only [htt, repr_phi] at h1
    rw [Matrix.mul_apply]
    simpa [hY, htt] using h1
  have h2 : ξ ^ m • U.map φ = U * R.map incl := by
    calc ξ ^ m • U.map φ = U * (ξ ^ m • Y) * U.map φ := by
          rw [Matrix.mul_smul, hUY, Matrix.smul_mul, Matrix.one_mul]
      _ = U * R.map incl := by
          rw [h1, Matrix.mul_assoc, Matrix.mul_assoc, hφ, Matrix.mul_one]
  have h := hA κ ι (x ^ m • U) 1 R 0 (by
    rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul, Matrix.map_zero _ (map_zero _),
      add_zero, Matrix.smul_mul, ← h2]
    ext i j
    simp [hx, mul_pow, mul_assoc])
  choose c hc using h k
  refine ⟨c, ?_⟩
  have h3 : ((1 : RW) ⊗ₜ[O] tb k) = tt k := by rw [htt, Algebra.TensorProduct.basis_apply]
  rw [h3]
  conv_lhs => rw [← nb.sum_repr (tt k)]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hc j, smul_smul]
  simp [hU]
end GlobalTheory.Sandwich
