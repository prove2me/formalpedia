-- Prove2me | Definitions.hex_2b.hex_a1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_MomTwMeas
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_MomTwMeas
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T22:35:18.680843+00:00
-- url     : https://prove2.me/theorems/2ba188fd-a123-501f-827a-6d7ac9fecb49
-- title:
--   Mom Tw Meas
-- statement:
--   Definitions and structural lemmas for Mom Tw Meas, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/MomTwMeas.lean

import Definitions.hex_95.hex_d7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_MomTw
import Definitions.hex_ee.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SpanMemOfImage
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c9.hex_4a.Thm_Formalism_MainNotions_S_Pv_Mom_norm_twD
import Theorems.hex_b8.hex_e0.Thm_Formalism_MainNotions_S_Pv_Mom_star_twD_mul
import Theorems.hex_65.hex_34.Thm_Formalism_MainNotions_S_Pv_Mom_twT_conj_N
import Theorems.hex_a0.hex_78.Thm_Formalism_MainNotions_S_Pv_Mom_twT_conj_apply
import Theorems.hex_c7.hex_11.Thm_Formalism_MainNotions_S_Pv_Mom_twT_inv
import Theorems.hex_a8.hex_6d.Thm_Formalism_MainNotions_S_Pv_Mom_twT_mem_UH
import Theorems.hex_da.hex_e4.Thm_Formalism_MainNotions_S_Pv_Mom_twT_mul_twTi
import Theorems.hex_8c.hex_9c.Thm_Formalism_MainNotions_S_Pv_Mom_twTi_inv
import Theorems.hex_e9.hex_be.Thm_Formalism_MainNotions_S_Pv_Mom_twTi_mem_UH
import Theorems.hex_68.hex_bd.Thm_Formalism_MainNotions_S_Pv_Mom_twTi_mul_twT
import Theorems.hex_0b.hex_2d.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_nset_iff
import Theorems.hex_b2.hex_33.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uh_mul
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
open Matrix MeasureTheory
noncomputable section
namespace Formalism.MainNotions.S.Pv.Mom
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.FrameBoundFromBesselTorus
variable {k r : ℕ}
def cjX (X : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ :=
  twT k r * X * twTi k r
def cjM (x : Mt k r) : Mt k r := fun i j => (twT k r * Matrix.of x * twTi k r) i j
theorem isUnit_twT : IsUnit (twT k r) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse twT_mul_twTi)
theorem exp_cjX (X : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) :
    NormedSpace.exp (cjX X) = cjX (NormedSpace.exp X) := by
  unfold cjX
  rw [← twT_inv]
  exact Matrix.exp_conj _ _ isUnit_twT
theorem cjX_smul (c : ℂ) (X : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) : cjX (c • X) = c • cjX (k := k) (r := r) X := by
  unfold cjX; rw [Matrix.mul_smul, Matrix.smul_mul]
theorem cjX_add (X Y : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) : cjX (X + Y) = cjX (k := k) (r := r) X + cjX Y := by
  unfold cjX; rw [Matrix.mul_add, Matrix.add_mul]
theorem cjX_apply (X : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) (i j : Fin (2 * r + k + 1)) :
    cjX X i j = twD k r i * X i j * star (twD k r j) := twT_conj_apply X i j
theorem cjX_mem_lieOf {X : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ} (hX : X ∈ lieOf (Nset k r)) :
    cjX X ∈ lieOf (Nset k r) := by
  intro t
  rw [← cjX_smul, exp_cjX]
  exact twT_conj_N (hX t)
def cjXI (X : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ :=
  twTi k r * X * twT k r
theorem cjX_cjXI (X : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) : cjX (cjXI (k := k) (r := r) X) = X := by
  unfold cjX cjXI
  simp only [← Matrix.mul_assoc, twT_mul_twTi, Matrix.one_mul]
  rw [Matrix.mul_assoc, twT_mul_twTi, Matrix.mul_one]
theorem cjXI_cjX (X : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) : cjXI (cjX (k := k) (r := r) X) = X := by
  unfold cjX cjXI
  simp only [← Matrix.mul_assoc, twTi_mul_twT, Matrix.one_mul]
  rw [Matrix.mul_assoc, twTi_mul_twT, Matrix.mul_one]
theorem twTi_conj_N {n : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ} (hn : n ∈ Nset k r) :
    twTi k r * n * twT k r ∈ Nset k r := by
  rw [WeylGroupFacts.nset_iff] at hn ⊢
  refine ⟨WeylGroupFacts.uh_mul (WeylGroupFacts.uh_mul twTi_mem_UH hn.1) twT_mem_UH, fun i j hj hi => ?_⟩
  have e : (twTi k r * n * twT k r) i j = star (twD k r i) * n i j * twD k r j := by
    unfold twT twTi; rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [e, hn.2 i j hj hi]
  split_ifs with h
  · subst h; rw [mul_one, star_twD_mul]
  · simp
theorem exp_cjXI (X : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) :
    NormedSpace.exp (cjXI X) = cjXI (k := k) (r := r) (NormedSpace.exp X) := by
  unfold cjXI
  rw [← twTi_inv]
  exact Matrix.exp_conj _ _ ((Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse twTi_mul_twT))
theorem cjXI_mem_lieOf {X : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ} (hX : X ∈ lieOf (Nset k r)) :
    cjXI X ∈ lieOf (Nset k r) := by
  intro t
  have e : cjXI (k := k) (r := r) ((t : ℂ) • X) = (t : ℂ) • cjXI X := by
    unfold cjXI; rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [← e, exp_cjXI]
  exact twTi_conj_N (hX t)
theorem realifyFun_add (X Y : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) :
    realifyFun (X + Y) = realifyFun X + realifyFun Y := by
  funext p; rcases p with ⟨i, j, b⟩; cases b <;> simp [realifyFun]
theorem realifyFun_smul (c : ℝ) (X : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) :
    realifyFun ((c : ℂ) • X) = c • realifyFun X := by
  funext p; rcases p with ⟨i, j, b⟩; cases b <;> simp [realifyFun]
def rotE (f : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ)
    (hadd : ∀ X Y, f (X + Y) = f X + f Y) (hsm : ∀ (c : ℂ) X, f (c • X) = c • f X) :
    EuclideanSpace ℝ (IxE k r) →ₗ[ℝ] EuclideanSpace ℝ (IxE k r) where
  toFun y := WithLp.toLp 2 (realifyFun (f (unrealify y)))
  map_add' x y := by
    rw [unrealify_add', hadd, realifyFun_add]; rfl
  map_smul' c x := by
    rw [unrealify_smul', hsm, realifyFun_smul]; rfl
theorem unrealify_toLp (X : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) :
    unrealify (WithLp.toLp 2 (realifyFun X) : EuclideanSpace ℝ (IxE k r)) = X := by
  ext i j
  apply Complex.ext <;> simp [unrealify, realifyFun]
theorem realify_unrealify (y : EuclideanSpace ℝ (IxE k r)) :
    (WithLp.toLp 2 (realifyFun (unrealify y)) : EuclideanSpace ℝ (IxE k r)) = y := by
  ext ⟨i, j, b⟩
  cases b <;> simp [unrealify, realifyFun]
theorem sumSq_realify (X : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) :
    ∑ p : IxE k r, (realifyFun X p) ^ 2 = ∑ i, ∑ j, Complex.normSq (X i j) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool]
  simp [realifyFun, Complex.normSq_apply]
  ring
theorem norm_sq_toLp (f : IxE k r → ℝ) : ‖(WithLp.toLp 2 f : EuclideanSpace ℝ (IxE k r))‖ ^ 2 = ∑ p, f p ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp
theorem normSq_cjX (X : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) (i j : Fin (2 * r + k + 1)) :
    Complex.normSq (cjX X i j) = Complex.normSq (X i j) := by
  rw [cjX_apply, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_eq_norm_sq (twD k r i),
    Complex.normSq_eq_norm_sq (star (twD k r j)), norm_star, norm_twD, norm_twD]
  ring
def rotC (k r : ℕ) : EuclideanSpace ℝ (IxE k r) →ₗ[ℝ] EuclideanSpace ℝ (IxE k r) :=
  rotE (k := k) (r := r) cjX cjX_add cjX_smul
def rotCI (k r : ℕ) : EuclideanSpace ℝ (IxE k r) →ₗ[ℝ] EuclideanSpace ℝ (IxE k r) :=
  rotE (k := k) (r := r) cjXI
    (fun X Y => by unfold cjXI; rw [Matrix.mul_add, Matrix.add_mul])
    (fun c X => by unfold cjXI; rw [Matrix.mul_smul, Matrix.smul_mul])
theorem rotC_apply (y : EuclideanSpace ℝ (IxE k r)) : rotC k r y = WithLp.toLp 2 (realifyFun (cjX (unrealify y))) := rfl
theorem rotCI_apply (y : EuclideanSpace ℝ (IxE k r)) :
    rotCI k r y = WithLp.toLp 2 (realifyFun (cjXI (unrealify y))) := rfl
theorem rotC_rotCI (y : EuclideanSpace ℝ (IxE k r)) : rotC k r (rotCI k r y) = y := by
  rw [rotC_apply, rotCI_apply, unrealify_toLp, cjX_cjXI, realify_unrealify]
theorem rotCI_rotC (y : EuclideanSpace ℝ (IxE k r)) : rotCI k r (rotC k r y) = y := by
  rw [rotC_apply, rotCI_apply, unrealify_toLp, cjXI_cjX, realify_unrealify]
theorem norm_rotC (y : EuclideanSpace ℝ (IxE k r)) : ‖rotC k r y‖ = ‖y‖ := by
  have h1 : ‖rotC k r y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [rotC_apply, norm_sq_toLp, sumSq_realify]
    conv_rhs => rw [← realify_unrealify y, norm_sq_toLp, sumSq_realify]
    simp only [normSq_cjX]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1
theorem rotC_mem : ∀ x ∈ lieE (Nset k r), rotC k r x ∈ lieE (Nset k r) := by
  intro x hx
  refine span_mem_of_image ?_ hx
  rintro _ ⟨_, ⟨X, hX, rfl⟩, rfl⟩
  refine ⟨cjX X, cjX_mem_lieOf hX, ?_⟩
  show _ = rotC k r ((WithLp.equiv 2 _).symm (realifyFun X))
  rw [rotC_apply]
  congr 2
theorem rotCI_mem : ∀ x ∈ lieE (Nset k r), rotCI k r x ∈ lieE (Nset k r) := by
  intro x hx
  refine span_mem_of_image ?_ hx
  rintro _ ⟨_, ⟨X, hX, rfl⟩, rfl⟩
  refine ⟨cjXI X, cjXI_mem_lieOf hX, ?_⟩
  show _ = rotCI k r ((WithLp.equiv 2 _).symm (realifyFun X))
  rw [rotCI_apply]
  congr 2
def rotLE (k r : ℕ) : lieE (Nset k r) ≃ₗ[ℝ] lieE (Nset k r) :=
  LinearEquiv.ofLinear ((rotC k r).restrict rotC_mem) ((rotCI k r).restrict rotCI_mem)
    (LinearMap.ext fun x => by apply Subtype.ext; exact rotC_rotCI _)
    (LinearMap.ext fun x => by apply Subtype.ext; exact rotCI_rotC _)
def rotIso (k r : ℕ) : lieE (Nset k r) ≃ₗᵢ[ℝ] lieE (Nset k r) :=
  { rotLE k r with norm_map' := fun x => norm_rotC (k := k) (r := r) x.1 }
end Formalism.MainNotions.S.Pv.Mom


