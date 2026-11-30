-- Prove2me | Definitions.hex_d2.hex_0e.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_ComplSmulMapE
-- name    : Formalism_LocalToGlobal_GroupLattices_LevelGatherings_ComplSmulMapE
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T14:29:01.753052+00:00
-- url     : https://prove2.me/theorems/d20ea015-500f-53ad-b971-d565ab4e4896
-- title:
--   Compl Smul Map E
-- statement:
--   Definitions and structural lemmas for Compl Smul Map E, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelGatherings/ComplSmulMapE.lean

import Definitions.hex_c9.hex_ee.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_IdemMulCompl
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG Formalism.MainNotions.G
open scoped TensorProduct
namespace Formalism.L2.G
section Single
variable (F : Type) [Field F] [NumberField F]
theorem adele_ext {x y : FiniteAdeleRing (𝓞 F) F} (h : ∀ v, evalV F v x = evalV F v y) : x = y := by
  exact Subtype.ext (funext fun v => h v)
open Classical in

def sglFun (w : HeightOneSpectrum (𝓞 F)) (a : w.adicCompletion F) : FiniteAdeleRing (𝓞 F) F :=
  ⟨Pi.single w a, by
    refine Filter.eventually_cofinite.2 ((Set.finite_singleton w).subset ?_)
    intro v hv
    by_contra hne
    apply hv
    have : v ≠ w := hne
    rw [Pi.single_eq_of_ne this]
    exact zero_mem _⟩
theorem sgl_same (w : HeightOneSpectrum (𝓞 F)) (a : w.adicCompletion F) : evalV F w (sglFun F w a) = a := by
  classical
  show (Pi.single w a : (v : HeightOneSpectrum (𝓞 F)) → v.adicCompletion F) w = a
  exact Pi.single_eq_same w a
theorem sgl_ne (w : HeightOneSpectrum (𝓞 F)) (a : w.adicCompletion F) {v : HeightOneSpectrum (𝓞 F)} (h : v ≠ w) :
    evalV F v (sglFun F w a) = 0 := by
  classical
  show (Pi.single w a : (u : HeightOneSpectrum (𝓞 F)) → u.adicCompletion F) v = 0
  exact Pi.single_eq_of_ne h a
def sgl (w : HeightOneSpectrum (𝓞 F)) : w.adicCompletion F →ₗ[F] FiniteAdeleRing (𝓞 F) F where
  toFun := sglFun F w
  map_add' a b := by
    apply adele_ext
    intro v
    rw [map_add]
    by_cases h : v = w
    · subst h; simp only [sgl_same]
    · simp only [sgl_ne F w _ h, add_zero]
  map_smul' c a := by
    apply adele_ext
    intro v
    rw [RingHom.id_apply, map_smul]
    by_cases h : v = w
    · subst h; simp only [sgl_same]
    · simp only [sgl_ne F w _ h, smul_zero]
theorem sgl_apply_same (w : HeightOneSpectrum (𝓞 F)) (a : w.adicCompletion F) : evalV F w (sgl F w a) = a := sgl_same F w a
theorem sgl_apply_ne (w : HeightOneSpectrum (𝓞 F)) (a : w.adicCompletion F) {v : HeightOneSpectrum (𝓞 F)} (h : v ≠ w) :
    evalV F v (sgl F w a) = 0 := sgl_ne F w a h
theorem sgl_mul (w : HeightOneSpectrum (𝓞 F)) (a b : w.adicCompletion F) : sgl F w (a * b) = sgl F w a * sgl F w b := by
  apply adele_ext
  intro v
  rw [map_mul (evalV F v)]
  by_cases h : v = w
  · subst h; simp only [sgl_apply_same]
  · simp only [sgl_apply_ne F w _ h, mul_zero]
variable (E : Type) [Field E] [Algebra F E]
def iE (w : HeightOneSpectrum (𝓞 F)) : E ⊗[F] w.adicCompletion F →ₗ[F] E ⊗[F] FiniteAdeleRing (𝓞 F) F :=
  LinearMap.lTensor E (sgl F w)
theorem iE_tmul (w : HeightOneSpectrum (𝓞 F)) (e : E) (a : w.adicCompletion F) :
    iE F E w (e ⊗ₜ[F] a) = e ⊗ₜ[F] sgl F w a := LinearMap.lTensor_tmul E (sgl F w) e a
theorem iE_mul (w : HeightOneSpectrum (𝓞 F)) (x y : E ⊗[F] w.adicCompletion F) :
    iE F E w (x * y) = iE F E w x * iE F E w y := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [zero_mul, map_zero]
  | tmul e a =>
    induction y using TensorProduct.induction_on with
    | zero => simp only [mul_zero, map_zero]
    | tmul e' b => simp only [Algebra.TensorProduct.tmul_mul_tmul, iE_tmul, sgl_mul]
    | add y y' hy hy' => simp only [mul_add, map_add, hy, hy']
  | add x x' hx hx' => simp only [add_mul, map_add, hx, hx']
def epsW (w : HeightOneSpectrum (𝓞 F)) : E ⊗[F] FiniteAdeleRing (𝓞 F) F := iE F E w 1
theorem epsW_idem (w : HeightOneSpectrum (𝓞 F)) : epsW F E w * epsW F E w = epsW F E w := by
  show iE F E w 1 * iE F E w 1 = iE F E w 1
  rw [← iE_mul, mul_one]
theorem epsW_mul_iE (w : HeightOneSpectrum (𝓞 F)) (x : E ⊗[F] w.adicCompletion F) :
    epsW F E w * iE F E w x = iE F E w x := by
  show iE F E w 1 * iE F E w x = iE F E w x
  rw [← iE_mul, one_mul]
end Single
section Section
variable (F : Type) [Field F] [NumberField F] (E : Type) [Field E] [Algebra F E]
  {n : Type} [Fintype n] [DecidableEq n] (w : HeightOneSpectrum (𝓞 F))
def mapE (X : Matrix n n (E ⊗[F] w.adicCompletion F)) : Matrix n n (E ⊗[F] FiniteAdeleRing (𝓞 F) F) :=
  X.map (iE F E w)
theorem mapE_mul (X Y : Matrix n n (E ⊗[F] w.adicCompletion F)) :
    mapE F E w (X * Y) = mapE F E w X * mapE F E w Y := by
  ext i j
  simp only [mapE, Matrix.map_apply, Matrix.mul_apply, map_sum, iE_mul]
theorem compl_smul_mapE (X : Matrix n n (E ⊗[F] w.adicCompletion F)) : (1 - epsW F E w) • mapE F E w X = 0 := by
  ext i j
  simp only [mapE, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, sub_mul, one_mul, epsW_mul_iE, sub_self,
    Matrix.zero_apply]
theorem mapE_one : mapE F E w (1 : Matrix n n (E ⊗[F] w.adicCompletion F)) = epsW F E w • 1 := by
  ext i j
  simp only [mapE, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp [epsW]
def secM : Matrix n n (E ⊗[F] w.adicCompletion F) →* Matrix n n (E ⊗[F] FiniteAdeleRing (𝓞 F) F) where
  toFun X := (1 - epsW F E w) • 1 + mapE F E w X
  map_one' := by rw [mapE_one, ← add_smul, sub_add_cancel, one_smul]
  map_mul' X Y := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_add,
      smul_smul, compl_idem _ (epsW_idem F E w), compl_smul_mapE, add_zero, zero_add, mapE_mul]
def sec : GL n (E ⊗[F] w.adicCompletion F) →* GL n (E ⊗[F] FiniteAdeleRing (𝓞 F) F) := Units.map (secM F E w)
end Section
end Formalism.L2.G


