-- Prove2me | Definitions.hex_2c.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PlaneStrongApproxProduct
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PlaneStrongApproxProduct
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T12:55:38.750624+00:00
-- url     : https://prove2.me/theorems/2ccc62b4-5c77-548b-a15f-0458e365cf85
-- title:
--   Plane Strong Approx Product
-- statement:
--   Definitions and structural lemmas for Plane Strong Approx Product, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PlaneStrongApproxProduct.lean

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_1d.hex_ce.Thm_GlobalTheory_Published_StrongApprox_sigR_algebraMap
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
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 Filter
open scoped TensorProduct
namespace GlobalTheory.CompanionTheory.Sa2Prod
section Ring
open Matrix Formalism.UG
variable {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n]
def trunc (d : R) (A : Matrix n n R) : Matrix n n R := 1 + d • (A - 1)
theorem trunc_one (d : R) : trunc d (1 : Matrix n n R) = 1 := by simp [trunc]
theorem trunc_mul {d : R} (hd : d * d = d) (A B : Matrix n n R) :
    trunc d A * trunc d B = trunc d (A * B) := by
  have h : (d • (A - 1)) * (d • (B - 1)) = d • ((A - 1) * (B - 1)) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hd]
  unfold trunc
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_sub, smul_sub, smul_add]
  abel
theorem cT_trunc (c : R →+* R) {d : R} (hc : c d = d) (A : Matrix n n R) :
    cT c (trunc d A) = trunc d (cT c A) := by
  ext i j
  simp only [cT, trunc, Matrix.transpose_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.sub_apply, smul_eq_mul, map_add, map_mul, map_sub, hc]
  have : ∀ p q : n, c ((1 : Matrix n n R) p q) = (1 : Matrix n n R) q p := by
    intro p q
    by_cases h : p = q
    · subst h; simp
    · simp [Matrix.one_apply_ne h, Matrix.one_apply_ne (Ne.symm h)]
  rw [this]
theorem trunc_unitary {d : R} (hd : d * d = d) {X Y J : Matrix n n R} (h : X * J * Y = J) :
    trunc d X * J * trunc d Y = J := by
  have e : trunc d X * J * trunc d Y =
      J + d • (X * J - J + J * Y - J) + (d * d) • ((X - 1) * J * (Y - 1)) := by
    unfold trunc
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, smul_add, smul_sub, smul_smul]
    abel
  rw [e, hd]
  have e2 : (X - 1) * J * (Y - 1) = X * J * Y - X * J - J * Y + J := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]
    abel
  rw [e2, h, add_assoc, ← smul_add]
  have e3 : X * J - J + J * Y - J + (J - X * J - J * Y + J) = 0 := by abel
  rw [e3, smul_zero, add_zero]
def truncGL {d : R} (hd : d * d = d) (g : GL n R) : GL n R where
  val := trunc d g.val
  inv := trunc d (g⁻¹).val
  val_inv := by rw [trunc_mul hd, Units.mul_inv, trunc_one]
  inv_val := by rw [trunc_mul hd, Units.inv_mul, trunc_one]
end Ring
section Adele
variable {F : Type} [Field F] [NumberField F]
end Adele
section Main
open GlobalTheory.Published.StrongApprox
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
def truncHA (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E) {d : AF F}
    (hd : algebraMap (AF F) (AF F ⊗[F] E) d * algebraMap (AF F) (AF F ⊗[F] E) d =
      algebraMap (AF F) (AF F ⊗[F] E) d) (g : HA (AF F) σ J) : HA (AF F) σ J :=
  let g' : HR (AF F) σ J := g
  (⟨truncGL hd g'.1, by
    have h : Formalism.UG.cT (sigR (AF F) σ) (g'.1 : Matrix (Fin M) (Fin M) (AF F ⊗[F] E)) * JR (AF F) J *
        (g'.1 : Matrix (Fin M) (Fin M) (AF F ⊗[F] E)) = JR (AF F) J := g'.2
    change Formalism.UG.cT (sigR (AF F) σ) (trunc _ (g'.1 : Matrix (Fin M) (Fin M) (AF F ⊗[F] E))) * JR (AF F) J *
        trunc _ (g'.1 : Matrix (Fin M) (Fin M) (AF F ⊗[F] E)) = JR (AF F) J
    rw [cT_trunc _ (sigR_algebraMap σ d)]
    exact trunc_unitary hd h⟩ : HR (AF F) σ J)
end Main
section Main2
open GlobalTheory.Published.StrongApprox
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
end Main2
end GlobalTheory.CompanionTheory.Sa2Prod


