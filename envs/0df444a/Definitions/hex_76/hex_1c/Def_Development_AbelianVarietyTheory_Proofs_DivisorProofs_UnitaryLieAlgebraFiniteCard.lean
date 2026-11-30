-- Prove2me | Definitions.hex_76.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLieAlgebraFiniteCard
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLieAlgebraFiniteCard
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T13:00:30.670133+00:00
-- url     : https://prove2.me/theorems/761c6f19-8ce8-5a4e-90a7-df0c68172cd2
-- title:
--   Unitary Lie Algebra Finite Card
-- statement:
--   Definitions and structural lemmas for Unitary Lie Algebra Finite Card, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryLieAlgebraFiniteCard.lean

import Mathlib
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodRing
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
open Matrix GlobalTheory.SUCong
namespace GlobalTheory.SkewCount
section Ring
variable {R : Type} [CommRing R]
def bet (τ : R →+* R) (v x : R) : R := (x - τ x) * v
def alp (τ : R →+* R) (v w x : R) : R := x - bet τ v x * w
variable (τ : R →+* R) (k : Subring R) (w v : R)
theorem bet_dec (hk : ∀ x ∈ k, τ x = x) (hv : (w - τ w) * v = 1) {a b : R} (ha : a ∈ k)
    (hb : b ∈ k) : bet τ v (a + b * w) = b := by
  simp only [bet, map_add, map_mul, hk a ha, hk b hb]
  linear_combination b * hv
theorem alp_dec (hk : ∀ x ∈ k, τ x = x) (hv : (w - τ w) * v = 1) {a b : R} (ha : a ∈ k)
    (hb : b ∈ k) : alp τ v w (a + b * w) = a := by
  simp only [alp, bet_dec τ k w v hk hv ha hb]
  ring
theorem alp_mem (hk : ∀ x ∈ k, τ x = x) (hv : (w - τ w) * v = 1)
    (hdec : ∀ x : R, ∃ a ∈ k, ∃ b ∈ k, x = a + b * w) (x : R) : alp τ v w x ∈ k := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hdec x
  rwa [alp_dec τ k w v hk hv ha hb]
theorem skew_entry (hw : w + τ w = 1) (hv : (w - τ w) * v = 1) {x y : R} (hx : τ x = -y)
    (hy : τ y = -x) : x = alp τ v w x * (1 - w) - alp τ v w y * w := by
  have h1 : τ w = 1 - w := by linear_combination hw
  rw [h1] at hv
  simp only [alp, bet, hx, hy]
  linear_combination (-(x + y) * w) * hv
end Ring
section Main
variable {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n]
theorem cT_apply (τ : R →+* R) (M : Matrix n n R) (i j : n) : Formalism.UG.cT τ M i j = τ (M j i) := rfl
def leftEquiv (τ : R →+* R) (Hb H' : Matrix n n R) (hHb : Formalism.UG.cT τ Hb = Hb) (hinv : Hb * H' = 1) :
    {Y : Matrix n n R // Formalism.UG.cT τ Y * Hb + Hb * Y = 0 ∧ Y.trace = 0} ≃
      {Z : Matrix n n R // Formalism.UG.cT τ Z = -Z ∧ (H' * Z).trace = 0} :=
  have h' : H' * Hb = 1 := _root_.mul_eq_one_comm.mp hinv
  Equiv.subtypeEquiv
    { toFun := fun Y => Hb * Y
      invFun := fun Z => H' * Z
      left_inv := fun Y => by simp only [← Matrix.mul_assoc, h', Matrix.one_mul]
      right_inv := fun Z => by simp only [← Matrix.mul_assoc, hinv, Matrix.one_mul] }
    (fun Y => by
      simp only [Equiv.coe_fn_mk, Formalism.UG.cT_mul, hHb, ← Matrix.mul_assoc, h', Matrix.one_mul]
      rw [eq_neg_iff_add_eq_zero])
end Main
section Skew
variable {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n]
variable (τ : R →+* R) (k : Subring R) (w v : R)
def skewEquiv (hk : ∀ x ∈ k, τ x = x) (hw : w + τ w = 1) (hv : (w - τ w) * v = 1)
    (hdec : ∀ x : R, ∃ a ∈ k, ∃ b ∈ k, x = a + b * w) :
    {Z : Matrix n n R // Formalism.UG.cT τ Z = -Z} ≃ (n × n → k) where
  toFun Z p := ⟨alp τ v w (Z.1 p.1 p.2), alp_mem τ k w v hk hv hdec _⟩
  invFun f := ⟨Matrix.of fun i j => (f (i, j) : R) * (1 - w) - (f (j, i) : R) * w, by
    have h1 : τ w = 1 - w := by linear_combination hw
    ext i j
    show τ ((f (j, i) : R) * (1 - w) - (f (i, j) : R) * w) =
      -((f (i, j) : R) * (1 - w) - (f (j, i) : R) * w)
    simp only [map_sub, map_mul, hk _ (f _).2, map_one, h1]
    ring⟩
  left_inv Z := by
    apply Subtype.ext
    funext i j
    have hx : τ (Z.1 i j) = -(Z.1 j i) := by
      have := congrFun (congrFun Z.2 j) i
      rwa [cT_apply, Matrix.neg_apply] at this
    have hy : τ (Z.1 j i) = -(Z.1 i j) := by
      have := congrFun (congrFun Z.2 i) j
      rwa [cT_apply, Matrix.neg_apply] at this
    exact (skew_entry τ w v hw hv hx hy).symm
  right_inv f := by
    funext p
    apply Subtype.ext
    show alp τ v w ((f (p.1, p.2) : R) * (1 - w) - (f (p.2, p.1) : R) * w) = f p
    have e : (f (p.1, p.2) : R) * (1 - w) - (f (p.2, p.1) : R) * w =
        (f p : R) + (-((f p : R) + (f (p.2, p.1) : R))) * w := by ring
    rw [e, alp_dec τ k w v hk hv (f p).2 (neg_mem (add_mem (f p).2 (f _).2))]
end Skew
end GlobalTheory.SkewCount


