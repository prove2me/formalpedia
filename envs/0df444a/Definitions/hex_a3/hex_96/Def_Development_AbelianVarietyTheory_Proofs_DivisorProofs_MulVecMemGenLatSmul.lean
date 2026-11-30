-- Prove2me | Definitions.hex_a3.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulVecMemGenLatSmul
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulVecMemGenLatSmul
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T12:41:32.686928+00:00
-- url     : https://prove2.me/theorems/a3961791-8dd2-59b3-a827-0ee917d2c6dd
-- title:
--   Mul Vec Mem Gen Lat Smul
-- statement:
--   Definitions and structural lemmas for Mul Vec Mem Gen Lat Smul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MulVecMemGenLatSmul.lean

import Mathlib
import Definitions.hex_54.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTamagawa
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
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
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Filter Topology
open scoped TensorProduct
namespace GlobalTheory.TamCnt
def genLat (F : Type) {E : Type} [Field F] [Field E] [Algebra F E] {M : ℕ} (R : Type) [CommRing R] [Algebra F R]
    (S : Set R) (L : Set (Fin M → E)) : AddSubgroup (Fin M → R ⊗[F] E) :=
  AddSubgroup.closure {y | ∃ a ∈ S, ∃ x ∈ L, y = fun i => a ⊗ₜ[F] x i}
section Gen
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {M : ℕ}
  (R : Type) [CommRing R] [Algebra F R] (S : Set R)
theorem tmul_smul_mem_genLat (Λ : Submodule (𝓞 E) (Fin M → E)) (I : Ideal (𝓞 E)) {i : 𝓞 E} (hi : i ∈ I)
    {z : Fin M → R ⊗[F] E} (hz : z ∈ genLat F R S (Λ : Set (Fin M → E))) :
    ((1 : R) ⊗ₜ[F] (i : E)) • z ∈ genLat F R S ((I • Λ : Submodule (𝓞 E) (Fin M → E)) : Set (Fin M → E)) := by
  induction hz using AddSubgroup.closure_induction with
  | mem z hz =>
    obtain ⟨a, ha, x, hx, rfl⟩ := hz
    refine AddSubgroup.subset_closure ⟨a, ha, i • x, Submodule.smul_mem_smul hi hx, ?_⟩
    funext j
    simp [Algebra.TensorProduct.tmul_mul_tmul, Algebra.smul_def]
  | zero => simp
  | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
  | neg x _ hx => rw [smul_neg]; exact neg_mem hx
theorem mulVec_mem_genLat_smul (Λ : Submodule (𝓞 E) (Fin M → E)) (I : Ideal (𝓞 E))
    (m : Matrix (Fin M) (Fin M) (R ⊗[F] E))
    (hm : ∀ y ∈ genLat F R S (Λ : Set (Fin M → E)), m *ᵥ y ∈ genLat F R S (Λ : Set (Fin M → E))) :
    ∀ y ∈ genLat F R S ((I • Λ : Submodule (𝓞 E) (Fin M → E)) : Set (Fin M → E)),
      m *ᵥ y ∈ genLat F R S ((I • Λ : Submodule (𝓞 E) (Fin M → E)) : Set (Fin M → E)) := by
  intro y hy
  induction hy using AddSubgroup.closure_induction with
  | mem z hz =>
    obtain ⟨a, ha, x, hx, rfl⟩ := hz
    induction hx using Submodule.smul_induction_on' with
    | smul i hi l hl =>
      have e : (fun j => a ⊗ₜ[F] (i • l) j) = ((1 : R) ⊗ₜ[F] (i : E)) • fun j => a ⊗ₜ[F] l j := by
        funext j
        simp [Algebra.TensorProduct.tmul_mul_tmul, Algebra.smul_def]
      rw [e, Matrix.mulVec_smul]
      exact tmul_smul_mem_genLat R S Λ I hi (hm _ (AddSubgroup.subset_closure ⟨a, ha, l, hl, rfl⟩))
    | add x hx x' hx' h1 h2 =>
      have e : (fun j => a ⊗ₜ[F] (x + x') j) = (fun j => a ⊗ₜ[F] x j) + fun j => a ⊗ₜ[F] x' j := by
        funext j
        simp [TensorProduct.tmul_add]
      rw [e, Matrix.mulVec_add]
      exact add_mem h1 h2
  | zero => simp
  | add x y _ _ hx hy => rw [Matrix.mulVec_add]; exact add_mem hx hy
  | neg x _ hx => rw [Matrix.mulVec_neg]; exact neg_mem hx
end Gen
section Adelic
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {M : ℕ}
  (σ : E →ₐ[F] E) (J : Matrix (Fin M) (Fin M) E)
theorem finMat_mul (g h : HA (AF F) σ J) : finMat σ J (g * h) = finMat σ J g * finMat σ J h := by
  unfold finMat
  exact Matrix.map_mul (f := (Algebra.TensorProduct.map (sndA F) (AlgHom.id F E)).toRingHom)
theorem finMat_one : finMat σ J (1 : HA (AF F) σ J) = 1 := by
  unfold finMat
  exact Matrix.map_one _ (map_zero _) (map_one _)
theorem finMat_inv_mul (g : HA (AF F) σ J) : finMat σ J g⁻¹ * finMat σ J g = 1 := by
  rw [← finMat_mul, inv_mul_cancel, finMat_one]
theorem finMat_mul_inv (g : HA (AF F) σ J) : finMat σ J g * finMat σ J g⁻¹ = 1 := by
  rw [← finMat_mul, mul_inv_cancel, finMat_one]
def latK (Λ : Submodule (𝓞 E) (Fin M → E)) (v : HeightOneSpectrum (𝓞 F)) (k : ℕ) :
    AddSubgroup (Fin M → Af F ⊗[F] E) :=
  latHat F E ((((v.asIdeal ^ k).map (algebraMap (𝓞 F) (𝓞 E))) • Λ : Submodule (𝓞 E) (Fin M → E)) :
    Set (Fin M → E))
theorem mulVec_mem_latK (Λ : Submodule (𝓞 E) (Fin M → E)) (v : HeightOneSpectrum (𝓞 F)) (k : ℕ)
    (m : Matrix (Fin M) (Fin M) (Af F ⊗[F] E))
    (hm : ∀ y, y ∈ latHat F E (Λ : Set (Fin M → E)) ↔ m *ᵥ y ∈ latHat F E (Λ : Set (Fin M → E)))
    {y : Fin M → Af F ⊗[F] E} (hy : y ∈ latK Λ v k) : m *ᵥ y ∈ latK Λ v k :=
  mulVec_mem_genLat_smul (Af F) (intAf F) Λ _ m (fun y hy => (hm y).1 hy) y hy
theorem stabHat_mul {Λ : Set (Fin M → E)} {g h : HA (AF F) σ J}
    (hg : GlobalTheory.Mem.Vol.StabHat F Λ (finMat σ J g)) (hh : GlobalTheory.Mem.Vol.StabHat F Λ (finMat σ J h)) :
    GlobalTheory.Mem.Vol.StabHat F Λ (finMat σ J (g * h)) := by
  intro y
  rw [finMat_mul, ← Matrix.mulVec_mulVec]
  exact (hh y).trans (hg _)
theorem stabHat_inv {Λ : Set (Fin M → E)} {g : HA (AF F) σ J}
    (hg : GlobalTheory.Mem.Vol.StabHat F Λ (finMat σ J g)) : GlobalTheory.Mem.Vol.StabHat F Λ (finMat σ J g⁻¹) := by
  intro y
  have := hg (finMat σ J g⁻¹ *ᵥ y)
  rw [Matrix.mulVec_mulVec, finMat_mul_inv, Matrix.one_mulVec] at this
  exact this.symm
theorem stabHat_one {Λ : Set (Fin M → E)} : GlobalTheory.Mem.Vol.StabHat F Λ (finMat σ J (1 : HA (AF F) σ J)) := by
  intro y
  rw [finMat_one, Matrix.one_mulVec]
def stabG (Λ : Submodule (𝓞 E) (Fin M → E)) : Subgroup (GlobalTheory.Published.SUAdelic σ J) where
  carrier := GlobalTheory.TamSU.stabSet σ J Λ
  one_mem' := stabHat_one σ J
  mul_mem' {a b} ha hb := stabHat_mul σ J ha hb
  inv_mem' {a} ha := stabHat_inv σ J ha
def congG (Λ : Submodule (𝓞 E) (Fin M → E)) (v : HeightOneSpectrum (𝓞 F)) (k : ℕ) :
    Subgroup (GlobalTheory.Published.SUAdelic σ J) where
  carrier := {h | h ∈ GlobalTheory.TamSU.stabSet σ J Λ ∧
    ∀ y ∈ latHat F E (Λ : Set (Fin M → E)), (finMat σ J h.1 - 1) *ᵥ y ∈ latK Λ v k}
  one_mem' := ⟨stabHat_one σ J, fun y _ => by
    rw [show ((1 : GlobalTheory.Published.SUAdelic σ J) : HA (AF F) σ J) = 1 from rfl, finMat_one, sub_self,
      Matrix.zero_mulVec]
    exact zero_mem _⟩
  mul_mem' {a b} ha hb := by
    refine ⟨stabHat_mul σ J ha.1 hb.1, fun y hy => ?_⟩
    have e : (finMat σ J (a * b).1 - 1) *ᵥ y =
        finMat σ J a.1 *ᵥ ((finMat σ J b.1 - 1) *ᵥ y) + (finMat σ J a.1 - 1) *ᵥ y := by
      rw [show (a * b).1 = a.1 * b.1 from rfl, finMat_mul, Matrix.mulVec_mulVec, ← Matrix.add_mulVec]
      congr 1
      rw [Matrix.mul_sub, Matrix.mul_one, sub_add_sub_cancel]
    rw [e]
    exact add_mem (mulVec_mem_latK Λ v k _ ha.1 (hb.2 y hy)) (ha.2 y hy)
  inv_mem' {a} ha := by
    refine ⟨stabHat_inv σ J ha.1, fun y hy => ?_⟩
    have e : (finMat σ J a⁻¹.1 - 1) *ᵥ y = -(finMat σ J a.1⁻¹ *ᵥ ((finMat σ J a.1 - 1) *ᵥ y)) := by
      rw [show a⁻¹.1 = a.1⁻¹ from rfl, Matrix.mulVec_mulVec, Matrix.mul_sub, finMat_inv_mul, Matrix.mul_one,
        ← Matrix.neg_mulVec, neg_sub]
    rw [e]
    exact neg_mem (mulVec_mem_latK Λ v k _ (stabHat_inv σ J ha.1) (ha.2 y hy))
end Adelic
section Local
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {M : ℕ}
  (σ : E →ₐ[F] E) (J : Matrix (Fin M) (Fin M) E)
def compLat (v : HeightOneSpectrum (𝓞 F)) (L : Set (Fin M → E)) : AddSubgroup (Fin M → Fv F v ⊗[F] E) :=
  genLat F (Fv F v) (v.adicCompletionIntegers F : Set (Fv F v)) L
def compK (Λ : Submodule (𝓞 E) (Fin M → E)) (v : HeightOneSpectrum (𝓞 F)) (k : ℕ) :
    AddSubgroup (Fin M → Fv F v ⊗[F] E) :=
  compLat v ((((v.asIdeal ^ k).map (algebraMap (𝓞 F) (𝓞 E))) • Λ : Submodule (𝓞 E) (Fin M → E)) :
    Set (Fin M → E))
theorem mulVec_mem_compK (Λ : Submodule (𝓞 E) (Fin M → E)) (v : HeightOneSpectrum (𝓞 F)) (k : ℕ)
    (m : Matrix (Fin M) (Fin M) (Fv F v ⊗[F] E))
    (hm : ∀ y, y ∈ compLat v (Λ : Set (Fin M → E)) ↔ m *ᵥ y ∈ compLat v (Λ : Set (Fin M → E)))
    {y : Fin M → Fv F v ⊗[F] E} (hy : y ∈ compK Λ v k) : m *ᵥ y ∈ compK Λ v k :=
  mulVec_mem_genLat_smul (Fv F v) _ Λ _ m (fun y hy => (hm y).1 hy) y hy
def locCong (Λ : Submodule (𝓞 E) (Fin M → E)) (v : HeightOneSpectrum (𝓞 F)) (k : ℕ) :
    Subgroup (GL (Fin M) (Fv F v ⊗[F] E)) where
  carrier := {g | g ∈ HR (Fv F v) σ J ∧ (g : Matrix (Fin M) (Fin M) (Fv F v ⊗[F] E)).det = 1 ∧
    (∀ y, y ∈ compLat v (Λ : Set (Fin M → E)) ↔
      (g : Matrix (Fin M) (Fin M) (Fv F v ⊗[F] E)) *ᵥ y ∈ compLat v (Λ : Set (Fin M → E))) ∧
    ∀ y ∈ compLat v (Λ : Set (Fin M → E)),
      ((g : Matrix (Fin M) (Fin M) (Fv F v ⊗[F] E)) - 1) *ᵥ y ∈ compK Λ v k}
  one_mem' := ⟨one_mem _, by simp, fun y => by simp, fun y _ => by simp⟩
  mul_mem' {a b} ha hb := by
    refine ⟨mul_mem ha.1 hb.1, by rw [Units.val_mul, Matrix.det_mul, ha.2.1, hb.2.1, one_mul], fun y => ?_,
      fun y hy => ?_⟩
    · rw [Units.val_mul, ← Matrix.mulVec_mulVec]
      exact (hb.2.2.1 y).trans (ha.2.2.1 _)
    · have e : ((a * b : GL (Fin M) (Fv F v ⊗[F] E)) - 1 : Matrix (Fin M) (Fin M) (Fv F v ⊗[F] E)) *ᵥ y =
          (a : Matrix (Fin M) (Fin M) (Fv F v ⊗[F] E)) *ᵥ (((b : Matrix (Fin M) (Fin M) (Fv F v ⊗[F] E)) - 1) *ᵥ y) +
            ((a : Matrix (Fin M) (Fin M) (Fv F v ⊗[F] E)) - 1) *ᵥ y := by
        rw [Units.val_mul, Matrix.mulVec_mulVec, ← Matrix.add_mulVec]
        congr 1
        rw [Matrix.mul_sub, Matrix.mul_one, sub_add_sub_cancel]
      rw [e]
      exact add_mem (mulVec_mem_compK Λ v k _ ha.2.2.1 (hb.2.2.2 y hy)) (ha.2.2.2 y hy)
  inv_mem' {a} ha := by
    have hi : ∀ y, y ∈ compLat v (Λ : Set (Fin M → E)) ↔
        ((a⁻¹ : GL (Fin M) (Fv F v ⊗[F] E)) : Matrix (Fin M) (Fin M) (Fv F v ⊗[F] E)) *ᵥ y ∈
          compLat v (Λ : Set (Fin M → E)) := by
      intro y
      have := ha.2.2.1 (((a⁻¹ : GL (Fin M) (Fv F v ⊗[F] E)) : Matrix _ _ _) *ᵥ y)
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec] at this
      exact this.symm
    refine ⟨inv_mem ha.1, ?_, hi, fun y hy => ?_⟩
    · have h := congrArg Matrix.det (Units.inv_mul a)
      rwa [Matrix.det_mul, ha.2.1, mul_one, Matrix.det_one] at h
    · have e : (((a⁻¹ : GL (Fin M) (Fv F v ⊗[F] E)) : Matrix (Fin M) (Fin M) (Fv F v ⊗[F] E)) - 1) *ᵥ y =
          -(((a⁻¹ : GL (Fin M) (Fv F v ⊗[F] E)) : Matrix _ _ _) *ᵥ (((a : Matrix (Fin M) (Fin M) (Fv F v ⊗[F] E)) - 1) *ᵥ y)) := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_sub, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one,
          ← Matrix.neg_mulVec, neg_sub]
      rw [e]
      exact neg_mem (mulVec_mem_compK Λ v k _ hi (ha.2.2.2 y hy))
end Local
section Count
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {M : ℕ}
  (σ : E →ₐ[F] E) (J : Matrix (Fin M) (Fin M) E)
end Count
end GlobalTheory.TamCnt


