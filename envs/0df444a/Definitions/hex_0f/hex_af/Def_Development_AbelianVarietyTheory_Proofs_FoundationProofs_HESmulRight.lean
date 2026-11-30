-- Prove2me | Definitions.hex_0f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HESmulRight
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_HESmulRight
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T08:05:04.825316+00:00
-- url     : https://prove2.me/theorems/0faf49bd-4495-4687-afb0-99ede3840f19
-- title:
--   HESmul Right
-- statement:
--   Definitions and structural lemmas for HESmul Right, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HESmulRight.lean

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPoint
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
namespace GlobalTheory.InertSign
abbrev Lat (D : D7) (n : ℕ) : Type := Submodule (𝓞 D.host.E) (Fin n → D.host.E)
def hE (D : D7) {n : ℕ} (x y : Fin n → D.host.E) : D.host.E := ∑ i, x i * D.host.conj (y i)
def IntE (D : D7) (e : D.host.E) : Prop := e ∈ (algebraMap (𝓞 D.host.E) D.host.E).range
def sgO (D : D7) : 𝓞 D.host.E →+* 𝓞 D.host.E :=
  MulSemiringAction.toRingHom (D.host.E ≃ₐ[ℚ] D.host.E) (𝓞 D.host.E) D.host.conj
theorem hE_add_left (D : D7) {n : ℕ} (x x' y : Fin n → D.host.E) : hE D (x + x') y = hE D x y + hE D x' y := by
  simp only [hE, Pi.add_apply, add_mul, Finset.sum_add_distrib]
theorem hE_smul_left (D : D7) {n : ℕ} (a : D.host.E) (x y : Fin n → D.host.E) : hE D (a • x) y = a * hE D x y := by
  simp only [hE, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
theorem IntE.conj {D : D7} {e : D.host.E} (h : IntE D e) : IntE D (D.host.conj e) := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨sgO D a, rfl⟩
def nbM (D : D7) {n : ℕ} (B : Lat D n) (x : Fin n → D.host.E) : Lat D n where
  carrier := {y | y ∈ B ∧ IntE D (hE D y x)}
  add_mem' := fun {a b} ha hb => ⟨B.add_mem ha.1 hb.1, by rw [hE_add_left]; exact add_mem ha.2 hb.2⟩
  zero_mem' := ⟨B.zero_mem, by simp only [hE, Pi.zero_apply, zero_mul, Finset.sum_const_zero]; exact zero_mem _⟩
  smul_mem' := fun c a ha => ⟨B.smul_mem c ha.1, by
    rw [← algebraMap_smul D.host.E c a, hE_smul_left]; exact mul_mem ⟨c, rfl⟩ ha.2⟩
def nbr (D : D7) {n : ℕ} (B : Lat D n) (x : Fin n → D.host.E) : Lat D n :=
  nbM D B x ⊔ Submodule.span (𝓞 D.host.E) {x}
def NbD (D : D7) {n : ℕ} (P : Ideal (𝓞 D.host.E)) (B : Lat D n) (x : Fin n → D.host.E) : Prop :=
  x ∉ B ∧ (∀ p ∈ P, p • x ∈ B) ∧ IntE D (hE D x x)
def Tri (D : D7) {n : ℕ} (P : Ideal (𝓞 D.host.E)) (A B C : Lat D n) : Prop :=
  SD D A ∧ SD D B ∧ SD D C ∧ ∃ (M : Lat D n) (b x : Fin n → D.host.E),
    A = M ⊔ Submodule.span (𝓞 D.host.E) {b + x} ∧ B = M ⊔ Submodule.span (𝓞 D.host.E) {b} ∧
    C = M ⊔ Submodule.span (𝓞 D.host.E) {x} ∧ (∀ p ∈ P, p • b ∈ M ∧ p • x ∈ M) ∧ ¬ IntE D (hE D b x)
def Bet (D : D7) {n : ℕ} (L₁ L₂ L₃ : Lat D n) : Prop := L₂ ≤ (L₁ ⊓ L₂) ⊔ (L₂ ⊓ L₃) ∧ L₁ ⊓ L₃ ≤ L₂
def cT (D : D7) {m n : ℕ} (s : Matrix (Fin m) (Fin n) D.host.E) : Matrix (Fin n) (Fin m) D.host.E :=
  (s.map D.host.conj).transpose
def SAt (D : D7) {n : ℕ} (q : ℕ) (s : Matrix (Fin n) (Fin n) D.host.E) (L L₁ : Lat D n) : Prop :=
  ∃ m : ℕ, Nat.Coprime m q ∧ (∀ v ∈ L, (m : D.host.E) • s.mulVec v ∈ L₁) ∧
    ∀ v ∈ L₁, (m : D.host.E) • (cT D s).mulVec v ∈ L
def Iid (D : D7) (cc : Ideal (𝓞 D.host.K)) : Submodule (𝓞 D.host.E) D.host.E :=
  Submodule.span (𝓞 D.host.E) {t | ∃ c ∈ cc, ∃ a ∈ (D.host.AA0 : Submodule (𝓞 D.host.E) D.host.E),
    t = ((c : D.host.K) : D.host.E) * a}
def RL (D : D7) (cc : Ideal (𝓞 D.host.K)) {N N' : ℕ} (L : Lat D N) (L' : Lat D N') :
    Submodule (𝓞 D.host.E) (Matrix (Fin N') (Fin N) D.host.E) :=
  Submodule.span (𝓞 D.host.E) {z | ∃ t ∈ Iid D cc, ∃ A ∈ homL D L L', z = t • A}
def bc (D : D7) (T : Tor D) {N N' : ℕ} (x y : VC D N N') : ℂ :=
  Complex.exp (-(Real.pi : ℂ) * Complex.I *
    ((Real.sqrt D.host.d * (Hf D T x y).re + (Hf D T x y).im : ℝ) : ℂ))
def Nice (D : D7) (T : Tor D) {N N' : ℕ} (A : AddSubgroup (VC D N N')) : Prop :=
  (∀ x ∈ A, ∀ F, Wd D T x F = fun z => al D T x * U D T x F z) ∧ (∀ x ∈ A, ∀ y ∈ A, bc D T x y = 1) ∧
    ∀ x, (∀ y ∈ A, bc D T x y = bc D T y x) → x ∈ A
def Trip (D : D7) (T : Tor D) {N N' : ℕ} (A₁ A₂ A₃ : AddSubgroup (VC D N N')) (e : VC D N N' → ℂ) (μ : ℂ) : Prop :=
  Nice D T A₁ ∧ Nice D T A₂ ∧ Nice D T A₃ ∧ (A₁.addSubgroupOf A₂).index ≠ 0 ∧ (A₂.addSubgroupOf A₃).index ≠ 0 ∧
    (A₁.addSubgroupOf A₃).index ≠ 0 ∧ e ∈ ThSp D T A₁ ∧ e ≠ 0 ∧ μ ^ 8 = 1 ∧
    Iop D T A₂ A₃ (Iop D T A₁ A₂ e) = fun z => μ * Iop D T A₁ A₃ e z
def Dist {V : Type} [AddCommGroup V] (A₁ A₂ A₃ : AddSubgroup V) : Prop :=
  ∀ x ∈ A₂, ∀ y ∈ A₃, x + y ∈ A₁ → x ∈ (A₁ ⊓ A₂) ⊔ (A₂ ⊓ A₃)
def TriDat (D : D7) (T : Tor D) {N N' : ℕ} (A₁ A₂ A₃ : AddSubgroup (VC D N N')) (P : Ideal (𝓞 D.host.E)) (r : ℕ) : Prop :=
  ∃ (X Y : Fin r → 𝓞 D.host.E →+ VC D N N') (φ : Fin r → 𝓞 D.host.E →+ ℂ),
    (∀ i j a a', Hf D T (Y i a') (X j a) = if i = j then φ i (a' * sgO D a) else 0) ∧
    (∀ i a, X i a ∈ A₂ ∧ Y i a ∈ A₃ ∧ X i a + Y i a ∈ A₁) ∧
    (∀ i, ∀ p ∈ P, X i p ∈ A₁ ⊓ A₃ ∧ Y i p ∈ A₁ ⊓ A₂) ∧
    (∀ z ∈ A₂, ∃ a : Fin r → 𝓞 D.host.E, z - ∑ i, X i (a i) ∈ A₁ ⊓ A₃) ∧
    (∀ z ∈ A₃, ∃ a : Fin r → 𝓞 D.host.E, z - ∑ i, Y i (a i) ∈ A₁ ⊓ A₂) ∧
    (∀ a : Fin r → 𝓞 D.host.E, ∑ i, X i (a i) ∈ A₁ → ∀ i, a i ∈ P) ∧
    (∀ a : Fin r → 𝓞 D.host.E, ∑ i, Y i (a i) ∈ A₂ → ∀ i, a i ∈ P)
end GlobalTheory.InertSign


