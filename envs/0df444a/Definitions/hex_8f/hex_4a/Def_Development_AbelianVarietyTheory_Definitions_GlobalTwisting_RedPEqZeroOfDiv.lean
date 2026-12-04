-- Prove2me | Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
-- name    : Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T10:25:22.52833+00:00
-- url     : https://prove2.me/theorems/8f4a7221-adf8-55b1-8a70-f0d300e24bce
-- title:
--   Red PEq Zero Of Div
-- statement:
--   Definitions and structural lemmas for Red PEq Zero Of Div, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/RedPEqZeroOfDiv.lean

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open NumberField IsDedekindDomain Module
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
namespace GlobalTheory.TopStep
section Local
variable {E : Type} [Field E] [NumberField E] (P : HeightOneSpectrum (𝓞 E))
def intRing : Subring E where
  carrier := {a | IntAt P a}
  mul_mem' := IntAt.mul
  one_mem' := by simpa using IntAt.coe P 1
  add_mem' := IntAt.add
  zero_mem' := by simpa using IntAt.coe P 0
  neg_mem' := fun {a} ha => by
    have h := (IntAt.coe P (-1)).mul ha
    simpa using h
def redHom : intRing P →+* 𝓞 E ⧸ P.asIdeal where
  toFun a := redP P a.1
  map_one' := by simpa using reduction_coe P 1
  map_mul' a b := reduction_mul a.2 b.2
  map_zero' := by simpa using reduction_coe P 0
  map_add' a b := reduction_add a.2 b.2
variable {P}
theorem intAt_zero : IntAt P (0 : E) := (intRing P).zero_mem
theorem intAt_one : IntAt P (1 : E) := (intRing P).one_mem
theorem intAt_sum {ι : Type} (s : Finset ι) {f : ι → E} (h : ∀ i ∈ s, IntAt P (f i)) : IntAt P (∑ i ∈ s, f i) :=
  (intRing P).sum_mem h
theorem reduction_one₂ : redP P (1 : E) = 1 := map_one (redHom P)
theorem reduction_zero : redP P (0 : E) = 0 := map_zero (redHom P)
theorem reduction_sum₂ {ι : Type} (s : Finset ι) {f : ι → E} (h : ∀ i ∈ s, IntAt P (f i)) :
    redP P (∑ i ∈ s, f i) = ∑ i ∈ s, redP P (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using reduction_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, reduction_add (h a (Finset.mem_insert_self _ _))
      (intAt_sum s fun i hi => h i (Finset.mem_insert_of_mem hi)), ih fun i hi => h i (Finset.mem_insert_of_mem hi)]
end Local
section Red
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {P : HeightOneSpectrum (𝓞 E)}
theorem mem_stdAt {x : Sp E n} : x ∈ stdAt E n P ↔ ∀ i, IntAt P (x i) := mem_localization_standardLattice P x
theorem single_mem_stdAt (j : Fin n) : (Pi.single j 1 : Sp E n) ∈ stdAt E n P := mem_stdAt.2 fun i => by
  by_cases h : i = j
  · subst h; simpa using intAt_one
  · simpa [h] using intAt_zero
theorem apply_eq_sum {m : ℕ} (f : Sp E n →ₗ[E] Sp E m) (x : Sp E n) (i : Fin m) :
    f x i = ∑ j, x j * f (Pi.single j 1) i := by
  conv_lhs => rw [← Finset.univ_sum_single x]
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : (Pi.single j (x j) : Sp E n) = x j • (Pi.single j 1 : Sp E n) := by rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [this, map_smul, Pi.smul_apply, smul_eq_mul]
theorem glint_mem (k : GLint E n P) {x : Sp E n} (hx : x ∈ stdAt E n P) : k.1 x ∈ stdAt E n P := (k.2 x).2 hx
theorem glint_entry (k : GLint E n P) (i j : Fin n) : IntAt P (k.1 (Pi.single j 1) i) :=
  mem_stdAt.1 (glint_mem k (single_mem_stdAt j)) i
def redMat (k : GLint E n P) : Matrix (Fin n) (Fin n) (𝓞 E ⧸ P.asIdeal) :=
  Matrix.of fun i j => redP P (k.1 (Pi.single j 1) i)
theorem redV_apply (k : GLint E n P) {x : Sp E n} (hx : x ∈ stdAt E n P) :
    redV P (k.1 x) = (redMat k).mulVec (redV P x) := by
  funext i
  show redP P ((k.1 : Sp E n →ₗ[E] Sp E n) x i) = ∑ j, redP P (k.1 (Pi.single j 1) i) * redP P (x j)
  rw [apply_eq_sum]
  refine (reduction_sum₂ _ fun j _ => (mem_stdAt.1 hx j).mul (glint_entry k i j)).trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [mul_comm (redP P _)]
  exact reduction_mul (mem_stdAt.1 hx j) (glint_entry k i j)
theorem redV_single (j : Fin n) : redV P (Pi.single j 1 : Sp E n) = Pi.single j 1 := by
  funext i
  by_cases h : i = j
  · subst h; simpa [redV] using reduction_one₂
  · simpa [redV, h] using reduction_zero
theorem redMat_eq (k : GLint E n P) {A : Matrix (Fin n) (Fin n) (𝓞 E ⧸ P.asIdeal)}
    (h : ∀ x ∈ stdAt E n P, redV P (k.1 x) = A.mulVec (redV P x)) : redMat k = A := by
  ext i j
  have := congrFun (h _ (single_mem_stdAt j)) i
  rw [redV_single, Matrix.mulVec_single_one] at this
  exact this
variable (n P) in

def redGL : GLint E n P →* GL (Fin n) (𝓞 E ⧸ P.asIdeal) :=
  MonoidHom.toHomUnits
    { toFun := redMat
      map_one' := redMat_eq _ fun x _ => by rw [Matrix.one_mulVec]; rfl
      map_mul' := fun a b => redMat_eq _ fun x hx => by
        rw [← Matrix.mulVec_mulVec, ← redV_apply b hx, ← redV_apply a (glint_mem b hx)]
        rfl }
variable (n P) in

def prinCong (c : ℕ) : Subgroup (GLint E n P) where
  carrier := {k | ∀ x ∈ stdAt E n P, ((qOf P : E) ^ c)⁻¹ • (k.1 x - x) ∈ stdAt E n P}
  one_mem' := fun x _ => by
    show ((qOf P : E) ^ c)⁻¹ • (x - x) ∈ _
    rw [sub_self, smul_zero]
    exact zero_mem _
  mul_mem' := fun {a b} ha hb x hx => by
    have e : (a * b).1 x - x = (a.1 (b.1 x) - b.1 x) + (b.1 x - x) := by
      show a.1 (b.1 x) - x = _
      abel
    rw [e, smul_add]
    exact add_mem (ha _ (glint_mem b hx)) (hb x hx)
  inv_mem' := fun {a} ha x hx => by
    have e : (a⁻¹).1 x - x = -(a.1 ((a⁻¹).1 x) - (a⁻¹).1 x) := by
      have : a.1 ((a⁻¹).1 x) = x := LinearEquiv.apply_symm_apply a.1 x
      rw [this]
      abel
    rw [e, smul_neg]
    exact neg_mem (ha _ (glint_mem a⁻¹ hx))
instance (c : ℕ) : (prinCong n P c).Normal where
  conj_mem k hk g x hx := by
    have e : (g * k * g⁻¹).1 x - x = g.1 (k.1 ((g⁻¹).1 x) - (g⁻¹).1 x) := by
      have : g.1 ((g⁻¹).1 x) = x := LinearEquiv.apply_symm_apply g.1 x
      rw [map_sub, this]
      rfl
    rw [e, ← map_smul]
    exact glint_mem g (hk _ (glint_mem g⁻¹ hx))
end Red
section Sum
variable {E : Type} [Field E] {N n : ℕ} (hN : N = n + 1)
def prH (E : Type) [Field E] {N n : ℕ} (hN : N = n + 1) : Sp E N →ₗ[E] Sp E n := LinearMap.funLeft E E (Br.iC hN)
theorem prH_apply (x : Sp E N) (i : Fin n) : prH E hN x i = x (Br.iC hN i) := rfl
theorem idx_cases (l : Fin N) : (∃ i, l = Br.iC hN i) ∨ l = Br.iL hN := by
  by_cases h : l.1 < n
  · exact Or.inl ⟨⟨l.1, h⟩, rfl⟩
  · exact Or.inr (Fin.ext (by have := l.2; show l.1 = n; omega))
theorem ext_prH {x y : Sp E N} (h1 : prH E hN x = prH E hN y) (h2 : x (Br.iL hN) = y (Br.iL hN)) : x = y := by
  funext l
  rcases idx_cases hN l with ⟨i, rfl⟩ | rfl
  · exact congrFun h1 i
  · exact h2
def sumL (g : Sp E n →ₗ[E] Sp E n) (t : E) : Sp E N →ₗ[E] Sp E N :=
  LinearMap.pi fun l => if h : l.1 < n then LinearMap.proj (⟨l.1, h⟩ : Fin n) ∘ₗ g ∘ₗ prH E hN else t • LinearMap.proj l
theorem prH_sumL (g : Sp E n →ₗ[E] Sp E n) (t : E) (x : Sp E N) : prH E hN (sumL hN g t x) = g (prH E hN x) := by
  funext i
  rw [prH_apply, sumL, LinearMap.pi_apply, dif_pos (show (Br.iC hN i).1 < n from i.2)]
  rfl
theorem sumL_last (g : Sp E n →ₗ[E] Sp E n) (t : E) (x : Sp E N) : sumL hN g t x (Br.iL hN) = t * x (Br.iL hN) := by
  rw [sumL, LinearMap.pi_apply, dif_neg (show ¬ (Br.iL hN).1 < n from lt_irrefl n)]
  rfl
def sumE (g : Sp E n ≃ₗ[E] Sp E n) (t : Eˣ) : Sp E N ≃ₗ[E] Sp E N :=
  LinearEquiv.ofLinear (sumL hN (g : Sp E n →ₗ[E] Sp E n) t) (sumL hN (g.symm : Sp E n →ₗ[E] Sp E n) (t⁻¹ : Eˣ))
    (LinearMap.ext fun x => ext_prH hN (by simp [prH_sumL]) (by simp [sumL_last]))
    (LinearMap.ext fun x => ext_prH hN (by simp [prH_sumL]) (by simp [sumL_last]))
theorem prH_sumE (g : Sp E n ≃ₗ[E] Sp E n) (t : Eˣ) (x : Sp E N) : prH E hN (sumE hN g t x) = g (prH E hN x) :=
  prH_sumL hN _ _ x
theorem sumE_last (g : Sp E n ≃ₗ[E] Sp E n) (t : Eˣ) (x : Sp E N) : sumE hN g t x (Br.iL hN) = t * x (Br.iL hN) :=
  sumL_last hN _ _ x
theorem sumE_mul (g g' : Sp E n ≃ₗ[E] Sp E n) (t t' : Eˣ) : sumE hN (g * g') (t * t') = sumE hN g t * sumE hN g' t' :=
  LinearEquiv.ext fun x => ext_prH hN (by simp only [LinearEquiv.mul_apply, prH_sumE])
    (by simp only [LinearEquiv.mul_apply, sumE_last, Units.val_mul, mul_assoc])
theorem sumE_one : sumE hN (1 : Sp E n ≃ₗ[E] Sp E n) 1 = 1 :=
  LinearEquiv.ext fun x => ext_prH hN (by rw [prH_sumE]; rfl) (by rw [sumE_last, Units.val_one, one_mul]; rfl)
variable [NumberField E] [StarRing E]
variable {P : HeightOneSpectrum (𝓞 E)}
theorem mem_stdAt_succ {x : Sp E N} : x ∈ stdAt E N P ↔ prH E hN x ∈ stdAt E n P ∧ IntAt P (x (Br.iL hN)) := by
  rw [mem_stdAt, mem_stdAt]
  refine ⟨fun h => ⟨fun i => h _, h _⟩, fun h l => ?_⟩
  rcases idx_cases hN l with ⟨i, rfl⟩ | rfl
  · exact h.1 i
  · exact h.2
variable (P) in

def extI : GLint E n P →* GLint E N P where
  toFun j := ⟨sumE hN j.1 1, fun x => by
    rw [mem_stdAt_succ hN, mem_stdAt_succ hN, prH_sumE, sumE_last, Units.val_one, one_mul, j.2]⟩
  map_one' := Subtype.ext (sumE_one hN)
  map_mul' a b := Subtype.ext (by
    have := sumE_mul hN a.1 b.1 1 1
    rwa [one_mul] at this)
end Sum
section Lift
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
def IsLiftFr (d : Deco E n ST SG) (w : SG) (f : Sp E n ≃ₗ[E] Sp E n) : Prop :=
  (∀ x, f x ∈ d.at w.1 ↔ x ∈ stdAt E n w.1) ∧ ∀ x ∈ stdAt E n w.1, d.be w (f x) = redV w.1 x
def passFr {d : Deco E n ST SG} {w : SG} (γ : Sp E n ≃ₗ[E] Sp E n) (h : GLG E n SG) {f f' : Sp E n ≃ₗ[E] Sp E n}
    (hf : IsLiftFr d w f) (hf' : IsLiftFr (d.act γ h) w f') : GLint E n w.1 :=
  ⟨f'⁻¹ * γ * f, fun x => by
    rw [← hf'.1, ← hf.1]
    show f' (f'.symm (γ (f x))) ∈ localization₂ w.1.asIdeal (gmap γ d.N) ↔ _
    rw [LinearEquiv.apply_symm_apply, mem_localization_gmap, LinearEquiv.symm_apply_apply]⟩
variable {N : ℕ} (hN : N = n + 1)
end Lift
end GlobalTheory.TopStep


