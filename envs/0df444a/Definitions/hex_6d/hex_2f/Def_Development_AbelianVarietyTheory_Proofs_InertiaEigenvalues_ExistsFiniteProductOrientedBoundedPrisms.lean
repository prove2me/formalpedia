-- Prove2me | Definitions.hex_6d.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFiniteProductOrientedBoundedPrisms
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFiniteProductOrientedBoundedPrisms
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T11:40:55.964583+00:00
-- url     : https://prove2.me/theorems/6d2f5bb3-6d9e-5442-83a3-e6cfbf411547
-- title:
--   Exists Finite Product Oriented Bounded Prisms
-- statement:
--   Definitions and structural lemmas for Exists Finite Product Oriented Bounded Prisms, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsFiniteProductOrientedBoundedPrisms.lean

import Mathlib
import Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdIPowLe
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_25.hex_df.Thm_GlobalTheory_PrincipalCompletion_complete
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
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
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Prism
theorem pi_mem_iff_forall_mem_map_eval {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Type}
    [∀ i, CommRing (A i)] (K : Ideal (∀ i, A i)) (y : ∀ i, A i) :
    y ∈ K ↔ ∀ i, y i ∈ K.map (Pi.evalRingHom A i) := by
  refine ⟨fun h i => Ideal.mem_map_of_mem _ h, fun h => ?_⟩
  rw [← Finset.univ_sum_single y]
  refine Ideal.sum_mem _ fun i _ => ?_
  obtain ⟨x, hx, hxi⟩ := (Ideal.mem_map_iff_of_surjective _
    (fun b => ⟨Pi.single i b, by simp⟩ : Function.Surjective (Pi.evalRingHom A i))).1 (h i)
  have e : Pi.single i (y i) = Pi.single i 1 * x := by
    ext j
    by_cases hj : j = i
    · subst hj; simp [← hxi]
    · simp [hj]
  rw [e]; exact K.mul_mem_left _ hx
theorem smodEq_smul_top_iff {B : Type} [CommRing B] (K : Ideal B) (x y : B) :
    x ≡ y [SMOD (K • ⊤ : Submodule B B)] ↔ x - y ∈ K := by
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
theorem mem_nonZeroDivisors_of_invertible_span {A : Type} [CommRing A] {q : A}
    (h : Module.Invertible A ↥(Ideal.span {q})) : q ∈ nonZeroDivisors A := by
  have key : ∀ x : A, x * q = 0 → x = 0 := by
    intro x hx
    apply (Module.Invertible.toModuleEnd_bijective A ↥(Ideal.span {q})).1
    ext ⟨m, hm⟩
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hm
    simp
    linear_combination c * hx
  exact mem_nonZeroDivisors_iff.2 ⟨fun x hx => key x (by rw [mul_comm]; exact hx), key⟩
def Delta.pi {l : ℕ} {ι : Type} {A : ι → Type} [∀ i, CommRing (A i)] (D : ∀ i, Delta l (A i)) :
    Delta l (∀ i, A i) where
  δ a i := (D i).δ (a i)
  δ_one := funext fun i => by simpa using (D i).δ_one
  δ_mul a b := funext fun i => by simpa using (D i).δ_mul (a i) (b i)
  δ_add a b := funext fun i => by simpa [Finset.sum_apply] using (D i).δ_add (a i) (b i)
  φ := RingHom.pi fun i => (D i).φ.comp (Pi.evalRingHom A i)
  φ_eq a := funext fun i => (D i).φ_eq (a i)
variable {l : ℕ} {R : Type} [CommRing R] {ι : Type} [Fintype ι]
theorem pi_mem_span_iff (C : ι → Obj l R) (t : ∀ i, (C i).A)
    (ht : ∀ i, (C i).I = Ideal.span {t i}) (x : ∀ i, (C i).A) :
    x ∈ Ideal.span {t} ↔ ∀ i, x i ∈ (C i).I := by
  classical
  rw [pi_mem_iff_forall_mem_map_eval]
  simp [Ideal.map_span, ht]
theorem pi_mem_nonZeroDivisors (C : ι → Obj l R) (t : ∀ i, (C i).A)
    (ht : ∀ i, (C i).I = Ideal.span {t i}) : t ∈ nonZeroDivisors (∀ i, (C i).A) := by
  have hz : ∀ i, t i ∈ nonZeroDivisors (C i).A := fun i =>
    mem_nonZeroDivisors_of_invertible_span (ht i ▸ (C i).inv)
  refine mem_nonZeroDivisors_iff.2 ⟨fun x hx => funext fun i => ?_, fun x hx => funext fun i => ?_⟩
  · exact (mem_nonZeroDivisors_iff.1 (hz i)).1 (x i) (congrFun hx i)
  · exact (mem_nonZeroDivisors_iff.1 (hz i)).2 (x i) (congrFun hx i)
theorem pi_isAdicComplete (C : ι → Obj l R) (t : ∀ i, (C i).A)
    (ht : ∀ i, (C i).I = Ideal.span {t i}) :
    IsAdicComplete (Ideal.span {((l : ℕ) : ∀ i, (C i).A)} ⊔ Ideal.span {t}) (∀ i, (C i).A) := by
  classical
  have hJ : ∀ (m : ℕ) (y : ∀ i, (C i).A),
      y ∈ (Ideal.span {((l : ℕ) : ∀ i, (C i).A)} ⊔ Ideal.span {t}) ^ m ↔
        ∀ i, y i ∈ (Ideal.span {((l : ℕ) : (C i).A)} ⊔ (C i).I) ^ m := by
    intro m y
    rw [pi_mem_iff_forall_mem_map_eval]
    simp [Ideal.map_pow, Ideal.map_sup, Ideal.map_span, ht]
  refine { haus' := fun x hx => funext fun i => ?_, prec' := fun f hf => ?_ }
  · refine (C i).complete.toIsHausdorff.haus' (x i) fun n => ?_
    rw [smodEq_smul_top_iff]
    have := (hJ n _).1 ((smodEq_smul_top_iff _ _ _).1 (hx n)) i
    simpa using this
  · choose L hL using fun i => (C i).complete.toIsPrecomplete.prec' (fun n => f n i)
      (fun {m n} hmn => (smodEq_smul_top_iff _ _ _).2 (by
        have := (hJ m _).1 ((smodEq_smul_top_iff _ _ _).1 (hf hmn)) i
        simpa using this))
    exact ⟨fun i => L i, fun n => (smodEq_smul_top_iff _ _ _).2 ((hJ n _).2 fun i => by
      simpa using (smodEq_smul_top_iff _ _ _).1 (hL i n))⟩
theorem pi_l_mem (C : ι → Obj l R) (t : ∀ i, (C i).A) (ht : ∀ i, (C i).I = Ideal.span {t i}) :
    ((l : ℕ) : ∀ i, (C i).A) ∈ Ideal.span {t} ⊔ (Ideal.span {t}).map (Delta.pi fun i => (C i).D).φ := by
  have h : ∀ i, ∃ a b : (C i).A, a * t i + b * (C i).D.φ (t i) = (l : (C i).A) := by
    intro i
    have := (C i).l_mem
    rw [ht i, Ideal.map_span, Set.image_singleton, Submodule.mem_sup] at this
    obtain ⟨y, hy, z, hz, e⟩ := this
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hy
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 hz
    exact ⟨a, b, e⟩
  choose a b hab using h
  rw [Submodule.mem_sup]
  refine ⟨a * t, Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _),
    b * (Delta.pi fun i => (C i).D).φ t,
    Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _)),
    funext fun i => ?_⟩
  exact hab i
theorem quot_natCast_pow_mul_eq_zero_iff {B : Type} [CommRing B] (K : Ideal B) (l m : ℕ) (a : B) :
    ((l : B ⧸ K)) ^ m * Ideal.Quotient.mk K a = 0 ↔ (l : B) ^ m * a ∈ K := by
  rw [← map_natCast (Ideal.Quotient.mk K), ← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
theorem pi_bdd (C : ι → Obj l R) (t : ∀ i, (C i).A) (ht : ∀ i, (C i).I = Ideal.span {t i}) :
    ∃ N : ℕ, ∀ x : (∀ i, (C i).A) ⧸ Ideal.span {t},
      (∃ m : ℕ, ((l : ℕ) : (∀ i, (C i).A) ⧸ Ideal.span {t}) ^ m * x = 0) →
        ((l : ℕ) : (∀ i, (C i).A) ⧸ Ideal.span {t}) ^ N * x = 0 := by
  choose n hn using fun i => (C i).bdd
  refine ⟨Finset.univ.sup n, fun x ⟨m, hm⟩ => ?_⟩
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [quot_natCast_pow_mul_eq_zero_iff, pi_mem_span_iff C t ht] at hm ⊢
  intro i
  have h1 := hn i (Ideal.Quotient.mk _ (a i)) ⟨m, (quot_natCast_pow_mul_eq_zero_iff _ _ _ _).2
    (by simpa using hm i)⟩
  rw [quot_natCast_pow_mul_eq_zero_iff] at h1
  have hle : n i ≤ Finset.univ.sup n := Finset.le_sup (Finset.mem_univ i)
  have e : ((l : ℕ) : ∀ i, (C i).A) ^ Finset.univ.sup n * a =
      ((l : ℕ) : ∀ i, (C i).A) ^ (Finset.univ.sup n - n i) * (((l : ℕ) : ∀ i, (C i).A) ^ n i * a) := by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
  rw [e]
  simpa using Ideal.mul_mem_left _ ((l : (C i).A) ^ (Finset.univ.sup n - n i)) h1
end GlobalTheory.Prism
namespace GlobalTheory.Prism
variable {l : ℕ} {R : Type} [CommRing R] {ι : Type} [Fintype ι]
def piQuotMap (C : ι → Obj l R) : (∀ i, (C i).A) →+* ∀ i, (C i).A ⧸ (C i).I :=
  RingHom.pi fun i => (Ideal.Quotient.mk (C i).I).comp (Pi.evalRingHom _ i)
theorem piQuotMap_surjective (C : ι → Obj l R) : Function.Surjective (piQuotMap C) := fun y =>
  ⟨fun i => (Ideal.Quotient.mk_surjective (y i)).choose,
    funext fun i => (Ideal.Quotient.mk_surjective (y i)).choose_spec⟩
theorem piQuotMap_ker (C : ι → Obj l R) (t : ∀ i, (C i).A) (ht : ∀ i, (C i).I = Ideal.span {t i}) :
    RingHom.ker (piQuotMap C) = Ideal.span {t} := by
  ext x
  rw [RingHom.mem_ker, pi_mem_span_iff C t ht, funext_iff]
  exact forall_congr' fun i => Ideal.Quotient.eq_zero_iff_mem
def piQuotEquiv (C : ι → Obj l R) (t : ∀ i, (C i).A) (ht : ∀ i, (C i).I = Ideal.span {t i}) :
    (∀ i, (C i).A) ⧸ Ideal.span {t} ≃+* ∀ i, (C i).A ⧸ (C i).I :=
  (Ideal.quotEquivOfEq (piQuotMap_ker C t ht).symm).trans
    (RingHom.quotientKerEquivOfSurjective (piQuotMap_surjective C))
theorem piQuotEquiv_mk (C : ι → Obj l R) (t : ∀ i, (C i).A) (ht : ∀ i, (C i).I = Ideal.span {t i})
    (a : ∀ i, (C i).A) :
    piQuotEquiv C t ht (Ideal.Quotient.mk _ a) = fun i => Ideal.Quotient.mk (C i).I (a i) := rfl
def Obj.pi (C : ι → Obj l R) (t : ∀ i, (C i).A) (ht : ∀ i, (C i).I = Ideal.span {t i}) :
    Obj l R where
  A := ∀ i, (C i).A
  D := Delta.pi fun i => (C i).D
  I := Ideal.span {t}
  inv := invertible_span_singleton (pi_mem_nonZeroDivisors C t ht)
  complete := pi_isAdicComplete C t ht
  l_mem := pi_l_mem C t ht
  bdd := pi_bdd C t ht
  str := (piQuotEquiv C t ht).symm.toRingHom.comp (RingHom.pi fun i => (C i).str)
theorem piQuotEquiv_str (C : ι → Obj l R) (t : ∀ i, (C i).A) (ht : ∀ i, (C i).I = Ideal.span {t i})
    (r : R) : piQuotEquiv C t ht ((Obj.pi C t ht).str r) = fun i => (C i).str r :=
  (piQuotEquiv C t ht).apply_symm_apply (fun i => (C i).str r)
def Hom.piEval (C : ι → Obj l R) (t : ∀ i, (C i).A) (ht : ∀ i, (C i).I = Ideal.span {t i})
    (i : ι) : Hom (Obj.pi C t ht) (C i) where
  f := Pi.evalRingHom (fun i => (C i).A) i
  f_δ _ := rfl
  f_I a h := (pi_mem_span_iff C t ht a).1 h i
  f_str r a h := by
    have := congrArg (piQuotEquiv C t ht) h
    exact congrFun ((piQuotEquiv_mk C t ht a).symm.trans (this.trans (piQuotEquiv_str C t ht r))) i
def Hom.piLift (C : ι → Obj l R) (t : ∀ i, (C i).A) (ht : ∀ i, (C i).I = Ideal.span {t i})
    (Z : Obj l R) (a : ∀ i, Hom Z (C i)) : Hom Z (Obj.pi C t ht) where
  f := RingHom.pi fun i => (a i).f
  f_δ z := funext fun i => (a i).f_δ z
  f_I z hz := (pi_mem_span_iff C t ht _).2 fun i => (a i).f_I z hz
  f_str r z h := (piQuotEquiv C t ht).injective ((piQuotEquiv_mk C t ht _).trans
    ((funext fun i => (a i).f_str r z h).trans (piQuotEquiv_str C t ht r).symm))
end GlobalTheory.Prism
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal


