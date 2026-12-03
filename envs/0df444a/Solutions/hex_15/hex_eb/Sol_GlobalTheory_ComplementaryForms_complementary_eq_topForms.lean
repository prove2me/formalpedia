-- Prove2me | solution 1 for GlobalTheory.ComplementaryForms.complementary_eq_topForms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T00:52:33.632371+00:00
-- url     : https://prove2.me/submissions/e72c0b81-c59e-4b32-8f4f-8387c12b5151

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_39.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemTraceDualLocalizationIffForallRegularFormStatement
import Definitions.hex_6f.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemOfForallHeightOneLocalizationIntegrallyClosedStatement
import Definitions.hex_08.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalKaehlerDBasisSmoothSubalgebraStatement
import Definitions.hex_bc.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KahlerFormsOverSubalgebraClosurePropertiesStatement
import Definitions.hex_05.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplementaryModuleEqTopFormsOfFiniteCover
import Theorems.hex_25.hex_a5.Thm_GlobalTheory_ComplementaryForms_height_under_eq_one
import Theorems.hex_f0.hex_ae.Thm_GlobalTheory_ComplementaryForms_exists_basis_D
import Theorems.hex_7c.hex_d6.Thm_GlobalTheory_ComplementaryForms_local_frame
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_b7.hex_8b.Thm_GlobalTheory_T_exists_local_kaehlerD_basis_smooth_subalgebra
import Theorems.hex_39.hex_81.Thm_GlobalTheory_T_kahlerFormsOverSubalgebra_closure_properties
import Theorems.hex_5a.hex_d2.Thm_GlobalTheory_T_mem_of_forall_heightOne_localization_integrallyClosed
import Theorems.hex_1b.hex_cb.Thm_GlobalTheory_T_mem_traceDual_localization_iff_forall_regularForm_alt
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_b4.hex_b7.Thm_GlobalTheory_dlogWedge_empty
import Theorems.hex_12.hex_20.Thm_GlobalTheory_fracKaehlerBasis_apply
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_7f.hex_35.Thm_GlobalTheory_ordTop_vw_zero
import Theorems.hex_49.hex_1b.Thm_GlobalTheory_topFormCoeff_topFormGen
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_4a.hex_37.Thm_P2M_GlobalTheory_formMap__Multi_014b852379ac
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.dlogWedge_empty
attribute [local simp] GlobalTheory.fracKaehlerBasis_apply
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] GlobalTheory.ordTop_vw_zero
attribute [local simp] GlobalTheory.topFormCoeff_topFormGen
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_formMap__Multi_014b852379ac
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15



set_option autoImplicit false
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open GlobalTheory GlobalTheory.ComplementaryForms
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
namespace GlobalTheory.ComplementaryForms
theorem _root_.solution : ∀ (k F K : Type) [Field k] [CharZero k] [Field F] [Field K] [Algebra k F] [Algebra k K] [Algebra F K] [IsScalarTower k F K] [FiniteDimensional F K] (d : ℕ) (u : Fin d → F), AlgebraicIndependent k u → ∀ (A : Subalgebra k F) [IsFractionRing A F], A = Algebra.adjoin k (Set.range u) → ∀ (B : Subalgebra k K), B = (integralClosure A K).restrictScalars k → Algebra.Smooth k B → ∀ τ : DR k K →ₗ[K] K, τ (ExteriorAlgebra.ιMulti K d fun j => D k K (algebraMap F K (u j))) = 1 → ∀ z : K, (∀ b : B, Algebra.trace F K (z * b) ∈ A) ↔ ∃ y ∈ omB k K B d, τ y = z := by
  intro k F K _ _ _ _ _ _ _ _ _ d u hu A _ hA B hB hsm τ hτ z
  classical
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  haveI : Algebra.IsSeparable F K := inferInstance

  haveI : IsNoetherianRing A := by
    subst hA; exact isNoetherianRing_of_ringEquiv _ hu.aevalEquiv.toRingEquiv
  haveI : UniqueFactorizationMonoid A := by
    subst hA; exact hu.aevalEquiv.toMulEquiv.uniqueFactorizationMonoid inferInstance
  haveI : IsIntegrallyClosed A := inferInstance
  have hgen : IntermediateField.adjoin k (Set.range u) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨a, s, -, rfl⟩ := IsFractionRing.div_surjective (A := A) x
    have hle : ∀ t : A, (t : F) ∈ IntermediateField.adjoin k (Set.range u) := by
      intro t
      have ht : (t : F) ∈ Algebra.adjoin k (Set.range u) := hA ▸ t.2
      exact IntermediateField.algebra_adjoin_le_adjoin k _ ht
    exact div_mem (hle a) (hle s)
  have hrank : Module.finrank K Ω[K⁄k] = d := by
    obtain ⟨b, -⟩ := exists_basis_D k F K d u hu hgen
    simpa using Module.finrank_eq_card_basis b

  let C := integralClosure A K
  haveI : IsFractionRing C K := integralClosure.isFractionRing_of_finite_extension F K
  haveI : IsIntegrallyClosed C := integralClosure.isIntegrallyClosedOfFiniteExtension F
  haveI : IsNoetherianRing C := IsIntegralClosure.isNoetherianRing A F K C
  have hmem : ∀ x : K, x ∈ B ↔ x ∈ C := by subst hB; exact fun x => Iff.rfl
  let e : C ≃+* B :=
    { toFun := fun x => ⟨x.1, (hmem _).2 x.2⟩
      invFun := fun x => ⟨x.1, (hmem _).1 x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  haveI : IsNoetherianRing B := isNoetherianRing_of_ringEquiv C e
  haveI : IsFractionRing B K := by subst hB; exact inferInstanceAs (IsFractionRing C K)
  haveI : IsIntegrallyClosed B := by subst hB; exact inferInstanceAs (IsIntegrallyClosed C)
  haveI : Algebra.Smooth k B := hsm
  haveI : FaithfulSMul A C := by
    refine (faithfulSMul_iff_algebraMap_injective A C).mpr fun a a' h => ?_
    have h' : algebraMap F K (a : F) = algebraMap F K (a' : F) := congrArg (fun x : C => (x : K)) h
    exact Subtype.val_injective ((algebraMap F K).injective h')
  haveI : Algebra.HasGoingDown A C := inferInstance

  have hunder : ∀ Q : Ideal B, Q.IsPrime → Q.height = 1 →
      ∃ p : Ideal A, p.IsPrime ∧ p.height = 1 ∧
        ∀ a : A, ∀ b : B, (b : K) = algebraMap F K a → (b ∈ Q ↔ a ∈ p) := by
    intro Q hQ hQ1
    set Q' : Ideal C := Q.comap (e : C →+* B)
    haveI : Q'.IsPrime := Ideal.comap_isPrime _ Q
    have hQ'1 : Q'.height = 1 := (RingEquiv.height_comap e Q).trans hQ1
    have hne : Q'.comap (algebraMap A C) ≠ ⊥ := by
      have hQ'0 : Q' ≠ ⊥ := by
        rintro h
        rw [h, Ideal.height_bot] at hQ'1
        exact zero_ne_one hQ'1
      obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hQ'0
      exact Ideal.comap_ne_bot_of_integral_mem hx0 hx (integralClosure.isIntegral x)
    refine ⟨Q'.comap (algebraMap A C), Ideal.comap_isPrime _ _, height_under_eq_one Q' hQ'1 hne, ?_⟩
    intro a b hab
    have : b = e (algebraMap A C a) := by
      apply Subtype.ext
      rw [hab]
      rfl
    rw [this]
    rfl
  constructor
  · intro hz
    let J : Ideal B :=
      { carrier := {c | ∃ y ∈ omB k K B d, τ y = (c : K) * z}
        add_mem' := by
          rintro c₁ c₂ ⟨y₁, hy₁, h₁⟩ ⟨y₂, hy₂, h₂⟩
          exact ⟨y₁ + y₂, add_mem hy₁ hy₂, by rw [map_add, h₁, h₂]; push_cast; ring⟩
        zero_mem' := ⟨0, zero_mem _, by simp⟩
        smul_mem' := by
          rintro c c' ⟨y, hy, h⟩
          refine ⟨(c : K) • y, ((GlobalTheory.T.kahlerFormsOverSubalgebra_closure_properties k K B d d).2.1 y hy).2.2.2 _ c.2, ?_⟩
          rw [map_smul, h, smul_eq_mul, smul_eq_mul]
          push_cast
          ring }
    suffices h1J : (1 : B) ∈ J by
      obtain ⟨y, hy, h⟩ := h1J
      exact ⟨y, hy, by simpa using h⟩
    by_contra hJ
    obtain ⟨P, hPmax, hJP⟩ := Ideal.exists_le_maximal J (fun h => hJ (h ▸ Submodule.mem_top))
    haveI := hPmax.isPrime
    obtain ⟨f, u', bP, hfP, hb, hc⟩ := GlobalTheory.T.exists_local_kaehlerD_basis_smooth_subalgebra k K B d hrank P
    obtain ⟨hg0, hloc⟩ := local_frame k K B d τ _ hτ f u' bP hb hc
    set g := τ (ExteriorAlgebra.ιMulti K d (fun j => D k K (u' j : K))) with hg
    obtain ⟨c, hcw⟩ := GlobalTheory.T.mem_of_forall_heightOne_localization_integrallyClosed B K ((f : K) ^ d * z / g) (by
      intro Q hQ hQ1
      obtain ⟨p, hp, hp1, hover⟩ := hunder Q hQ hQ1
      have hcod := (GlobalTheory.T.mem_traceDual_localization_iff_forall_regularForm_alt k F K d u hu A hA B hB hsm τ hτ p hp hp1 z).1 (fun b =>
        ⟨1, ⟨_, hz b⟩, (Ideal.ne_top_iff_one p).1 hp.ne_top, by simp⟩)
      obtain ⟨r, hr, y, hy, hyz⟩ := hcod Q hQ hover
      obtain ⟨c, hc'⟩ := hloc y hy
      refine ⟨r, c, hr, ?_⟩
      change (r : K) * ((f : K) ^ d * z / g) = c
      rw [mul_div_assoc', mul_left_comm, ← hyz, hc', mul_div_assoc]
      field_simp)
    have hfd : f ^ d ∈ J := by
      refine ⟨(c : K) • ExteriorAlgebra.ιMulti K d (fun j => D k K (u' j : K)),
        Submodule.subset_span ⟨c, c.2, _, fun j => (u' j).2, rfl⟩, ?_⟩
      rw [map_smul, smul_eq_mul, ← hg]
      have hcw' : (f : K) ^ d * z / g = c := hcw
      rw [← hcw']
      push_cast
      field_simp
    exact hfP (hPmax.isPrime.mem_of_pow_mem d (hJP hfd))
  · rintro ⟨y, hy, rfl⟩ b
    obtain ⟨c, hc⟩ := GlobalTheory.T.mem_of_forall_heightOne_localization_integrallyClosed A F (Algebra.trace F K (τ y * b)) (by
      intro p hp hp1
      exact (GlobalTheory.T.mem_traceDual_localization_iff_forall_regularForm_alt k F K d u hu A hA B hB hsm τ hτ p hp hp1 (τ y)).2
        (fun Q hQ _ => ⟨1, (Ideal.ne_top_iff_one Q).1 hQ.ne_top, y, hy, by simp⟩) b)
    rw [hc]
    exact c.2
end GlobalTheory.ComplementaryForms
