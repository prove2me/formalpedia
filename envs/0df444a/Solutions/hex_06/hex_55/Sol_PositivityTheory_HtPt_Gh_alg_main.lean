-- Prove2me | solution 1 for PositivityTheory.HtPt.Gh.alg_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:24:09.895622+00:00
-- url     : https://prove2.me/submissions/01a11596-9244-4c3e-9999-98ee2bcdb3a1

import Mathlib
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_1e.hex_d0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LieModel
import Definitions.hex_cb.hex_ef.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GhModelAlg
import Theorems.hex_55.hex_3c.Thm_PositivityTheory_HtPt_Gh_mem_eig
import Theorems.hex_e7.hex_86.Thm_PositivityTheory_HtPt_Gh_exists_int_proj
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Gh
open Module NumberField GlobalTheory.CompanionTheory.Ar
namespace PositivityTheory.HtPt.Gh
theorem _root_.solution {E : Type} [Field E] [NumberField E] {Ω C R A A' : Type} [Field Ω] [Field C] [CharZero C]
    [CommRing R] [Algebra R C] [CommRing A] [CommRing A'] {Li EC : Type} [AddCommGroup Li] [Module Ω Li]
    [AddCommGroup EC] [Module C EC] [Module R EC] [IsScalarTower R C EC]
    (k : A →+* A') (g : A' →+* Ω) (hg : Function.Injective g) (ψ : A' →+* C) (φ : A →+* R)
    (hψ : ∀ a, ψ (k a) = algebraMap R C (φ a)) {n : ℕ} (β : Basis (Fin n) Ω Li) (γ : Basis (Fin n) C EC)
    (Val : Li → EC → Prop)
    (hVal : ∀ e x, Val e x ↔ ∃ c : Fin n → A', e = ∑ i, g (c i) • β i ∧ x = ∑ i, ψ (c i) • γ i)
    (ρ : 𝓞 E →+* Module.End Ω Li) (ρC : 𝓞 E →+* Module.End C EC) (χ : 𝓞 E →+* Ω) (σ : 𝓞 E →+* R)
    (hχ : ∀ a, ∃ s, g (k s) = χ a ∧ φ s = σ a) (hact : ∀ a e x, Val e x → Val (ρ a e) (ρC a x))
    (L W : Set Li) {r : ℕ} (w : Fin r → Module.Dual Ω Li) (f : Fin r → Li) (hβ : ∀ i, β i ∈ L)
    (hwL : ∀ j, ∀ e ∈ L, ∃ a, g (k a) = w j e) (hf : ∀ j, f j ∈ W)
    (hW : ∀ e ∈ W, e ∈ GlobalTheory.CompanionTheory.Ar.eigSp ρ χ ∧ ∀ j, ∃ a, g (k a) = w j e)
    (hexp : ∀ e ∈ GlobalTheory.CompanionTheory.Ar.eigSp ρ χ, e = ∑ j, w j e • f j) (hfv : ∀ j, ∃ x, Val (f j) x)
    (κ : Ω) (κz : R) (hκ : ∃ s, g (k s) = κ ∧ φ s = κz) (hκW : ∀ e ∈ W, κ • e ∈ L) :
    Submodule.span R {x | ∃ e ∈ L, Val e x} ⊓ (GlobalTheory.CompanionTheory.Ar.eigSp ρC ((algebraMap R C).comp σ)).restrictScalars R ≤
        Submodule.span R {x | ∃ e ∈ W, Val e x} ∧
      (∀ x ∈ Submodule.span R {x | ∃ e ∈ W, Val e x}, κz • x ∈ Submodule.span R {x | ∃ e ∈ L, Val e x} ⊓
        (GlobalTheory.CompanionTheory.Ar.eigSp ρC ((algebraMap R C).comp σ)).restrictScalars R) ∧
      (Submodule.span R {x | ∃ e ∈ W, Val e x}).FG := by
  classical
  haveI : CharZero A' := ψ.charZero
  haveI : CharZero Ω := charZero_of_injective_ringHom hg
  have vuniq : ∀ e x x', Val e x → Val e x' → x = x' := by
    intro e x x' h h'
    obtain ⟨c, h1, rfl⟩ := (hVal _ _).1 h
    obtain ⟨c', h2, rfl⟩ := (hVal _ _).1 h'
    have : c = c' := funext fun i => hg (by
      have := congrArg (fun y => β.repr y i) (h1.symm.trans h2)
      simpa [Finsupp.single_apply] using this)
    rw [this]
  have vzero : Val 0 0 := (hVal _ _).2 ⟨0, by simp, by simp⟩
  have vadd : ∀ e x e' x', Val e x → Val e' x' → Val (e + e') (x + x') := by
    intro e x e' x' h h'
    obtain ⟨c, rfl, rfl⟩ := (hVal _ _).1 h
    obtain ⟨c', rfl, rfl⟩ := (hVal _ _).1 h'
    exact (hVal _ _).2 ⟨c + c', by simp [add_smul, Finset.sum_add_distrib],
      by simp [add_smul, Finset.sum_add_distrib]⟩
  have vsmul : ∀ (a : A') e x, Val e x → Val (g a • e) (ψ a • x) := by
    intro a e x h
    obtain ⟨c, rfl, rfl⟩ := (hVal _ _).1 h
    exact (hVal _ _).2 ⟨fun i => a * c i, by simp [mul_smul, Finset.smul_sum], by simp [mul_smul, Finset.smul_sum]⟩
  have vsum : ∀ {I : Type} (s : Finset I) (e : I → Li) (x : I → EC), (∀ i, Val (e i) (x i)) →
      Val (∑ i ∈ s, e i) (∑ i ∈ s, x i) := by
    intro I s e x h
    induction s using Finset.induction_on with
    | empty => simpa using vzero
    | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi]; exact vadd _ _ _ _ (h i) ih
  have vbas : ∀ i, Val (β i) (γ i) := fun i => (hVal _ _).2 ⟨Pi.single i 1, by
    rw [Finset.sum_eq_single i] <;> simp +contextual, by rw [Finset.sum_eq_single i] <;> simp +contextual⟩
  have vchi : ∀ a e x, Val e x → Val (χ a • e) (((algebraMap R C).comp σ) a • x) := by
    intro a e x h
    obtain ⟨s, h1, h2⟩ := hχ a
    have := vsmul (k s) e x h
    rwa [h1, hψ, h2] at this
  have veig : ∀ e x, Val e x → e ∈ GlobalTheory.CompanionTheory.Ar.eigSp ρ χ →
      x ∈ GlobalTheory.CompanionTheory.Ar.eigSp ρC ((algebraMap R C).comp σ) := by
    intro e x h he
    refine mem_eig.2 fun a => vuniq _ _ _ (hact a e x h) ?_
    rw [mem_eig.1 he]
    exact vchi a e x h
  choose t ht using fun j i => hwL j (β i) (hβ i)
  choose xf hxf using hfv
  let wC : Fin r → Module.Dual C EC := fun j => γ.constr C fun i => ψ (k (t j i))
  have hwC : ∀ j e x, Val e x → ∃ c, g c = w j e ∧ ψ c = wC j x := by
    intro j e x h
    obtain ⟨c, rfl, rfl⟩ := (hVal _ _).1 h
    exact ⟨∑ i, c i * k (t j i), by simp [ht], by simp [wC]⟩
  have hwR : ∀ j e x, Val e x → (∃ a, g (k a) = w j e) → ∃ o, algebraMap R C o = wC j x := by
    rintro j e x h ⟨a, ha⟩
    obtain ⟨c, h1, h2⟩ := hwC j e x h
    exact ⟨φ a, by rw [← hψ, hg (ha.trans h1.symm), h2]⟩
  have hP : ∀ e x, Val e x → e ∈ GlobalTheory.CompanionTheory.Ar.eigSp ρ χ → x = ∑ j, wC j x • xf j := by
    intro e x h he
    choose c h1 h2 using fun j => hwC j e x h
    refine vuniq _ _ _ h ?_
    have := vsum Finset.univ _ _ fun j => vsmul (c j) _ _ (hxf j)
    simp only [h1, h2] at this
    rwa [← hexp e he] at this
  have hPC : ∀ x ∈ GlobalTheory.CompanionTheory.Ar.eigSp ρC ((algebraMap R C).comp σ), x = ∑ j, wC j x • xf j := by
    obtain ⟨m, a, hm, hT⟩ := exists_int_proj E
    let T : EC →ₗ[C] EC := ∑ q, ((algebraMap R C).comp σ) (a q) • ρC (RingOfIntegers.basis E q)
    have hTa : ∀ x, T x = ∑ q, ((algebraMap R C).comp σ) (a q) • ρC (RingOfIntegers.basis E q) x := fun x => by
      simp only [T, LinearMap.sum_apply, LinearMap.smul_apply]
    let P : EC →ₗ[C] EC := ∑ j, (wC j).smulRight (xf j)
    have hPa : ∀ x, P x = ∑ j, wC j x • xf j := fun x => by
      simp only [P, LinearMap.sum_apply, LinearMap.smulRight_apply]
    have hPT : P ∘ₗ T = T := γ.ext fun i => by
      rw [LinearMap.comp_apply, hPa]
      refine (hP _ _ ?_ ((hT Ω Li ρ χ).1 (β i))).symm
      rw [hTa]
      exact vsum _ _ _ fun q => vchi _ _ _ (hact _ _ _ (vbas i))
    intro x hx
    have h1 := LinearMap.congr_fun hPT x
    rw [LinearMap.comp_apply, hTa, (hT C EC ρC _).2 x hx, map_smul] at h1
    rw [← hPa]
    exact (smul_right_injective EC (Int.cast_ne_zero.2 hm) h1).symm
  have hcomb : ∀ x, x = ∑ j, wC j x • xf j → (∀ j, ∃ o, algebraMap R C o = wC j x) →
      x ∈ Submodule.span R (Set.range xf) := by
    intro x h1 h2
    choose o ho using h2
    rw [h1]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [← ho, algebraMap_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hWz : Submodule.span R {x | ∃ e ∈ W, Val e x} = Submodule.span R (Set.range xf) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
    · rintro x ⟨e, he, h⟩
      exact hcomb x (hP e x h (hW e he).1) fun j => hwR j e x h ((hW e he).2 j)
    · rintro _ ⟨j, rfl⟩
      exact ⟨f j, hf j, hxf j⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro x ⟨hx1, hx2⟩
    rw [hWz]
    refine hcomb x (hPC x hx2) fun j => ?_
    clear hx2
    induction hx1 using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨e, he, h⟩ := hx
      exact hwR j e x h (hwL j e he)
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨o, ho⟩ := hx
      obtain ⟨o', ho'⟩ := hy
      exact ⟨o + o', by rw [map_add, map_add, ho, ho']⟩
    | smul c x _ hx =>
      obtain ⟨o, ho⟩ := hx
      exact ⟨c * o, by rw [map_mul, ho, ← algebraMap_smul C c x, map_smul, smul_eq_mul]⟩
  · intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨e, he, h⟩ := hx
      obtain ⟨s, h1, h2⟩ := hκ
      have := vsmul (k s) e x h
      rw [h1, hψ, h2, algebraMap_smul] at this
      exact ⟨Submodule.subset_span ⟨_, hκW e he, this⟩,
        Submodule.smul_mem ((GlobalTheory.CompanionTheory.Ar.eigSp ρC ((algebraMap R C).comp σ)).restrictScalars R) κz
          (veig e x h (hW e he).1)⟩
    | zero => simp
    | add x y _ _ hx hy => rw [smul_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ c hx
  · rw [hWz]
    exact Submodule.fg_span (Set.finite_range _)
end PositivityTheory.HtPt.Gh
