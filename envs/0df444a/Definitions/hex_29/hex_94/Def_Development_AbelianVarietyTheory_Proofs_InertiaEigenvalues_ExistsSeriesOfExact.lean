-- Prove2me | Definitions.hex_29.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSeriesOfExact
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSeriesOfExact
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T12:47:33.16518+00:00
-- url     : https://prove2.me/theorems/29947a85-831c-5917-8e3f-4866fea6f73e
-- title:
--   Exists Series Of Exact
-- statement:
--   Definitions and structural lemmas for Exists Series Of Exact, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsSeriesOfExact.lean

import Mathlib
import Definitions.hex_98.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MkMemAdmissibleAtIffCocycle
import Theorems.hex_13.hex_03.Thm_GlobalTheory_AdmLoc_Admissible_of_equiv
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.AdmLoc
section Ss
variable {R : Type} [Ring R]
variable {M M' A A' C C' : Type} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
  [AddCommGroup A] [Module R A] [AddCommGroup A'] [Module R A']
  [AddCommGroup C] [Module R C] [AddCommGroup C'] [Module R C']
theorem subquot_map {f : A →ₗ[R] M} (hf : Function.Injective f) (X Y : Submodule R A) {X' Y' : Submodule R M}
    (hX : X' = X.map f) (hY : Y' = Y.map f) :
    Nonempty ((↥Y ⧸ X.comap Y.subtype) ≃ₗ[R] (↥Y' ⧸ X'.comap Y'.subtype)) := by
  subst hX hY
  refine ⟨Submodule.Quotient.equiv _ _ (Submodule.equivMapOfInjective f hf Y) ?_⟩
  ext ⟨y, hy⟩
  constructor
  · rintro ⟨x, hx, hxy⟩
    exact ⟨x, hx, congrArg Subtype.val hxy⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨x', hx', hxx⟩ := hy
    obtain rfl : x' = x := hf hxx
    exact ⟨⟨x', hx'⟩, hx, rfl⟩
theorem subquot_comap {g : M →ₗ[R] C} (hg : Function.Surjective g) (X Y : Submodule R C) {X' Y' : Submodule R M}
    (hX : X' = X.comap g) (hY : Y' = Y.comap g) :
    Nonempty ((↥Y ⧸ X.comap Y.subtype) ≃ₗ[R] (↥Y' ⧸ X'.comap Y'.subtype)) := by
  subst hX hY
  let p : ↥(Y.comap g) →ₗ[R] ↥Y := g.restrict (fun _ h => h)
  let q : ↥(Y.comap g) →ₗ[R] (↥Y ⧸ X.comap Y.subtype) := (Submodule.mkQ _).comp p
  have hp : Function.Surjective p := by
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := hg y
    exact ⟨⟨x, hy⟩, rfl⟩
  have hq : Function.Surjective q := (Submodule.mkQ_surjective _).comp hp
  have hk : (X.comap g).comap (Y.comap g).subtype = LinearMap.ker q := by
    ext x
    exact (Submodule.Quotient.mk_eq_zero (X.comap Y.subtype) (x := p x)).symm
  exact ⟨((Submodule.quotEquivOfEq _ _ hk).trans (q.quotKerEquivOfSurjective hq)).symm⟩
theorem exists_series_of_exact {f : A →ₗ[R] M} {g : M →ₗ[R] C} (hf : Function.Injective f)
    (hg : Function.Surjective g) (H : Function.Exact f g)
    (t : CompositionSeries (Submodule R A)) (ht₁ : t.head = ⊥) (ht₂ : t.last = ⊤)
    (s : CompositionSeries (Submodule R C)) (hs₁ : s.head = ⊥) (hs₂ : s.last = ⊤) :
    ∃ r : CompositionSeries (Submodule R M), r.head = ⊥ ∧ r.last = ⊤ ∧
      ∃ e : Fin t.length ⊕ Fin s.length ≃ Fin r.length,
        (∀ i, Nonempty (factor t i ≃ₗ[R] factor r (e (Sum.inl i)))) ∧
        ∀ j, Nonempty (factor s j ≃ₗ[R] factor r (e (Sum.inr j))) := by
  let s' : CompositionSeries (Submodule R M) :=
    { length := s.length
      toFun := fun i => (s i).comap g
      step := fun i => Submodule.comap_covBy_of_surjective hg (s.step i) }
  let t' : CompositionSeries (Submodule R M) :=
    { length := t.length
      toFun := fun i => (t i).map f
      step := fun i => Submodule.map_covBy_of_injective hf (t.step i) }
  have hc : t'.last = s'.head := by
    change t.last.map f = s.head.comap g
    rw [ht₂, hs₁, Submodule.map_top, Submodule.comap_bot, LinearMap.exact_iff.mp H]
  refine ⟨t'.smash s' hc, ?_, ?_, finSumFinEquiv, fun i => ?_, fun j => ?_⟩
  · rw [RelSeries.head_smash]
    change t.head.map f = ⊥
    rw [ht₁, Submodule.map_bot]
  · rw [RelSeries.last_smash]
    change s.last.comap g = ⊤
    rw [hs₂, Submodule.comap_top]
  · exact subquot_map hf _ _ (RelSeries.smash_castAdd hc i) (RelSeries.smash_succ_castAdd hc i)
  · exact subquot_comap hg _ _ (RelSeries.smash_natAdd hc j) (RelSeries.smash_succ_natAdd hc j)
theorem SameFactors.finiteLength_left (h : SameFactors R M M') : IsFiniteLength R M := by
  obtain ⟨s, -, h1, h2, -⟩ := h
  exact isFiniteLength_of_exists_compositionSeries ⟨s, h1, h2⟩
theorem SameFactors.finiteLength_right (h : SameFactors R M M') : IsFiniteLength R M' :=
  h.symm.finiteLength_left
theorem SameFactors.of_exact_of_exact {f : A →ₗ[R] M} {g : M →ₗ[R] C} (hf : Function.Injective f)
    (hg : Function.Surjective g) (H : Function.Exact f g)
    {f' : A' →ₗ[R] M'} {g' : M' →ₗ[R] C'} (hf' : Function.Injective f')
    (hg' : Function.Surjective g') (H' : Function.Exact f' g')
    (hA : SameFactors R A A') (hC : SameFactors R C C') : SameFactors R M M' := by
  obtain ⟨t, t', ht1, ht2, ht3, ht4, a, ha⟩ := hA
  obtain ⟨s, s', hs1, hs2, hs3, hs4, c, hc⟩ := hC
  obtain ⟨r, hr1, hr2, e, he1, he2⟩ := exists_series_of_exact hf hg H t ht1 ht2 s hs1 hs2
  obtain ⟨r', hr3, hr4, e', he3, he4⟩ := exists_series_of_exact hf' hg' H' t' ht3 ht4 s' hs3 hs4
  refine ⟨r, r', hr1, hr2, hr3, hr4, e.symm.trans ((a.sumCongr c).trans e'), fun k => ?_⟩
  obtain ⟨k, rfl⟩ := e.surjective k
  rw [Equiv.trans_apply, Equiv.symm_apply_apply]
  rcases k with i | j
  · obtain ⟨u⟩ := he1 i
    obtain ⟨v⟩ := ha i
    obtain ⟨w⟩ := he3 (a i)
    exact ⟨(u.symm.trans v).trans w⟩
  · obtain ⟨u⟩ := he2 j
    obtain ⟨v⟩ := hc j
    obtain ⟨w⟩ := he4 (c j)
    exact ⟨(u.symm.trans v).trans w⟩
theorem SameFactors.prod (hA : SameFactors R A A') (hC : SameFactors R C C') :
    SameFactors R (A × C) (A' × C') :=
  SameFactors.of_exact_of_exact LinearMap.inl_injective LinearMap.snd_surjective .inl_snd
    LinearMap.inl_injective LinearMap.snd_surjective .inl_snd hA hC
theorem SameFactors.congr (h : SameFactors R A A') (e : A ≃ₗ[R] C) (e' : A' ≃ₗ[R] C') : SameFactors R C C' :=
  ((SameFactors.of_equiv h.finiteLength_left e).symm.trans h).trans (SameFactors.of_equiv h.finiteLength_right e')
theorem SameFactors.of_subsingleton [Subsingleton A] [Subsingleton A'] : SameFactors R A A' :=
  SameFactors.of_equiv IsFiniteLength.of_subsingleton (LinearEquiv.ofSubsingleton _ _)
theorem SameFactors.pi_fin : ∀ {m : ℕ} {N N' : Fin m → Type} [∀ j, AddCommGroup (N j)] [∀ j, Module R (N j)]
    [∀ j, AddCommGroup (N' j)] [∀ j, Module R (N' j)], (∀ j, SameFactors R (N j) (N' j)) →
    SameFactors R (∀ j, N j) (∀ j, N' j)
  | 0, _, _, _, _, _, _, _ => SameFactors.of_subsingleton
  | _ + 1, N, N', _, _, _, _, h =>
    ((h 0).prod (SameFactors.pi_fin fun j => h (Fin.succ j))).congr
      (Fin.consLinearEquiv R N) (Fin.consLinearEquiv R N')
theorem SameFactors.pi {ι : Type} [Finite ι] {N N' : ι → Type} [∀ j, AddCommGroup (N j)] [∀ j, Module R (N j)]
    [∀ j, AddCommGroup (N' j)] [∀ j, Module R (N' j)] (h : ∀ j, SameFactors R (N j) (N' j)) :
    SameFactors R (∀ j, N j) (∀ j, N' j) := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  exact (SameFactors.pi_fin (N := fun j => N (e.symm j)) (N' := fun j => N' (e.symm j))
    fun j => h (e.symm j)).congr (LinearEquiv.piCongrLeft R N e.symm) (LinearEquiv.piCongrLeft R N' e.symm)
end Ss
section Rep
variable {O G : Type} [CommRing O] [Group G]
variable {M M' A A' C C' : Type} [AddCommGroup M] [Module O M] [AddCommGroup M'] [Module O M']
  [AddCommGroup A] [Module O A] [AddCommGroup A'] [Module O A']
  [AddCommGroup C] [Module O C] [AddCommGroup C'] [Module O C']
def asModuleMap {π : Representation O G M} {π' : Representation O G M'} (f : M →ₗ[O] M')
    (hf : ∀ g x, f (π g x) = π' g (f x)) : π.asModule →ₗ[MonoidAlgebra O G] π'.asModule :=
  Representation.IntertwiningMap.equivLinearMapAsModule π π'
    { toLinearMap := f, isIntertwining' := fun g => LinearMap.ext (hf g) }
def equivAsModule {π : Representation O G M} {π' : Representation O G M'} (e : M ≃ₗ[O] M')
    (he : ∀ g x, e (π g x) = π' g (e x)) : π.asModule ≃ₗ[MonoidAlgebra O G] π'.asModule :=
  LinearEquiv.ofBijective (asModuleMap e.toLinearMap he) e.bijective
def piAsModule {ι : Type} {N : ι → Type} [∀ j, AddCommGroup (N j)] [∀ j, Module O (N j)]
    (π : ∀ j, Representation O G (N j)) :
    (piRep π).asModule ≃ₗ[MonoidAlgebra O G] ∀ j, (π j).asModule :=
  LinearEquiv.ofBijective
    (LinearMap.pi fun j => asModuleMap (π := piRep π) (π' := π j) (LinearMap.proj j) fun _ _ => rfl)
    (Function.bijective_id (α := ∀ j, N j))
variable {π : Representation O G M} {π' : Representation O G M'} {α : Representation O G A}
  {α' : Representation O G A'} {γ : Representation O G C} {γ' : Representation O G C'}
end Rep
end GlobalTheory.AdmLoc


