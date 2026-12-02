-- Prove2me | solution 1 for SymCircMM.proposition_3_4_index_bound
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T01:25:10.973551+00:00
-- url     : https://prove2.me/submissions/2edc71bd-37af-4f1f-9f4c-e2b6db2a4392

import Mathlib
import Definitions.hex_af.hex_d8.Def_SymCircMM_indRep
import Theorems.hex_22.hex_7a.Thm_SymCircMM_theorem_3_3_frobenius_reciprocity

section
set_option autoImplicit false

namespace SymCircMM.Dev.P34

open Set in
theorem exists_indep {R P : Type} [Ring R] [AddCommGroup P] [Module R P]
    [IsSemisimpleModule R P] {n : ℕ} (M : Fin n → Type) [∀ s, AddCommGroup (M s)]
    [∀ s, Module R (M s)] [∀ s, IsSimpleModule R (M s)]
    (hne : ∀ s t, s ≠ t → IsEmpty (M s ≃ₗ[R] M t))
    (f : ∀ s, P →ₗ[R] M s) (hf : ∀ s, Function.Surjective (f s)) :
    ∃ m : Fin n → Submodule R P, (∀ s, Nonempty (m s ≃ₗ[R] M s)) ∧ iSupIndep m := by
  have hC : ∀ s, ∃ C : Submodule R P, IsCompl (LinearMap.ker (f s)) C :=
    fun s => ComplementedLattice.exists_isCompl _
  choose C hC using hC
  have e : ∀ s, C s ≃ₗ[R] M s := fun s =>
    (Submodule.quotientEquivOfIsCompl _ _ (hC s)).symm.trans
      (LinearMap.quotKerEquivOfSurjective _ (hf s))
  have hs : ∀ s, IsSimpleModule R (C s) := fun s => IsSimpleModule.congr (e s)
  refine ⟨C, fun s => ⟨e s⟩, ?_⟩
  let c : Fin n → Submodule R P := fun s => isotypicComponent R P (C s)
  have hcm : ∀ s, c s ∈ isotypicComponents R P := fun s => ⟨C s, hs s, rfl⟩
  have hinj : Function.Injective c := by
    intro s t hst
    by_contra hne'
    have hle : C t ≤ c s := by
      rw [hst]; exact Submodule.le_isotypicComponent _
    have := hs s
    have := hs t
    obtain ⟨e'⟩ := isIsotypicOfType_submodule_iff.mp
      (IsIsotypicOfType.isotypicComponent R P (C s)) (C t) hle
    exact (hne t s (Ne.symm hne')).false ((e t).symm.trans (e'.trans (e s)))
  have hind : iSupIndep c := by
    have h1 := (sSupIndep_iff _).1 (sSupIndep_isotypicComponents R P)
    have h2 := h1.comp (f := fun s => (⟨c s, hcm s⟩ : isotypicComponents R P))
      (fun a b h => hinj (congrArg Subtype.val h))
    exact h2
  exact hind.mono (fun s => Submodule.le_isotypicComponent _)


open scoped MonoidAlgebra in
theorem equiv_of_asModule {G F V W : Type} [Group G] [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] (ρ : Representation F G V) (σ : Representation F G W)
    (e : ρ.asModule ≃ₗ[F[G]] σ.asModule) : Nonempty (ρ.Equiv σ) := by
  let e' : V ≃ₗ[F] W :=
    ρ.asModuleEquiv.symm.trans ((e.restrictScalars F).trans σ.asModuleEquiv)
  refine ⟨Representation.Equiv.mk e' ?_⟩
  intro g
  ext v
  have h1 := ρ.asModuleEquiv_symm_map_rho g v
  have h2 := σ.asModuleEquiv_map_smul (MonoidAlgebra.of F G g) (e (ρ.asModuleEquiv.symm v))
  simp only [e', LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
    LinearEquiv.restrictScalars_apply, h1, map_smul]
  rw [h2]
  simp


open scoped Classical in
noncomputable def mkT {G : Type} [Group G] (H : Subgroup G) : SymCircMM.LeftTransversal H where
  t q := if q = (QuotientGroup.mk 1 : G ⧸ H) then 1 else q.out
  mk_t q := by
    by_cases h : q = (QuotientGroup.mk 1 : G ⧸ H)
    · simp [h]
    · simp [h]
  t_one := by simp

end SymCircMM.Dev.P34

namespace SymCircMM

open Representation MonoidAlgebra in
theorem chk_proposition_3_4_index_bound {G : Type} [Group G] [Finite G] (H : Subgroup G)
    {F : Type} [Field F] (hG : (Nat.card G : F) ≠ 0) {m : ℕ} (V : Fin m → Type)
    [∀ s, AddCommGroup (V s)] [∀ s, Module F (V s)] [∀ s, FiniteDimensional F (V s)]
    (ρ : ∀ s, Representation F G (V s)) (hirr : ∀ s, (ρ s).IsIrreducible)
    (hineq : ∀ s t, s ≠ t → IsEmpty ((ρ s).Equiv (ρ t)))
    (hfix : ∀ s, ∃ u : V s, u ≠ 0 ∧ ∀ h ∈ H, ρ s h u = u) :
    ∑ s, Module.finrank F (V s) ≤ H.index := by
  classical
  haveI : Fintype G := Fintype.ofFinite G
  haveI : NeZero (Nat.card G : F) := ⟨hG⟩
  haveI : H.FiniteIndex := inferInstance
  let T := Dev.P34.mkT H
  let ρW : Representation F H F := Representation.trivial F H F
  let I := indRep H T ρW
  haveI : ∀ s, IsIrreducible (ρ s) := hirr
  have key : ∀ s, ∃ Φ : IntertwiningMap I (ρ s), Φ ≠ 0 := by
    intro s
    obtain ⟨e, -, -⟩ := theorem_3_3_frobenius_reciprocity H T ρW (ρ s)
    obtain ⟨u, hu0, hu⟩ := hfix s
    let ψ : IntertwiningMap ρW ((ρ s).comp H.subtype) :=
      ⟨LinearMap.toSpanSingleton F (V s) u, by
        intro h
        ext c
        simp [ρW, hu h h.2]⟩
    have hψ : ψ ≠ 0 := by
      intro h
      have := congrArg (fun f : IntertwiningMap ρW ((ρ s).comp H.subtype) => f (1 : F)) h
      simp [ψ] at this
      exact hu0 this
    refine ⟨e.symm ψ, fun h => hψ ?_⟩
    simpa using congrArg e h
  choose Φ hΦ using key
  have hsurj : ∀ s, Function.Surjective (Φ s) := fun s =>
    (IsIrreducible.surjective_or_eq_zero (ρ := ρ s) (Φ s)).resolve_right (hΦ s)
  have hsimple : ∀ s, IsSimpleModule F[G] (ρ s).asModule := fun s =>
    (irreducible_iff_isSimpleModule_asModule (ρ s)).1 (hirr s)
  have hne : ∀ s t, s ≠ t → IsEmpty ((ρ s).asModule ≃ₗ[F[G]] (ρ t).asModule) :=
    fun s t hst => ⟨fun e => (hineq s t hst).false (Dev.P34.equiv_of_asModule _ _ e).some⟩
  obtain ⟨mm, hm, hind⟩ := Dev.P34.exists_indep (R := F[G]) (P := I.asModule)
    (fun s => (ρ s).asModule) hne
    (fun s => IntertwiningMap.equivLinearMapAsModule I (ρ s) (Φ s)) hsurj
  let eP : I.asModule ≃ₗ[F] (G ⧸ H → F) := I.asModuleEquiv
  haveI : Module.Finite F I.asModule := Module.Finite.equiv eP.symm
  haveI : ∀ s, Module.Finite F (mm s) := fun s =>
    Module.Finite.of_injective ((mm s).subtype.restrictScalars F) (mm s).injective_subtype
  have hfin : ∀ s, Module.finrank F (mm s) = Module.finrank F (V s) := fun s =>
    (((hm s).some.restrictScalars F).trans (ρ s).asModuleEquiv).finrank_eq
  have hinj : Function.Injective ((DirectSum.coeLinearMap mm).restrictScalars F) :=
    hind.dfinsupp_lsum_injective
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_directSum] at hle
  have hcard : Module.finrank F I.asModule = H.index := by
    rw [eP.finrank_eq, Module.finrank_fintype_fun_eq_card, Subgroup.index, Nat.card_eq_fintype_card]
  rw [← hcard]
  simpa [hfin] using hle

end SymCircMM
end

theorem solution : type_of% @SymCircMM.chk_proposition_3_4_index_bound := @SymCircMM.chk_proposition_3_4_index_bound
