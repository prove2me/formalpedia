-- Prove2me | solution 1 for AlgebraicGeometry.exists_isOpen_forall_fibre_nowhereDense_of_smooth
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:43:52.041344+00:00
-- url     : https://prove2.me/submissions/e87845a9-146d-4f08-8e7a-4e2f6dd01833

import Mathlib
import Theorems.hex_a2.hex_2d.Thm_AlgebraicGeometry_Smooth_exists_etale_coordinates
import Theorems.hex_97.hex_14.Thm_TopologicalSpace_NoetherianSpace_mem_nhds_of_isConstructible_of_forall_isIrreducible

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `AlgebraicGeometry.exists_isOpen_forall_fibre_nowhereDense_of_smooth`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry

private noncomputable def q16oid_gen {A : Type} [CommRing A] (d : ℕ) (p : PrimeSpectrum A) :
    PrimeSpectrum (MvPolynomial (Fin d) A) :=
  ⟨RingHom.ker (MvPolynomial.map (Ideal.Quotient.mk p.asIdeal)), RingHom.ker_isPrime _⟩

private lemma q16oid_gen_asIdeal {A : Type} [CommRing A] (d : ℕ) (p : PrimeSpectrum A) :
    (q16oid_gen d p).asIdeal = Ideal.map MvPolynomial.C p.asIdeal := by
  show RingHom.ker _ = _
  rw [MvPolynomial.ker_map, Ideal.mk_ker]

private lemma q16oid_mem_gen_iff {A : Type} [CommRing A] (d : ℕ) (p : PrimeSpectrum A)
    (g : MvPolynomial (Fin d) A) :
    g ∈ (q16oid_gen d p).asIdeal ↔ ∀ m, MvPolynomial.coeff m g ∈ p.asIdeal := by
  rw [q16oid_gen_asIdeal, MvPolynomial.mem_map_C_iff]

private lemma q16oid_comap_gen {A : Type} [CommRing A] (d : ℕ) (p : PrimeSpectrum A) :
    PrimeSpectrum.comap (MvPolynomial.C : A →+* MvPolynomial (Fin d) A) (q16oid_gen d p) = p := by
  ext c
  show MvPolynomial.C c ∈ (q16oid_gen d p).asIdeal ↔ c ∈ p.asIdeal
  rw [q16oid_gen_asIdeal, MvPolynomial.mem_map_C_iff]
  constructor
  · intro h
    simpa using h 0
  · intro hc m
    rw [MvPolynomial.coeff_C]
    split_ifs
    · exact hc
    · exact zero_mem _

private lemma q16oid_gen_specializes {A : Type} [CommRing A] (d : ℕ) (p : PrimeSpectrum A)
    (Q : PrimeSpectrum (MvPolynomial (Fin d) A))
    (hQ : PrimeSpectrum.comap (MvPolynomial.C : A →+* MvPolynomial (Fin d) A) Q = p) :
    q16oid_gen d p ⤳ Q := by
  refine (PrimeSpectrum.le_iff_specializes _ _).mp ?_
  show (q16oid_gen d p).asIdeal ≤ Q.asIdeal
  rw [q16oid_gen_asIdeal, Ideal.map_le_iff_le_comap, ← hQ]
  exact le_rfl

private lemma q16oid_gen_specializes' {A : Type} [CommRing A] (d : ℕ) (p : PrimeSpectrum A)
    (Q : PrimeSpectrum (MvPolynomial (Fin d) A))
    (hQ : p.asIdeal ≤ (PrimeSpectrum.comap (MvPolynomial.C : A →+* MvPolynomial (Fin d) A) Q).asIdeal) :
    q16oid_gen d p ⤳ Q := by
  refine (PrimeSpectrum.le_iff_specializes _ _).mp ?_
  show (q16oid_gen d p).asIdeal ≤ Q.asIdeal
  rw [q16oid_gen_asIdeal, Ideal.map_le_iff_le_comap]
  exact hQ

private lemma q16oid_chart {X Y : Scheme.{0}} (f : X ⟶ Y) [IsNoetherian X] [IsNoetherian Y]
    (η : Y) (hη : closure ({η} : Set Y) = Set.univ) (Z : Set X) (hZ : IsClosed Z)
    (hgen : ∀ W : Set X, IsOpen W → (W ∩ f ⁻¹' {η}).Nonempty → ¬ W ∩ f ⁻¹' {η} ⊆ Z)
    (S₀ : Y.Opens) (hS₀ : IsAffineOpen S₀) (W : X.Opens) (hW : IsAffineOpen W) (e : W ≤ f ⁻¹ᵁ S₀)
    (d : ℕ) (t : Fin d → Γ(X, W)) (ht : (MvPolynomial.eval₂Hom (f.appLE S₀ W e).hom t).Etale) :
    ∃ V : Set Y, IsOpen V ∧ η ∈ V ∧ ∀ y ∈ V, ∀ W' : Set X, IsOpen W' →
      (W' ∩ W ∩ f ⁻¹' {y}).Nonempty → ¬ W' ∩ f ⁻¹' {y} ⊆ Z := by
  classical
  by_cases hne : (S₀ : Set Y).Nonempty
  swap
  · refine ⟨Set.univ, isOpen_univ, Set.mem_univ _, ?_⟩
    rintro y - W' - ⟨x, ⟨-, hxW⟩, -⟩
    exact absurd ⟨f x, e hxW⟩ hne
  have : IsNoetherianRing Γ(Y, S₀) := IsLocallyNoetherian.component_noetherian ⟨S₀, hS₀⟩
  have : IsAffine W := hW
  let ψ : MvPolynomial (Fin d) Γ(Y, S₀) →+* Γ(X, W) := MvPolynomial.eval₂Hom (f.appLE S₀ W e).hom t
  let π : W.toScheme ⟶ Spec (CommRingCat.of (MvPolynomial (Fin d) Γ(Y, S₀))) :=
    hW.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom ψ)
  let ρ : Spec (CommRingCat.of (MvPolynomial (Fin d) Γ(Y, S₀))) ⟶ Y :=
    Spec.map (CommRingCat.ofHom MvPolynomial.C) ≫ hS₀.fromSpec
  have hπρ : π ≫ ρ = W.ι ≫ f := by
    have h1 : Spec.map (CommRingCat.ofHom ψ) ≫ Spec.map (CommRingCat.ofHom MvPolynomial.C) =
        Spec.map (f.appLE S₀ W e) := by
      rw [← Spec.map_comp]
      congr 1
      ext1
      exact MvPolynomial.eval₂Hom_comp_C _ _
    have h2 : hW.isoSpec.hom ≫ hW.fromSpec = W.ι := by
      rw [← hW.isoSpec_inv_ι, Iso.hom_inv_id_assoc]
    simp only [π, ρ, Category.assoc]
    rw [reassoc_of% h1, IsAffineOpen.SpecMap_appLE_fromSpec f hS₀ hW e, reassoc_of% h2]
  have hπρx : ∀ z : W.toScheme, ρ (π z) = f z.1 := fun z => by
    rw [← Scheme.Hom.comp_apply, hπρ, Scheme.Hom.comp_apply]
    rfl
  have hρ : ∀ Q, ρ Q = hS₀.fromSpec (PrimeSpectrum.comap MvPolynomial.C Q) := fun Q => rfl
  have : Etale (Spec.map (CommRingCat.ofHom ψ)) := by
    rw [HasRingHomProperty.Spec_iff (P := @Etale)]
    exact ht
  have : Etale π := by
    dsimp only [π]
    infer_instance
  have hfrom := hS₀.fromSpec.isOpenEmbedding

  have hηS₀ : η ∈ (S₀ : Set Y) := by
    obtain ⟨s, hs⟩ := hne
    have hsp : η ⤳ s := specializes_iff_mem_closure.mpr (hη ▸ Set.mem_univ s)
    exact hsp.mem_open S₀.isOpen hs
  obtain ⟨pη, hpη⟩ : η ∈ Set.range hS₀.fromSpec := by rw [hS₀.range_fromSpec]; exact hηS₀
  have hpηle : ∀ q : Spec Γ(Y, S₀), pη ⤳ q := by
    intro q
    rw [← hfrom.toIsInducing.specializes_iff, hpη]
    exact specializes_iff_mem_closure.mpr (hη ▸ Set.mem_univ _)
  let G : Spec Γ(Y, S₀) → Spec (CommRingCat.of (MvPolynomial (Fin d) Γ(Y, S₀))) :=
    fun p => q16oid_gen d p
  let θ := G pη
  have hθgen : ∀ Q, θ ⤳ Q := fun Q =>
    q16oid_gen_specializes' d pη Q ((PrimeSpectrum.le_iff_specializes _ _).mpr (hpηle _))
  have hρθ : ∀ p, ρ (G p) = hS₀.fromSpec p := fun p =>
    congrArg hS₀.fromSpec (q16oid_comap_gen d p)
  have hfib : ∀ p Q, ρ Q = hS₀.fromSpec p → G p ⤳ Q := fun p Q hQ =>
    q16oid_gen_specializes d p Q (hfrom.injective ((hρ Q).symm.trans hQ))

  have hqf : ∀ a b : W.toScheme, a ⤳ b → π a = π b → a = b := by
    intro a b hab heq
    let _ := ψ.toAlgebra
    have : Algebra.Etale (MvPolynomial (Fin d) Γ(Y, S₀)) Γ(X, W) := ht
    have hab'' : hW.isoSpec.hom a ⤳ hW.isoSpec.hom b := hab.map hW.isoSpec.hom.continuous
    have hab' : (hW.isoSpec.hom a : PrimeSpectrum Γ(X, W)).asIdeal ≤
        (hW.isoSpec.hom b : PrimeSpectrum Γ(X, W)).asIdeal :=
      (PrimeSpectrum.le_iff_specializes _ _).mpr hab''
    have := (hW.isoSpec.hom a : PrimeSpectrum Γ(X, W)).isPrime
    have := (hW.isoSpec.hom b : PrimeSpectrum Γ(X, W)).isPrime
    have := Algebra.QuasiFinite.eq_of_le_of_under_eq (R := MvPolynomial (Fin d) Γ(Y, S₀)) _ _ hab'
      (congrArg PrimeSpectrum.asIdeal heq)
    exact hW.isoSpec.hom.isOpenEmbedding.injective (PrimeSpectrum.ext this)

  let Z' : Set W.toScheme := W.ι ⁻¹' Z
  have : IsNoetherian W.toScheme := {}
  have hWn : TopologicalSpace.NoetherianSpace W.toScheme := inferInstance
  have hZ'c : Topology.IsConstructible Z' := by
    have h := (@TopologicalSpace.NoetherianSpace.isCompact _ _ hWn (Z'ᶜ)).isConstructible
      (hZ.preimage W.ι.continuous).isOpen_compl
    simpa using h.compl
  let E : Set (Spec (CommRingCat.of (MvPolynomial (Fin d) Γ(Y, S₀)))) := (π '' Z')ᶜ
  have hEc : Topology.IsConstructible E := (π.isConstructible_image hZ'c).compl
  have hθE : θ ∈ E := by
    rintro ⟨z, hz, hzθ⟩
    have hfz : f z.1 = η := by rw [← hπρx, hzθ, hρθ, hpη]
    have hmax : ∀ x', x' ⤳ z.1 → x' = z.1 := by
      intro x' hx'
      have hx'W : x' ∈ (W : Set X) := hx'.mem_open W.isOpen z.2
      let z' : W.toScheme := ⟨x', hx'W⟩
      have hz'z : z' ⤳ z := by
        rw [← W.ι.isOpenEmbedding.toIsInducing.specializes_iff]
        exact hx'
      have h2 : π z' ⤳ θ := by
        rw [← hzθ]
        exact hz'z.map π.continuous
      have h1 : π z' = θ := (h2.antisymm (hθgen _)).eq
      have := hqf z' z hz'z (h1.trans hzθ.symm)
      exact congrArg Subtype.val this
    obtain ⟨g, hg⟩ := QuasiSober.sober (isIrreducible_irreducibleComponent (x := z.1))
      (isClosed_of_mem_irreducibleComponents _ (irreducibleComponent_mem_irreducibleComponents _))
    have hgz : g = z.1 := hmax g (hg.specializes mem_irreducibleComponent)
    obtain ⟨o, ho, ⟨w, hw⟩, hoC⟩ := TopologicalSpace.NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent
      _ (irreducibleComponent_mem_irreducibleComponents z.1)
    rw [← hg.def, hgz] at hoC
    have hzo : z.1 ∈ o := (specializes_iff_mem_closure.mpr (hoC hw)).mem_open ho hw
    refine hgen o ho ⟨z.1, hzo, hfz⟩ ?_
    rintro x ⟨hxo, -⟩
    exact hZ.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hz) (hoC hxo)
  have hEn : E ∈ nhds θ := by
    refine TopologicalSpace.NoetherianSpace.mem_nhds_of_isConstructible_of_forall_isIrreducible hEc θ ?_
    intro T _ hTc hθT
    have hT : T = Set.univ := Set.eq_univ_of_forall fun Q =>
      (hθgen Q).mem_closed hTc hθT
    subst hT
    rw [Set.inter_univ]
    intro Q _
    exact specializes_iff_mem_closure.mp (hθgen Q) |> closure_mono (Set.singleton_subset_iff.mpr hθE)
  obtain ⟨_, ⟨_, ⟨g, rfl⟩, rfl⟩, hθg, hgE⟩ := PrimeSpectrum.isBasis_basic_opens.mem_nhds_iff.mp hEn
  have hgθ : ¬ ∀ m, MvPolynomial.coeff m g ∈ pη.asIdeal := fun h =>
    hθg ((q16oid_mem_gen_iff d pη g).mpr h)
  obtain ⟨m, hm⟩ := not_forall.mp hgθ
  let D : Set (Spec Γ(Y, S₀)) := {q | MvPolynomial.coeff m g ∉ q.asIdeal}
  have hD : IsOpen D := (PrimeSpectrum.basicOpen (MvPolynomial.coeff m g)).isOpen
  refine ⟨hS₀.fromSpec '' D, hfrom.isOpenMap _ hD, ⟨pη, hm, hpη⟩, ?_⟩
  rintro _ ⟨p, hp, rfl⟩ W' hW' ⟨x₀, ⟨hx₀W', hx₀W⟩, hx₀y⟩ hsub
  have hθp : G p ∈ E := by
    apply hgE
    exact fun h => hp ((q16oid_mem_gen_iff d p g).mp h m)
  let z₀ : W.toScheme := ⟨x₀, hx₀W⟩
  have hopen : IsOpen (π '' (W.ι ⁻¹' W')) := π.isOpenMap _ (hW'.preimage W.ι.continuous)
  have hz₀ : G p ⤳ π z₀ := hfib p _ (by rw [hπρx]; exact hx₀y)
  obtain ⟨z, hzW', hzp⟩ := hz₀.mem_open hopen ⟨z₀, hx₀W', rfl⟩
  apply hθp
  refine ⟨z, hsub ⟨hzW', ?_⟩, hzp⟩
  show f z.1 = hS₀.fromSpec p
  rw [← hπρx, hzp, hρθ]

/-- Nowhere density in fibres spreads out from the generic fibre -/
theorem _root_.solution
    {X Y : Scheme.{0}} (f : X ⟶ Y) [Smooth f] [QuasiCompact f] [IsNoetherian Y]
    (η : Y) (hη : closure ({η} : Set Y) = Set.univ) (Z : Set X) (hZ : IsClosed Z)
    (hgen : ∀ W : Set X, IsOpen W → (W ∩ f ⁻¹' {η}).Nonempty → ¬ W ∩ f ⁻¹' {η} ⊆ Z) :
    ∃ V : Set Y, IsOpen V ∧ η ∈ V ∧
      ∀ y ∈ V, ∀ W : Set X, IsOpen W → (W ∩ f ⁻¹' {y}).Nonempty → ¬ W ∩ f ⁻¹' {y} ⊆ Z := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := {}
  have hloc : ∀ x : X, ∃ W : X.Opens, x ∈ W ∧ ∃ V : Set Y, IsOpen V ∧ η ∈ V ∧ ∀ y ∈ V,
      ∀ W' : Set X, IsOpen W' → (W' ∩ W ∩ f ⁻¹' {y}).Nonempty → ¬ W' ∩ f ⁻¹' {y} ⊆ Z := by
    intro x
    obtain ⟨S₀, hS₀, W, hW, hxW, e, d, t, ht⟩ := AlgebraicGeometry.Smooth.exists_etale_coordinates f x
    exact ⟨W, hxW, q16oid_chart f η hη Z hZ hgen S₀ hS₀ W hW e d t ht⟩
  choose Wx hxW Vx hVo hηV hV using hloc
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x => (Wx x : Set X))
    (fun x => (Wx x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x, hxW x⟩)
  refine ⟨⋂ x ∈ s, Vx x, isOpen_biInter_finset fun x _ => hVo x,
    Set.mem_iInter₂.mpr fun x _ => hηV x, ?_⟩
  rintro y hy W' hW' ⟨x₀, hx₀W', hx₀y⟩
  obtain ⟨x, hxs, hx₀⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x₀))
  exact hV x y (Set.mem_iInter₂.mp hy x hxs) W' hW' ⟨x₀, ⟨hx₀W', hx₀⟩, hx₀y⟩

end
