-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.exists_nbhd_vanish_off
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T05:21:55.291379+00:00
-- url     : https://prove2.me/submissions/8899b400-4552-48db-bb66-e5361db1dad7

import Mathlib
import Definitions.hex_07.hex_11.Def_WeilConjectures_TraceFormula_FinitenessCdCurveSupport

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.exists_nbhd_vanish_off`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TensorProduct FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] {X : Scheme.{0}} (c : X ⟶ Spec (CommRingCat.of k)) [IsIntegral X]
  [SmoothOfRelativeDimension 1 c]

attribute [local instance] WeilConjectures.Curve.rightAlg WeilConjectures.Curve.genericField

variable {R : SmallEtaleAbelianSheaf X}

set_option maxHeartbeats 1600000 in
include c in

/-- Generically zero sections are supported at one point locally -/
theorem _root_.solution (hR : GenericZero X R) (V : X.Etale)
    (a : ToType (R.obj.obj (op V))) (p : V.left) :
    ∃ (V' : X.Etale) (f : V' ⟶ V), p ∈ Set.range f.left ∧
      ∀ (T : X.Etale) (m : T ⟶ V'), (∀ t, T.hom t ≠ V.hom p) → R.obj.map (m ≫ f).op a = 0 := by
  obtain ⟨U, hU, _, B, φ, hφ, _, fc, pc, hpc⟩ := exists_chart c V p
  letI := φ.hom.toAlgebra
  haveI : Algebra.Etale Γ(X, U) B := hφ
  haveI := functionField_isFractionRing_of_isAffineOpen X U hU
  have := isDedekindDomain_affine c hU
  have hBD : IsDedekindDomain B := Curve.isDedekindDomain_of_etale' (A := Γ(X, U))
  let L := X.functionField ⊗[Γ(X, U)] B
  let Ω := AlgebraicClosure L
  let ψ : B →+* Ω := (algebraMap L Ω).comp (algebraMap B L)
  let ξ : Spec (CommRingCat.of Ω) ⟶ Spec X.functionField :=
    Spec.map (CommRingCat.ofHom (algebraMap X.functionField Ω))
  let y : Spec (CommRingCat.of Ω) ⟶ (chart hU φ hφ).left := Spec.map (CommRingCat.ofHom ψ)
  have hy : y ≫ (chart hU φ hφ).hom = ξ ≫ genericMap X := by
    change Spec.map (CommRingCat.ofHom ψ) ≫ Spec.map φ ≫ hU.fromSpec = _
    rw [genericMap_eq hU, ← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    congr 2
    ext b
    change algebraMap L Ω (algebraMap B L (φ b)) =
      algebraMap X.functionField Ω (algebraMap Γ(X, U) X.functionField b)
    rw [IsScalarTower.algebraMap_apply X.functionField L Ω]
    congr 1
    rw [← IsScalarTower.algebraMap_apply Γ(X, U) X.functionField L,
      Algebra.TensorProduct.algebraMap_apply']
    rfl
  let yp : (Scheme.pointSmallEtale (ξ ≫ genericMap X)).fiber.obj (chart hU φ hφ) := Over.homMk y hy
  obtain ⟨W, kW, w, hw, hW0⟩ := exists_eq_zero_of_genericZero hR ξ yp (R.obj.map fc.op a)
  let wl : Spec (CommRingCat.of Ω) ⟶ W.left := w.left
  have hwy : wl ≫ kW.left = y := congrArg (fun z ↦ z.left) hw
  have := etale_left kW
  have hO : IsOpen (Set.range kW.left) := kW.left.isOpenMap.isOpen_range
  have hyO : y default ∈ Set.range kW.left :=
    ⟨wl default, by rw [← Scheme.Hom.comp_apply, hwy]⟩
  obtain ⟨_, ⟨s, rfl⟩, hys, hsO⟩ :=
    (PrimeSpectrum.isTopologicalBasis_basic_opens (R := B)).exists_subset_of_mem_open hyO hO
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact (PrimeSpectrum.mem_basicOpen _ _).mp hys (Ideal.zero_mem _)
  let x₀ := V.hom p
  let Bad : Set (PrimeSpectrum B) :=
    {P | s ∈ P.asIdeal ∧ (chart hU φ hφ).hom P ≠ x₀}
  have hBad : Bad.Finite := (finite_setOf_mem hs0).subset fun P hP ↦ hP.1
  have hBad0 : ∀ P ∈ Bad, P.asIdeal ≠ ⊥ := fun P hP h ↦ hs0 (by simpa [h] using hP.1)
  have hpc0 : (chart hU φ hφ).hom pc = x₀ := by
    rw [← MorphismProperty.Over.w fc, Scheme.Hom.comp_apply]
    exact congrArg _ hpc
  have hpcBad : (pc : PrimeSpectrum B) ∉ Bad := fun h ↦ h.2 hpc0
  obtain ⟨t, htq, htP⟩ := exists_avoid hBad hBad0 pc hpcBad
  let loc : B ⟶ CommRingCat.of (Localization.Away t) := CommRingCat.ofHom (algebraMap _ _)
  have hloc : loc.hom.Etale := RingHom.etale_algebraMap.mpr inferInstance
  have hφ'' : (φ ≫ loc).hom.Etale := RingHom.Etale.stableUnderComposition φ.hom loc.hom hφ hloc
  let f'' : chart hU (φ ≫ loc) hφ'' ⟶ chart hU φ hφ :=
    MorphismProperty.Over.homMk (Spec.map loc) (by
      change Spec.map loc ≫ Spec.map φ ≫ hU.fromSpec = Spec.map (φ ≫ loc) ≫ hU.fromSpec
      rw [Spec.map_comp, Category.assoc]) trivial
  have hrange : Set.range f''.left = (PrimeSpectrum.basicOpen t : Set (PrimeSpectrum B)) :=
    PrimeSpectrum.localization_away_comap_range (Localization.Away t) t
  refine ⟨chart hU (φ ≫ loc) hφ'', f'' ≫ fc, ?_, ?_⟩
  · have hpcD : (pc : PrimeSpectrum B) ∈ (PrimeSpectrum.basicOpen t : Set (PrimeSpectrum B)) :=
      (PrimeSpectrum.mem_basicOpen _ _).mpr htq
    rw [← hrange] at hpcD
    obtain ⟨z, hz⟩ := hpcD
    exact ⟨z, by rw [MorphismProperty.Comma.comp_left, Scheme.Hom.comp_apply, hz, hpc]⟩
  · intro T m hT
    rw [← Category.assoc, op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
    refine map_eq_zero_of_range R kW (m ≫ f'') ?_ _ hW0
    rintro _ ⟨z, rfl⟩
    refine hsO ((PrimeSpectrum.mem_basicOpen _ _).mpr ?_)
    intro hsP
    have hmem : (m ≫ f'').left z ∈ Set.range f''.left :=
      ⟨m.left z, by rw [MorphismProperty.Comma.comp_left, Scheme.Hom.comp_apply]⟩
    rw [hrange] at hmem
    refine (PrimeSpectrum.mem_basicOpen _ _).mp hmem (htP _ ⟨hsP, ?_⟩)
    have hw' : (m ≫ f'').left ≫ (chart hU φ hφ).hom = T.hom := MorphismProperty.Over.w (m ≫ f'')
    have := congrArg (fun g : T.left ⟶ X ↦ g z) hw'
    simp only [Scheme.Hom.comp_apply] at this
    exact this ▸ hT z

end WeilConjectures.TraceFormula.Finiteness
end

end
