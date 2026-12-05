-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.subsingleton_H_pushforward_lcc
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T15:29:24.135579+00:00
-- url     : https://prove2.me/submissions/c3e15d75-bcf2-4e23-8ca1-eb0be4f4190f

import Mathlib
import Definitions.hex_19.hex_91.Def_WeilConjectures_TraceFormula_FinitenessCdCurveLerayHeavy4
import Theorems.hex_d0.hex_cf.Thm_WeilConjectures_Etale_H_pushforward_subsingleton
import Theorems.hex_03.hex_67.Thm_WeilConjectures_TraceFormula_Finiteness_bijective_stalkMap_generic
import Theorems.hex_98.hex_f8.Thm_WeilConjectures_TraceFormula_Finiteness_subsingleton_H_of_genericZero

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.subsingleton_H_pushforward_lcc`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale Abelian TensorProduct

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.Etale.GaloisCech

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{0}} [IsIntegral X]

variable {k : Type} [Field k] (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c]

section Leray

variable [IsAlgClosed k] [Algebra (RatFunc k) X.functionField]
  [FiniteDimensional (RatFunc k) X.functionField]

variable (ℓ : ℕ) [Fact ℓ.Prime] {ζ : X.functionField} (hζ : IsPrimitiveRoot ζ ℓ)

attribute [local instance] Ext.subsingleton_of_injective

set_option maxHeartbeats 1600000 in
include c hζ in

/-- Cohomology of the pushforward of a locally constant sheaf from the generic point -/
theorem _root_.solution [CompactSpace X] [QuasiSeparatedSpace X]
    (N : SmallEtaleAbelianSheaf (Spec X.functionField)) (hN : IsFiniteLocallyConstant N)
    (hℓ : ℓ • 𝟙 N = 0) (q : ℕ) :
    Subsingleton (((smallEtalePushforward (genericMap X)).obj N).H (q + 3)) := by
  let g := genericMap X
  have hS0 := injSeq_shortExact N
  have hQ : RelAcyclic g (chartBasis X) (injSeq N).X₃ := by
    refine ⟨fun n ↦ ext_subsingleton_X₃ n ?_, fun V hV n ↦ ext_subsingleton_X₃ n ?_⟩
    · exact subsingleton_H_of_lcc_field X.functionField ℓ hζ
        (fun L _ _ _ i ↦ tsen_finite (k := k) (X := X) L i) N hN hℓ n
    · obtain ⟨U, hU, hne, B, φ, hφ, hdom, rfl⟩ := hV
      letI := φ.hom.toAlgebra
      haveI : Algebra.Etale Γ(X, U) B := hφ
      haveI := functionField_isFractionRing_of_isAffineOpen X U hU
      letI := Curve.genericField (A := Γ(X, U)) (B := B) (K := X.functionField)
      exact ext_subsingleton_of_iso _ (chartFibreObjIso hU φ hφ) _ _
        (ext_etaleObj_subsingleton (k := k) ℓ hζ N hN hℓ (X.functionField ⊗[Γ(X, U)] B) n)
  have hgQ : ∀ n, Subsingleton (((smallEtalePushforward g).obj (injSeq N).X₃).H (n + 1)) :=
    H_pushforward_subsingleton (chartBasis_covering c) hQ
  let T := (injSeq N).map (smallEtalePushforward g)
  have hex : T.Exact := ShortComplex.exact_of_f_is_kernel _
    (KernelFork.mapIsLimit _ hS0.fIsKernel (smallEtalePushforward g))
  have hmono : Mono T.f := (smallEtalePushforward g).map_mono _
  let d := cokernel.desc T.f T.g T.zero
  have hd : Mono d := hex.mono_cokernelDesc
  have hS1 := shortExact_cokernel T.f
  have hS2 := shortExact_cokernel d
  have hgsurj : ∀ (Ω : Type) [Field Ω] [IsSepClosed Ω]
      (ξ : Spec (CommRingCat.of Ω) ⟶ Spec X.functionField),
      Function.Surjective ((sfib (ξ ≫ g)).map T.g).hom := by
    intro Ω _ _ ξ y
    have hs := bijective_stalkMap_generic c ξ (injSeq N).X₃
    have hsI := bijective_stalkMap_generic c ξ (injSeq N).X₂
    have hepi : Epi ((sfib ξ).map (injSeq N).g) := (sfib ξ).map_epi _
    obtain ⟨x', hx'⟩ := (AddCommGrpCat.epi_iff_surjective _).1 hepi
      ((stalkMap g (ξ ≫ g) (injSeq N).X₃ (tξ ξ)).hom y)
    obtain ⟨x₀, rfl⟩ := hsI.2 x'
    refine ⟨x₀, hs.1 ?_⟩
    have hn := congrArg (fun φ ↦ φ.hom x₀) (stalkMap_naturality ξ (injSeq N).g)
    simp only [AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply] at hn
    exact hn.trans hx'
  have hR : GenericZero X (cokernel d) := genericZero_cokernel d fun Ω _ _ ξ y ↦ by
    obtain ⟨x₀, hx₀⟩ := hgsurj Ω ξ y
    refine ⟨((sfib (ξ ≫ g)).map (cokernel.π T.f)).hom x₀, ?_⟩
    rw [← AddMonoidHom.comp_apply, ← AddCommGrpCat.hom_comp, ← Functor.map_comp,
      cokernel.π_desc]
    exact hx₀
  have h1 : Subsingleton ((cokernel d).H (q + 1)) := subsingleton_H_of_genericZero (cokernel d) c hR q
  have h2 : Subsingleton (T.X₃.H (q + 2)) := hgQ (q + 1)
  have hC : Subsingleton ((cokernel T.f).H (q + 2)) := subsingleton_H_X₁ hS2 (q + 1)
  have h3 : Subsingleton (T.X₂.H (q + 3)) := inferInstance
  exact subsingleton_H_X₁ hS1 (q + 2)

end Leray

end WeilConjectures.TraceFormula.Finiteness
end

end
