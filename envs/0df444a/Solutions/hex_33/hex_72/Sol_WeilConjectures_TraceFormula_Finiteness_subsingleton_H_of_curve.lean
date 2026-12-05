-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.subsingleton_H_of_curve
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T15:31:53.796027+00:00
-- url     : https://prove2.me/submissions/93926f3b-0696-43da-85a8-f8e06565befb

import Mathlib
import Definitions.hex_a6.hex_55.Def_WeilConjectures_TraceFormula_FinitenessCdCurveLerayHeavy1
import Theorems.hex_98.hex_f8.Thm_WeilConjectures_TraceFormula_Finiteness_subsingleton_H_of_genericZero
import Theorems.hex_0b.hex_e8.Thm_WeilConjectures_TraceFormula_Finiteness_subsingleton_H_pushforward_lcc

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.subsingleton_H_of_curve`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale Abelian

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] {X : Scheme.{0}} (c : X ⟶ Spec (CommRingCat.of k)) [IsIntegral X]
  [SmoothOfRelativeDimension 1 c]

set_option maxHeartbeats 1600000 in
include c in

/-- Cohomological dimension of a curve for ℓ-torsion sheaves generically locally constant -/
theorem _root_.solution [IsAlgClosed k] [CompactSpace X] [QuasiSeparatedSpace X]
    [Algebra (RatFunc k) X.functionField] [FiniteDimensional (RatFunc k) X.functionField]
    (ℓ : ℕ) [Fact ℓ.Prime] {ζ : X.functionField} (hζ : IsPrimitiveRoot ζ ℓ)
    (F : SmallEtaleAbelianSheaf X)
    (hF : IsFiniteLocallyConstant ((smallEtalePullback (genericMap X)).obj F))
    (hℓ : ℓ • 𝟙 F = 0) (q : ℕ) : Subsingleton (F.H (q + 3)) := by
  let g := genericMap X
  let u := (smallEtalePullbackPushforwardAdjunction g).unit.app F
  let N := (smallEtalePullback g).obj F
  have hℓN : ℓ • 𝟙 N = 0 := by
    rw [← CategoryTheory.Functor.map_id, ← Functor.map_nsmul, hℓ, Functor.map_zero]
  let Ssub := ShortComplex.mk (kernel.ι u) u (kernel.condition u)
  have hSsub : Ssub.Exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel u)
  let d := cokernel.desc Ssub.f Ssub.g Ssub.zero
  have hd : Mono d := hSsub.mono_cokernelDesc
  have hS3 := shortExact_cokernel (kernel.ι u)
  have hS4 := shortExact_cokernel d
  have hK : GenericZero X (kernel u) :=
    genericZero_kernel u fun Ω _ _ ξ ↦ (bijective_fiber_unit c ξ F).1
  have hCd : GenericZero X (cokernel d) := genericZero_cokernel d fun Ω _ _ ξ y ↦ by
    obtain ⟨x, hx⟩ := (bijective_fiber_unit c ξ F).2 y
    refine ⟨((sfib (ξ ≫ g)).map (cokernel.π (kernel.ι u))).hom x, ?_⟩
    rw [← AddMonoidHom.comp_apply, ← AddCommGrpCat.hom_comp, ← Functor.map_comp,
      cokernel.π_desc]
    exact hx
  have h1 : Subsingleton ((cokernel d).H (q + 2)) :=
    subsingleton_H_of_genericZero (cokernel d) c hCd (q + 1)
  have h2 : Subsingleton (((smallEtalePushforward g).obj N).H (q + 3)) :=
    subsingleton_H_pushforward_lcc c ℓ hζ N hF hℓN q
  have h3 : Subsingleton ((cokernel (kernel.ι u)).H (q + 3)) :=
    @subsingleton_H_X₁ _ _ hS4 (q + 2) h1 h2
  have h4 : Subsingleton ((kernel u).H (q + 3)) :=
    subsingleton_H_of_genericZero (kernel u) c hK (q + 2)
  exact @subsingleton_H_middle _ _ hS3 (q + 3) h4 h3

end WeilConjectures.TraceFormula.Finiteness
end

end
