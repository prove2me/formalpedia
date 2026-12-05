-- Prove2me | solution 1 for WeilConjectures.Etale.RfShriek.subsingleton_H_shriek_of_ell
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T00:03:38.461634+00:00
-- url     : https://prove2.me/submissions/a44e70a4-63e5-4776-b71e-195f93303674

import Mathlib
import Definitions.hex_45.hex_20.Def_WeilConjectures_Etale_RfShriekAbsolute

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.RfShriek.subsingleton_H_shriek_of_ell`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

universe u

namespace WeilConjectures.Etale.RfShriek

open WeilConjectures.Etale

section Devissage

variable {U P : Scheme.{u}} (j : U ⟶ P) [Etale j]

/-- Vanishing for $\ell$-torsion implies vanishing for $\ell^N$-torsion -/
theorem _root_.solution (ℓ d : ℕ)
    (h1 : ∀ G : SmallEtaleAbelianSheaf U, IsConstructibleTorsion G → ℓ • 𝟙 G = 0 →
      ∀ r : ℕ, 2 * d < r → Subsingleton (((shriek j).obj G).H r))
    (N : ℕ) : ∀ F : SmallEtaleAbelianSheaf U, IsConstructibleTorsion F → (ℓ ^ N) • 𝟙 F = 0 →
      ∀ r : ℕ, 2 * d < r → Subsingleton (((shriek j).obj F).H r) := by
  have := preservesFiniteLimits_shriek j
  induction N with
  | zero =>
    intro F _ hF r _
    have hz : IsZero F := by
      rw [IsZero.iff_id_eq_zero]
      simpa using hF
    exact TraceFormula.Finiteness.subsingleton_H_of_isZero ((shriek j).map_isZero hz) r
  | succ N ih =>
    intro F hF hN r hr
    let φ : F ⟶ F := ℓ • 𝟙 F
    let T := ShortComplex.mk (kernel.ι φ) (cokernel.π (kernel.ι φ)) (cokernel.condition _)
    have hT : T.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _) }

    let Ssub := ShortComplex.mk (kernel.ι φ) φ (kernel.condition φ)
    have hSsub : Ssub.Exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel φ)
    let m := cokernel.desc (kernel.ι φ) φ (kernel.condition φ)
    have hm : Mono m := hSsub.mono_cokernelDesc
    have hπm : cokernel.π (kernel.ι φ) ≫ m = φ := cokernel.π_desc _ _ _

    have hK : ℓ • 𝟙 (kernel φ) = 0 := by
      rw [← cancel_mono (kernel.ι φ), Limits.zero_comp, Linear.smul_comp, Category.id_comp]
      exact kernel.condition φ

    have hC : (ℓ ^ N) • 𝟙 (cokernel (kernel.ι φ)) = 0 := by
      rw [← cancel_mono m, Limits.zero_comp, Linear.smul_comp, Category.id_comp,
        ← cancel_epi (cokernel.π (kernel.ι φ)), Limits.comp_zero, Linear.comp_smul, hπm]
      change (ℓ ^ N) • (ℓ • 𝟙 F) = 0
      rw [smul_smul, ← pow_succ, hN]
    have hcK : IsConstructibleTorsion (kernel φ) :=
      isConstructibleTorsion_kernel φ hF hF
    have hcC : IsConstructibleTorsion (cokernel (kernel.ι φ)) :=
      isConstructibleTorsion_cokernel (kernel.ι φ) hcK hF
    have h₁ : Subsingleton (((shriek j).obj (kernel φ)).H r) := h1 _ hcK hK r hr
    have h₃ : Subsingleton (((shriek j).obj (cokernel (kernel.ι φ))).H r) :=
      ih _ hcC hC r hr
    have hT' := hT.map_of_exact (shriek j)
    have : Subsingleton ((T.map (shriek j)).X₁.H r) := h₁
    have : Subsingleton ((T.map (shriek j)).X₃.H r) := h₃
    exact TraceFormula.Finiteness.subsingleton_H_middle hT' r

end Devissage

section Absolute

variable {K : Type} [Field K] [IsAlgClosed K] {U P : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j]
  (g : P ⟶ Spec (.of K)) [IsProper g]

end Absolute

end WeilConjectures.Etale.RfShriek
end

end
