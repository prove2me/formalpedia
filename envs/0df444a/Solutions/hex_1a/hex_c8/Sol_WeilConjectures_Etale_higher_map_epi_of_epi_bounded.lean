-- Prove2me | solution 1 for WeilConjectures.Etale.higher_map_epi_of_epi_bounded
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T17:59:10.899175+00:00
-- url     : https://prove2.me/submissions/c0908374-da5e-4bba-bb18-c593c27c9635

import Mathlib
import Theorems.hex_3b.hex_ac.Thm_WeilConjectures_Etale_RfShriek_vanishing

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.higher_map_epi_of_epi_bounded`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.Etale

/-- Right exactness of the top-degree compactly supported direct image on torsion sheaves -/
theorem _root_.solution {U P S : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j] (p : P ⟶ S)
    [IsLocallyNoetherian S] [IsProper p] (K : Type) [Field K] [PerfectField K]
    (hp : WeilConjectures.TraceFormula.Additivity.LocallyProjective K p) (d : ℕ)
    (hd : ∀ s : S, topologicalKrullDim ↥((j ≫ p).base ⁻¹' {s}) ≤ d)
    (ℓ : ℕ) (hℓ : IsUnit (ℓ : Γ(S, ⊤))) {F G : SmallEtaleAbelianSheaf U} (u : F ⟶ G) [Epi u]
    (N : ℕ) (hN : ℓ ^ N • 𝟙 F = 0) :
    Epi ((RfShriek.higher j p (2 * d)).map u) := by
  have hk : ℓ ^ N • 𝟙 (kernel u) = 0 := by
    apply (cancel_mono (kernel.ι u)).1
    rw [Preadditive.nsmul_comp, Category.id_comp, zero_comp,
      ← Category.comp_id (kernel.ι u), ← Preadditive.comp_nsmul, hN, comp_zero]
  have hv : IsZero ((RfShriek.higher j p (2 * d + 1)).obj (kernel u)) :=
    RfShriek.vanishing j p K hp d hd ℓ hℓ (kernel u) ⟨N, hk⟩ (2 * d + 1) (Nat.lt_succ_self _)
  have hs : (ShortComplex.mk (kernel.ι u) u (kernel.condition u)).ShortExact :=
    { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel u) }
  have := RfShriek.preservesFiniteLimits_shriek j
  have hs' := hs.map_of_exact (shriek j)
  have hE := WeilConjectures.P1Proper.JShriek.exact₃ p hs' (2 * d)
  exact hE.epi_f (hv.eq_of_tgt _ _)

end WeilConjectures.Etale
end

end
