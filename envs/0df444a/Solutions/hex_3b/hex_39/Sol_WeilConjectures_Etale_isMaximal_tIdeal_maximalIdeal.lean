-- Prove2me | solution 1 for WeilConjectures.Etale.isMaximal_tIdeal_maximalIdeal
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:26:55.592166+00:00
-- url     : https://prove2.me/submissions/4f27ab2b-dc71-404c-85d4-78d30a3e7ddb

import Mathlib
import Definitions.hex_1e.hex_d6.Def_WeilConjectures_PoincareDuality_AcycLocalOrigin

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.isMaximal_tIdeal_maximalIdeal`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open Polynomial IsLocalRing WeilConjectures.PoincareDuality.AcycLocal

namespace WeilConjectures.Etale

universe u

/-- $\mathfrak m[t]+(t)$ is maximal -/
theorem _root_.solution (S : Type) [CommRing S] [IsLocalRing S] :
    (tIdeal S (maximalIdeal S)).IsMaximal := by
  let φ : S[X] →+* ResidueField S := (residue S).comp (Polynomial.constantCoeff (R := S))
  have hφ : Function.Surjective φ := fun z ↦ by
    obtain ⟨s, rfl⟩ := residue_surjective z
    exact ⟨C s, by simp [φ]⟩
  have hker : RingHom.ker φ = tIdeal S (maximalIdeal S) := by
    refine le_antisymm (fun p hp ↦ ?_) (sup_le ?_ ?_)
    · have h0 : p.coeff 0 ∈ maximalIdeal S := by
        rw [RingHom.mem_ker] at hp
        rw [← residue_eq_zero_iff]
        simpa [φ] using hp
      rw [← X_mul_divX_add p]
      exact Ideal.add_mem _
        (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self X)))
        (Ideal.mem_sup_left (Ideal.mem_map_of_mem C h0))
    · rw [Ideal.map_le_iff_le_comap]
      intro m hm
      rw [Ideal.mem_comap, RingHom.mem_ker]
      simpa [φ, residue_eq_zero_iff] using hm
    · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
      simp [φ]
  rw [← hker]
  exact RingHom.ker_isMaximal_of_surjective φ hφ

end WeilConjectures.Etale
end

end
