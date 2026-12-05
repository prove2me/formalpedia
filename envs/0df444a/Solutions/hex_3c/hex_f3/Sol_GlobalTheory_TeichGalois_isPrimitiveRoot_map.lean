-- Prove2me | solution 1 for GlobalTheory.TeichGalois.isPrimitiveRoot_map
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:09:54.126456+00:00
-- url     : https://prove2.me/submissions/3941570e-7deb-40d9-8162-ae6e32d9e9c5

import Mathlib
import Definitions.hex_51.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EmbeddingMemCoefficientField
import Definitions.hex_38.hex_be.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsRingEquivOfIsTranscendenceBasis
import Definitions.hex_32.hex_37.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FbarExistsComplexAutCompEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
noncomputable section
open GlobalTheory GlobalTheory.TeichGalois
variable {g : ℕ} [Fact g.Prime]
theorem solution (t : Formalism.CyclotomicNorms.Fbar g →* ℂ)
    (ht : ∀ x y : Formalism.CyclotomicNorms.Fbar g, x ≠ 0 → y ≠ 0 → t x = t y → x = y) {u : Formalism.CyclotomicNorms.Fbar g} {m : ℕ}
    (hm : 0 < m) (hu : IsPrimitiveRoot u m) : IsPrimitiveRoot (t u) m := by
  have hu0 : u ≠ 0 := hu.ne_zero hm.ne'
  refine ⟨by rw [← map_pow, hu.pow_eq_one, map_one], fun l hl => hu.dvd_of_pow_eq_one l ?_⟩
  exact ht _ _ (pow_ne_zero _ hu0) one_ne_zero (by rw [map_pow, hl, map_one])
