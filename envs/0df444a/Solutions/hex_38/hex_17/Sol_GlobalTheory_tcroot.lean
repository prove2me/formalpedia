-- Prove2me | solution 1 for GlobalTheory.tcroot
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:08:57.415945+00:00
-- url     : https://prove2.me/submissions/d3e2d19c-f42d-433b-8b6d-0b3d258b4362

import Definitions.hex_01.hex_09.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsTotallyComplexOfPrimitiveRootThreeLe
import Mathlib
import Mathlib.Tactic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial
open GlobalTheory
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] (ζ : K) (m : ℕ), IsPrimitiveRoot ζ m → 3 ≤ m →
    NumberField.IsTotallyComplex K  := by
  intro K _ _ ζ m hζ hm
  refine ⟨fun v => ?_⟩
  rw [← NumberField.InfinitePlace.not_isReal_iff_isComplex]
  intro hv
  set f := NumberField.InfinitePlace.embedding_of_isReal hv with hf
  have h : IsPrimitiveRoot (f ζ) m := hζ.map_of_injective f.injective
  have h1 : (f ζ)^m = 1 := h.pow_eq_one
  have h2 : |f ζ| = 1 := by
    have : |f ζ| ^ m = 1 := by rw [← abs_pow, h1, abs_one]
    exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) (by omega)).mp this
  have h3 : (f ζ)^2 = 1 := by rw [← sq_abs, h2, one_pow]
  have := h.dvd_of_pow_eq_one 2 h3
  have := Nat.le_of_dvd (by norm_num) this
  omega
