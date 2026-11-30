-- Prove2me | solution 1 for GroundTheory.Global.adelicChar_ne_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:34:16.135536+00:00
-- url     : https://prove2.me/submissions/11b7c1b6-fbd3-4fee-b68c-360e7e7e7c32

import Mathlib
import Definitions.hex_cb.hex_c6.Def_GroundTheory_GlobalFields_Adele_Approximation
import Definitions.hex_45.hex_8e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InfiniteTraceAlgebraMap
import Definitions.hex_7a.hex_53.Def_GroundTheory_GlobalFields_TateThesis_AdelicChar
import Theorems.hex_c0.hex_de.Thm_GroundTheory_Global_adelicChar_infinite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion IsDedekindDomain
  IsDedekindDomain.HeightOneSpectrum Topology Filter
open scoped NumberField.AdeleRing RestrictedProduct FourierTransform nonZeroDivisors
noncomputable section
variable (K : Type*) [Field K] [NumberField K]
variable {K}
namespace GroundTheory.Global
theorem _root_.solution : adelicChar K ≠ 1 := by
  intro h
  set n := Module.finrank ℚ K with hn
  have hn0 : (n : ℚ) ≠ 0 := by
    have := Module.finrank_pos (R := ℚ) (M := K)
    exact_mod_cast this.ne'
  have htr : Algebra.trace ℚ K (algebraMap ℚ K (1 / (2 * n))) = 1 / 2 := by
    rw [Algebra.trace_algebraMap, ← hn, nsmul_eq_mul]
    field_simp
  have h1 : adelicChar K
      ((algebraMap K (InfiniteAdeleRing K) (algebraMap ℚ K (1 / (2 * n))), 0) :
        InfiniteAdeleRing K × FiniteAdeleRing (𝓞 K) K) = 1 := by
    rw [h]
    rfl
  rw [adelicChar_infinite, infiniteTrace_algebraMap, htr, fourierChar_eq_one_iff] at h1
  obtain ⟨m, hm⟩ := h1
  have : (2 * m : ℝ) = -1 := by
    push_cast at hm
    linarith
  have : (2 * m : ℤ) = -1 := by exact_mod_cast this
  omega
end GroundTheory.Global
