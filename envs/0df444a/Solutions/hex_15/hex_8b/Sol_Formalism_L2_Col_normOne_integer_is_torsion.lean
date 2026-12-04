-- Prove2me | solution 1 for Formalism.L2.Col.normOne_integer_is_torsion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T19:36:07.715012+00:00
-- url     : https://prove2.me/submissions/e7a16c13-1ca2-4ba2-99d3-5c30f1dc4eaa

import Mathlib
import Definitions.hex_ba.hex_1d.Def_Formalism_LocalToGlobal_Columns_InvariantSubspaceCoordsX
import Definitions.hex_bb.hex_e4.Def_Formalism_LocalToGlobal_Columns_RowFormsNZ
import Definitions.hex_26.hex_72.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PDetAll
import Definitions.hex_45.hex_cc.Def_Formalism_LocalToGlobal_Columns_InvariantSubspaceNonzeroXOfRegular
import Theorems.hex_83.hex_8f.Thm_Formalism_L2_Col_nz_exists_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.DivisionValues
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace Formalism.L2.Col
theorem _root_.solution (hconj : ∀ (φ : E →+* ℂ) (x : E), φ (star x) = starRingEnd ℂ (φ x)) {z : 𝓞 E}
    (hz : star ((z : 𝓞 E) : E) * ((z : 𝓞 E) : E) = 1) :
    ∃ ζ : NumberField.Units.torsion E, (((ζ : (𝓞 E)ˣ) : 𝓞 E)) = z := by
  obtain ⟨z', hz', -⟩ := nz_exists_inv hz
  let u : (𝓞 E)ˣ := ⟨z, z', by rw [mul_comm]; exact hz', hz'⟩
  refine ⟨⟨u, (NumberField.Units.mem_torsion E).mpr fun w => ?_⟩, rfl⟩
  have h1 := congrArg w.embedding hz
  rw [map_mul, hconj, map_one] at h1
  have h2 : ‖w.embedding ((z : 𝓞 E) : E)‖ ^ 2 = 1 := by
    have h3 : ((Complex.normSq (w.embedding ((z : 𝓞 E) : E)) : ℝ) : ℂ) = 1 := by
      rw [Complex.normSq_eq_conj_mul_self]
      exact h1
    rw [← Complex.normSq_eq_norm_sq]
    exact_mod_cast h3
  rw [← NumberField.InfinitePlace.norm_embedding_eq]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h2
end Formalism.L2.Col
