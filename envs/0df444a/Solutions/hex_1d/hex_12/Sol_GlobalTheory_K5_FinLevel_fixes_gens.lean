-- Prove2me | solution 1 for GlobalTheory.K5.FinLevel.fixes_gens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:19:48.707626+00:00
-- url     : https://prove2.me/submissions/e1f5069c-6d34-4d41-89b9-9b0f17422ffd

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_f7.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegralTraceEqZetaSubOneTopStatement
import Definitions.hex_8c.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InvariantsFromFiniteLevel
import Theorems.hex_e5.hex_d8.Thm_GlobalTheory_K5_FinLevel_zeta_eq_pow
import Theorems.hex_a5.hex_e4.Thm_GlobalTheory_K5_FinLevel_qq_eq_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.FinLevel
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
namespace GlobalTheory.K5.FinLevel
theorem _root_.solution (T : Tower p Ω) (n : ℕ) (g : Gal p Ω) (hg : g ∈ Gn T n) :
    ∀ a ∈ gens T n, g a = a := by
  have hz : g (T.ζ n) = T.ζ n := (Subgroup.mem_inf.mp hg).1
  have hq : g (T.qq n) = T.qq n := (Subgroup.mem_inf.mp hg).2
  rintro a ((⟨r, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩)
  · exact g.commutes r
  · have hi' : i + (n - i) = n := Nat.add_sub_cancel' hi
    rw [zeta_eq_pow T i (n - i), hi', map_pow, hz]
  · have hi' : i + (n - i) = n := Nat.add_sub_cancel' hi
    rw [qq_eq_pow T i (n - i), hi', map_pow, hq]
end GlobalTheory.K5.FinLevel
