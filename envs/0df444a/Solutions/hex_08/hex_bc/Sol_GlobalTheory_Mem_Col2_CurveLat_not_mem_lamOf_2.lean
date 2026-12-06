-- Prove2me | solution 2 for GlobalTheory.Mem.Col2.CurveLat.not_mem_lamOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T19:47:47.389718+00:00
-- url     : https://prove2.me/submissions/bda9d058-eb92-417f-a4fc-a525b95a470e

import Mathlib
import Definitions.hex_79.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsIntegralHalf
import Definitions.hex_ca.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeInvariantsPeriodPairDictionary
import Definitions.hex_4a.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCurveLattice
import Theorems.hex_98.hex_b8.Thm_GlobalTheory_Mem_Col2_CurveLat_not_isIntegral_of_re
import Theorems.hex_f0.hex_ec.Thm_GlobalTheory_Mem_Col2_CurveLat_mem_lamOf_top

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker GlobalTheory.Mem GlobalTheory.Mem.Col2 Matrix
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.CurveLat
variable {R : Ranks} (H : Host R)
namespace GlobalTheory.Mem.Col2.CurveLat
theorem _root_.solution (δ : ℂ) (hδ : δ ≠ 0) {z : ℂ} (hz : z.re = 1 / 4) : δ * z ∉ Th.lamOf H ⊤ δ := by
  rw [mem_lamOf_top]
  rintro ⟨c, hc⟩
  apply not_isIntegral_of_re hz
  rw [mul_left_cancel₀ hδ hc]
  exact (Algebra.IsIntegral.isIntegral (R := ℤ) c).map (embO H).toIntAlgHom
end GlobalTheory.Mem.Col2.CurveLat
