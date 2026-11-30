-- Prove2me | solution 1 for Formalism.L2.Th1.F2.not_all_killed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:33:32.210673+00:00
-- url     : https://prove2.me/submissions/5d034f35-fe3d-4d18-a92b-00ebbd588d72

import Definitions.hex_9e.hex_1a.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_ThetaTranslationOperatorApply
import Definitions.hex_e6.hex_38.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_Th0TranslateProduct
import Definitions.hex_12.hex_e0.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PStdChar
import Definitions.hex_25.hex_2a.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_TwoTorsionOffKernelsExists
import Theorems.hex_e7.hex_e0.Thm_Formalism_L2_Th1_F2_altE_twist
import Theorems.hex_a2.hex_09.Thm_Formalism_L2_Th1_F2_altE_half
import Theorems.hex_2d.hex_a4.Thm_Formalism_L2_Th1_F_altEBasis
import Theorems.hex_92.hex_63.Thm_Formalism_L2_Th1_F_altEInt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.F2
open Formalism.L2.GlobalTheoryTheory Formalism.MainNotions Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
namespace Formalism.L2.Th1.F2
theorem _root_.solution (L : PeriodPair) (c : ℂ) (hc : c.re = 1 / 2) : ∃ x ∈ L.lattice, c * (x / 2) ∉ L.lattice := by
  by_contra h
  push_neg at h
  have h1 := h _ L.ω₁_mem_lattice
  have h2 := h _ L.ω₂_mem_lattice
  obtain ⟨k1, hk1⟩ := F.altEInt L _ _ h1 L.ω₂_mem_lattice
  obtain ⟨k2, hk2⟩ := F.altEInt L _ _ h2 L.ω₁_mem_lattice
  have h3 := altE_twist L c L.ω₁ L.ω₂ hc
  rw [altE_half L c L.ω₁, altE_half L c L.ω₂, hk1, hk2, F.altEBasis L] at h3
  split_ifs at h3
  · have : (2 * k1 - 2 * k2 : ℤ) = -1 := by exact_mod_cast h3
    omega
  · have : (2 * k1 - 2 * k2 : ℤ) = 1 := by exact_mod_cast h3
    omega
end Formalism.L2.Th1.F2
