-- Prove2me | solution 1 for Formalism.L2.Ker.jets_rational_degree_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:57:33.727484+00:00
-- url     : https://prove2.me/submissions/06d734b4-d642-4e63-9644-637e656db892

import Mathlib
import Definitions.hex_bb.hex_6a.Def_Formalism_LocalToGlobal_KernelLattices_RatKDeg
import Definitions.hex_d9.hex_02.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_JetsRationalOfKernelRationality
import Definitions.hex_30.hex_6d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ColInst
import Definitions.hex_c2.hex_33.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_RatKDeg
import Theorems.hex_6e.hex_cd.Thm_Formalism_L2_Ker_jetFieldDeg_le_iff
import Theorems.hex_7b.hex_39.Thm_Formalism_L2_Ker_mem_rangeIF
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H Formalism.MainNotions
namespace Formalism.L2.Ker
theorem _root_.solution : JetsRatDegIff := by
  intro X A a b Sall D dg
  constructor
  · intro h z hz
    have hle : A.jetFieldDeg a b Sall D dg ≤ rangeIF A.σ₀ := by
      rw [jetFieldDeg_le_iff]
      rintro w ⟨N, N', c, x, m, hr, hm, rfl⟩
      exact (mem_rangeIF _ _).2 (h N N' c x hr m hm)
    exact (mem_rangeIF _ _).1 (hle hz)
  · intro h N N' c x hr m hm
    exact h _ (IntermediateField.subset_adjoin ℚ _ ⟨N, N', c, x, m, hr, hm, rfl⟩)
end Formalism.L2.Ker
