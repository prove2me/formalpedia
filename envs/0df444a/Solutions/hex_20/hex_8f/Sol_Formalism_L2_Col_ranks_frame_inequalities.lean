-- Prove2me | solution 1 for Formalism.L2.Col.ranks_frame_inequalities
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:24:48.645201+00:00
-- url     : https://prove2.me/submissions/e8c25fa6-14d8-4cbd-95c1-6e7d5376b0d7

import Definitions.hex_89.hex_bf.Def_Formalism_LocalToGlobal_Columns_ChainOneB
import Definitions.hex_af.hex_b8.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_ChainCounts
import Definitions.hex_3b.hex_d1.Def_Formalism_LocalToGlobal_Columns_StdBasisFlagSubmoduleOfBlockTriangular
import Theorems.hex_5b.hex_de.Thm_Formalism_HermitianLattices_WeilRepresentation_CocycleEighthPower_t_odd
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
namespace Formalism.L2.Col
theorem _root_.solution (R : Ranks) {m2 j : ℕ} (hm : R.m = m2 + 2) (hj : j ≤ m2 + 1) :
    R.k ≤ R.N j ∧ R.k + R.rS < R.r ∧ R.r + j * R.t = R.N j + cOf R j ∧ 0 < R.t := by
  have h2 := R.two_le_m
  have e : j * (R.t + 1) = j * R.t + j := by ring
  refine ⟨?_, ?_, ?_, R.t_odd.pos⟩
  · unfold Ranks.N
    omega
  · unfold Ranks.rS Ranks.r
    omega
  · unfold Ranks.r Ranks.N cOf
    rw [e]
    omega
end Formalism.L2.Col
