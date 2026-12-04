-- Prove2me | solution 1 for Formalism.L2.Col.ob2Beta_lt_of_sym
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:50:53.702565+00:00
-- url     : https://prove2.me/submissions/a363f570-a9f0-4a12-b1bf-eed7aa9105bd

import Definitions.hex_89.hex_bf.Def_Formalism_LocalToGlobal_Columns_ChainOneB
import Definitions.hex_af.hex_b8.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_ChainCounts
import Definitions.hex_3b.hex_d1.Def_Formalism_LocalToGlobal_Columns_StdBasisFlagSubmoduleOfBlockTriangular
import Theorems.hex_71.hex_fc.Thm_Formalism_L2_Col_symIndex_lt_iff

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
theorem _root_.solution {k₀ rS r t p0 p : ℕ} (hr : k₀ + rS ≤ r) (hp0 : p0 < r) (h : symIdx k₀ rS p0 < symIdx k₀ rS p) :
    betaExponentOfRanks k₀ rS r t p0 < betaExponentOfRanks k₀ rS r t p := by
  unfold betaExponentOfRanks
  rw [if_pos hp0]
  by_cases hp : p < r
  · rw [if_pos hp]
    exact h
  · rw [if_neg hp]
    have := (symIndex_lt_iff hr).2 hp0
    exact Nat.lt_of_lt_of_le this (Nat.le_add_right r _)
end Formalism.L2.Col
