-- Prove2me | solution 1 for Formalism.L2.Col.symIndex_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:23:34.132529+00:00
-- url     : https://prove2.me/submissions/06d2d4a5-3bc0-4c8a-b95f-fd368d0bda4e

import Definitions.hex_89.hex_bf.Def_Formalism_LocalToGlobal_Columns_ChainOneB
import Definitions.hex_af.hex_b8.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_ChainCounts
import Definitions.hex_3b.hex_d1.Def_Formalism_LocalToGlobal_Columns_StdBasisFlagSubmoduleOfBlockTriangular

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
theorem _root_.solution {k₀ rS p p' : ℕ} (h : symIdx k₀ rS p = symIdx k₀ rS p') : p = p' := by
  have := congrArg (symIdxInv k₀ rS) h
  rwa [symIdxInv_symIdx, symIdxInv_symIdx] at this
end Formalism.L2.Col
