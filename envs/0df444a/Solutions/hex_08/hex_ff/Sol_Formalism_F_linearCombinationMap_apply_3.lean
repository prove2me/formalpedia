-- Prove2me | solution 3 for Formalism.F.linearCombinationMap_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:47:27.724282+00:00
-- url     : https://prove2.me/submissions/aefdc682-fa72-4b20-8a89-0caf985010d2

import Definitions.hex_4d.hex_11.Def_Formalism_LatticeSlopes_Statement
import Definitions.hex_4d.hex_cf.Def_Formalism_LatticeSlopes_LatticeSlopesProofs_GramDetLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module
noncomputable section
open Formalism Formalism.F
theorem solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] (v : ι → E) (c : EuclideanSpace ℝ ι) :
    linearCombinationMap v c = ∑ i, c i • v i := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold linearCombinationMap; first | rfl | simp_all | ring | omega | grind | aesop)
