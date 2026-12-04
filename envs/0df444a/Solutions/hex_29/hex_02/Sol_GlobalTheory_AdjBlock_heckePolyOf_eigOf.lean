-- Prove2me | solution 1 for GlobalTheory.AdjBlock.heckePolyOf_eigOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T01:37:55.957132+00:00
-- url     : https://prove2.me/submissions/44120e41-a188-420a-82dd-1716f1218d03

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_0f.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ClassPresBasic
import Definitions.hex_12.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormalFamilyOrthogonalDecomposition
import Definitions.hex_8b.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapRangeAdjointLeBlockSum
import Theorems.hex_c6.hex_f6.Thm_GlobalTheory_AdjBlock_coeff_heckePolyOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Formalism.L2 Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links
open GlobalTheory GlobalTheory.AdjBlock
namespace GlobalTheory.AdjBlock
theorem _root_.solution {n q : ℕ} (hq : 0 < q) {g : ℂ[X]} (hg : g.natDegree ≤ n) :
    Col.heckePolyOf n q (eigOf q g) = g := by
  have : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hq.ne'
  ext k
  rw [coeff_heckePolyOf]
  split_ifs with h
  · rw [eigOf]; field_simp
  · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
end GlobalTheory.AdjBlock
