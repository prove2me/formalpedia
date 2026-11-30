-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.PolarJacobianDeterminant.Uy_star_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:15:51.034802+00:00
-- url     : https://prove2.me/submissions/92543996-eab2-4294-a160-c804669bd627

import Definitions.hex_ab.hex_92.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HasDerivAtMexpCommAddBracket
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Definitions.hex_bd.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_DetPPos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
open ReciprocityTheory.ChartRestriction.DS.PolarJacobianDeterminant
variable {n : ℕ}
variable {ε : Fin n → Bool} (y : PCoord ε → ℂ)
namespace ReciprocityTheory.ChartRestriction.DS.PolarJacobianDeterminant
theorem _root_.solution : (Uy y)ᴴ * Uy y = 1 := by
  have h := Matrix.mem_unitaryGroup_iff'.mp (pmat_isHermitian y).eigenvectorUnitary.prop
  exact h
end ReciprocityTheory.ChartRestriction.DS.PolarJacobianDeterminant
