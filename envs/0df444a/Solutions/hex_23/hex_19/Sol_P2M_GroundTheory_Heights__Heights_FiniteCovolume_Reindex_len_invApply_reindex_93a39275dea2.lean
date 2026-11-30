-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FiniteCovolume_Reindex_len_invApply_reindex_93a39275dea2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:27:36.265056+00:00
-- url     : https://prove2.me/submissions/bea990cc-d3ae-49b7-b3ca-30c9be1d02a4

import Mathlib
import Definitions.hex_5a.hex_78.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_Objects
import Definitions.hex_10.hex_73.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_ReindexBasis
import Theorems.hex_66.hex_5b.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_Reindex_vecAt_reindex_d2caba98032f
import Theorems.hex_ee.hex_14.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_Reindex_invApply_reindex_581a33a6f918
import Theorems.hex_3e.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_Reindex_len_majReindex_2e540ff5be33

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FiniteCovolume GroundTheory.Heights₂.Heights.FiniteCovolume.Reindex
open NumberField GroundTheory.Automorphic Module Matrix Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
variable {W : Type*} [AddCommGroup W] [Module E W]
variable [NumberField E]
namespace GroundTheory.Heights₂.Heights.FiniteCovolume.Reindex
theorem _root_.solution {h : HermitianForm F E W} {v : Basis ι E W} (e : ι ≃ κ)
    (M : Majorant h v) (g : archUnitary h v) (x : W) :
    (majReindex e M).len (invApply (archReindex h v e g) (vecAt (v.reindex e) x)) =
      M.len (invApply g (vecAt v x)) := by
  rw [vecAt_reindex, invApply_reindex, len_majReindex]
end GroundTheory.Heights₂.Heights.FiniteCovolume.Reindex
