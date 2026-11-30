-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_OneBlockModel_imp_026d097ccef7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:42:46.073573+00:00
-- url     : https://prove2.me/submissions/a4a8e7ca-69ee-4edb-a29c-476254c79a7e

import Mathlib
import Definitions.hex_a4.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Statements
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_92.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PointHeightDegreeHypotheses
import Definitions.hex_a2.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_POneBlockStandard
import Definitions.hex_21.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ExistsOneBlockLinMonomial
import Theorems.hex_99.hex_da.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_isArithVar_comap_rename_4c187fef48aa
import Theorems.hex_78.hex_85.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_mem_secM_oneBlockPt_iff_e672775702c2
import Theorems.hex_d8.hex_9d.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_mCoordIdeal_eq_comap_081589c6f7ce
import Theorems.hex_1b.hex_fb.Thm_P2M_GroundTheory_Heights__Heights_OneBlockStandard_proof_86583f6dbece


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
open MvPolynomial NumberField
open ReciprocityTheory.ChartRestriction.G.Geo (IsMultiHomog IsArithVar mCoordIdeal secM MRing MRingOver)
noncomputable section
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
namespace OneBlockModel
theorem _root_.solution (hA : Heights.OneBlockModel.Statement) : _root_.GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.OneBlockModel.Statement := by
  intro K _ _ d om i
  refine ⟨?_, fun N hN s ↦ mem_secM_oneBlockPt_iff om i N hN s⟩
  cases d with
  | zero => exact ((om.index_nonempty).elim fun x ↦ x.elim0)
  | succ e =>
    obtain ⟨hstd, hideal, -⟩ := Heights.OneBlockStandard.proof K e i om
    have h := (hA K i (oneBlockSize e i) (HermLattice.standard K (i + 1)) (oneBlockForms om) hstd).2.2.1
    rw [hideal] at h
    rw [mCoordIdeal_eq_comap om]
    exact isArithVar_comap_rename (oneBlockReindexEquiv e i) h
end OneBlockModel
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
