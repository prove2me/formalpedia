-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResToAnalyticRes_isAnalyticSubset_A_e369661b06b4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:38:35.468131+00:00
-- url     : https://prove2.me/submissions/9c67728b-b384-4d59-9cb7-a3202ece304c

import Mathlib
import Definitions.hex_99.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsAnResToAnalyticRes
import Definitions.hex_a0.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNonvanishingDense
import Definitions.hex_01.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_EvalEqZeroOfAevalEqZero
import Definitions.hex_06.hex_38.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PResChiSymMeasure
import Definitions.hex_ad.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_MemCoordIdealOfIsHomogeneous
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_67.hex_f2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CNormSt
import Definitions.hex_0d.hex_45.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeIntB
import Definitions.hex_c2.hex_f4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PAnResToAnalyticRes
import Theorems.hex_81.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResToAnalyticRes_exists_gens_23b327a08234
import Theorems.hex_2d.hex_de.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResToAnalyticRes_liftF_mem_J_iff_9ea059035189
import Theorems.hex_33.hex_52.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResToAnalyticRes_evalLift_mdiff_2b9947d167dc
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_7b.hex_57.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_Fib_coe_dehK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.Fib.coe_dehK



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M MeasureTheory Filter Topology
open scoped Manifold ContDiff ComplexConjugate
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.AnResToAnalyticRes
set_option linter.unusedSectionVars false
variable {κ : Type} [Fintype κ]
variable {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] (d : HSMDatum D Ω κ)
attribute [local instance] cs
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.AnResToAnalyticRes
theorem _root_.solution :
    IndefiniteRowSideFullHecke.HilbertSamuel.IsAnalyticSubset D {q : d.R.X | liftF d q ∈ mcPts (ι := GlobalTheory κ) d.J} := by
  obtain ⟨r, g, hg⟩ := exists_gens d
  set A := {q : d.R.X | liftF d q ∈ mcPts (ι := GlobalTheory κ) d.J}
  have hcont : ∀ x j, ContinuousOn (fun q => eval (d.R.lift x q) (map (Int.castRingHom ℂ) (g j))) (d.R.U x) :=
    fun x j y hy => (evalLift_mdiff d x (g j) y hy).continuousAt.continuousWithinAt
  refine ⟨?_, fun q => ⟨d.R.U q, (d.R.isOpen_U q).mem_nhds (d.R.mem_U q), r,
    fun j q' => eval (d.R.lift q q') (map (Int.castRingHom ℂ) (g j)),
    fun j y hy => (evalLift_mdiff d q (g j) y hy).mdifferentiableWithinAt, ?_⟩⟩
  · rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro q hq
    refine ⟨⋃ j, d.R.U q ∩ (fun q' => eval (d.R.lift q q') (map (Int.castRingHom ℂ) (g j))) ⁻¹' {0}ᶜ,
      ?_, isOpen_iUnion fun j => (hcont q j).isOpen_inter_preimage (d.R.isOpen_U q) isOpen_compl_singleton, ?_⟩
    · intro q' hq'
      obtain ⟨j, hq'U, hj⟩ := Set.mem_iUnion.1 hq'
      exact fun hA => hj (((liftF_mem_J_iff d hg q q' hq'U).1 hA) j)
    · have : ¬ ∀ j, eval (d.R.lift q q) (map (Int.castRingHom ℂ) (g j)) = 0 :=
        fun h => hq ((liftF_mem_J_iff d hg q q (d.R.mem_U q)).2 h)
      push Not at this
      obtain ⟨j, hj⟩ := this
      exact Set.mem_iUnion.2 ⟨j, d.R.mem_U q, hj⟩
  · ext q'
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, A]
    constructor
    · rintro ⟨hA, hU⟩
      exact ⟨hU, (liftF_mem_J_iff d hg q q' hU).1 hA⟩
    · rintro ⟨hU, h⟩
      exact ⟨(liftF_mem_J_iff d hg q q' hU).2 h, hU⟩
end GroundTheory.Heights₂.Heights.HilbertSamuel.AnResToAnalyticRes
