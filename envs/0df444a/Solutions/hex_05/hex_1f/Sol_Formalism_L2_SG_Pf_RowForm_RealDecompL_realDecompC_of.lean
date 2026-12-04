-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RowForm.RealDecompL.realDecompC_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T18:42:42.333486+00:00
-- url     : https://prove2.me/submissions/63b8a9a1-65ce-4a1a-870e-9159d50ec773

import Mathlib
import Definitions.hex_b3.hex_31.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RealDecompW
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_bd.hex_51.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RealDecompL
import Theorems.hex_a9.hex_fa.Thm_Formalism_L2_SG_Pf_RowForm_RealDecompL_ptRep_of_cell
import Theorems.hex_c5.hex_73.Thm_Formalism_L2_SG_Pf_RowForm_RealDecompL_gv_ne
import Theorems.hex_1b.hex_29.Thm_Formalism_L2_SG_Pf_RowForm_RealDecompL_liftCell_of
import Theorems.hex_67.hex_45.Thm_Formalism_L2_SG_Pf_RowForm_RealDecompW_ptRep_dc
import Theorems.hex_48.hex_9d.Thm_Formalism_L2_SG_RealObj_InfCut_sinfU_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField
open scoped ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RowForm Formalism.L2.SG.Pf.RowForm.RealDecompL
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting.HidaSetting D) (Y : Formalism.L2.SG.Full.Full X) (u u' : D.what₂.Word)
namespace Formalism.L2.SG.Pf.RowForm.RealDecompL
theorem _root_.solution
    (hAt : ∀ t : TermDef.Term D u u' (X.Fu u) (Y.what₂ u), t.G ≠ 0 → t.relevant → ∃ w, t.atPt w) :
    RealDecompC X Y u u' := by
  intro t hrel hG
  obtain ⟨L, U, hL, hU, hLU, hZ⟩ := liftCell_of X Y u u' t hrel (hAt t.toTerm hG hrel)
  obtain ⟨s, hs, s', hs', hpt0⟩ := ptRep_of_cell X u u' t.pt.1 _ L U hL hU hZ
  have hGv := gv_ne X u u' t hG _ L U hL hU hLU _ hpt0
  refine ⟨⟨_, hpt0⟩, fun γ hγ => ?_⟩
  obtain ⟨a, ha, a', ha', hdc⟩ := RealDecompW.ptRep_dc X u u' _ _ γ hpt0 hγ hGv
  have hmul : ∀ (w : D.what₂.Word) {p q : X.B.I.Ginf}, p ∈ X.SinfU w → q ∈ X.SinfU w → p * q ∈ X.SinfU w :=
    fun w p q hp hq => (Pf.SinfSub X.B.I X.eR (X.zR w)).mul_mem hp hq
  refine ⟨s⁻¹ * a⁻¹, hmul u (RealObj.InfCut.sinfU_inv X u hs) (RealObj.InfCut.sinfU_inv X u ha),
    s'⁻¹ * a'⁻¹, hmul u' (RealObj.InfCut.sinfU_inv X u' hs') (RealObj.InfCut.sinfU_inv X u' ha'), ?_⟩
  rw [hdc]
  group
end Formalism.L2.SG.Pf.RowForm.RealDecompL
