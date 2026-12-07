-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Ald.Ldx.diagCols_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T09:05:46.758485+00:00
-- url     : https://prove2.me/submissions/ae92953b-27b8-4eee-897d-45bf20557461

import Definitions.hex_ae.hex_26.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_SiegelD
import Definitions.hex_78.hex_72.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_DiagonalColumns_AdChar
import Theorems.hex_34.hex_75.Thm_P2M_PositivityTheory_SiegelWeilFormula_Ald_cancel_r__e90ea4b26c2d
import Theorems.hex_cc.hex_e8.Thm_PositivityTheory_SiegelWeilFormula_Ald_frame_fromRows
import Theorems.hex_2d.hex_0a.Thm_PositivityTheory_SiegelWeilFormula_Ald_mul_fromRows_one_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Ald PositivityTheory.SiegelWeilFormula.Ald.Ldx
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace PositivityTheory.SiegelWeilFormula.Ald.Ldx
theorem _root_.solution {n : ℕ} {Y : Spc F E n} {b : GL (Fin n ⊕ Fin n) E} (hb : IsFrame2 σ Y b) :
    ∃ tb : GL (Fin n) E, (diagCols (Fin n) : Matrix (Fin n ⊕ Fin n) (Fin n) (AE F E)) =
      incM F b.1.toCols₁ * incM F (tb⁻¹).1 := by
  obtain ⟨tb, htb⟩ := frame_fromRows hb
  refine ⟨tb, ?_⟩
  have e : (incM F b.1).toCols₁ = incM F b.1.toCols₁ := rfl
  rw [mul_fromRows_one_zero, e] at htb
  rw [htb, cancel_r']
end PositivityTheory.SiegelWeilFormula.Ald.Ldx
