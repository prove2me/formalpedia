-- Prove2me | solution 2 for PositivityTheory.SiegelWeilFormula.SwLocFin.Shell.exists_nM_pert
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T02:48:20.680961+00:00
-- url     : https://prove2.me/submissions/7eaf7c87-458b-4ccc-8de4-0b3ed7009a73

import Definitions.hex_51.hex_ce.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_MeasurePreservingOfAddEquiv
import Definitions.hex_db.hex_51.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_ShellInv
import Definitions.hex_a7.hex_ee.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_ShellNu
import Definitions.hex_b4.hex_28.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_SetIntegralCharEqZero
import Theorems.hex_21.hex_c1.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_Shell_exists_nM_cs
import Theorems.hex_1a.hex_98.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_Shell_max_le_product_bound
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_4f.hex_d8.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_exists_nM_mul
import Theorems.hex_1e.hex_ea.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_nM_add_le
import Theorems.hex_78.hex_76.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_nM_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.SwLocFin
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gen Filter Topology
open scoped TensorProduct Matrix
open PositivityTheory.SiegelWeilFormula.SwLocFin.Shell
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {v : HeightOneSpectrum (𝓞 F)} {σ : E →ₐ[F] E}
variable (v)
namespace PositivityTheory.SiegelWeilFormula.SwLocFin.Shell
theorem _root_.solution (σ : E →ₐ[F] E) (n : ℕ) : ∃ C, 0 ≤ C ∧ ∀ x b : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E),
    nM v x ≤ 1 → nM v ((cs σ x * b + b * x) + cs σ x * b * x) ≤ C * nM v x * nM v b := by
  obtain ⟨Cm, hCm, hm⟩ := exists_nM_mul (E := E) v n n n
  obtain ⟨Cs, hCs, hs⟩ := exists_nM_cs v σ n n
  refine ⟨Cm * Cs + Cm + Cm * Cm * Cs, by positivity, fun x b hx => ?_⟩
  have ha := nM_nonneg (v := v) x
  have hb := nM_nonneg (v := v) b
  have h1 : nM v (cs σ x * b) ≤ Cm * (Cs * nM v x) * nM v b :=
    (hm _ _).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hs x) hCm) hb)
  have h2 : nM v (b * x) ≤ Cm * nM v b * nM v x := hm _ _
  have h3 : nM v (cs σ x * b * x) ≤ Cm * nM v (cs σ x * b) * nM v x := hm _ _
  have hmax := (nM_add_le (v := v) (cs σ x * b + b * x) (cs σ x * b * x)).trans
    (max_le_max ((nM_add_le (v := v) (cs σ x * b) (b * x))) le_rfl)
  exact hmax.trans (max_le_product_bound hCm hCs ha hx hb h1 h2 h3)
end PositivityTheory.SiegelWeilFormula.SwLocFin.Shell
