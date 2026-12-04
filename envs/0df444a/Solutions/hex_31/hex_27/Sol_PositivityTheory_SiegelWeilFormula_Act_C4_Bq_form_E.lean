-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Act.C4.Bq.form_E
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T15:08:46.908725+00:00
-- url     : https://prove2.me/submissions/cb0883f5-6ad3-4528-9553-a4244a7fa860

import Definitions.hex_fc.hex_72.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ParabolicBlockForms_QE
import Definitions.hex_a4.hex_eb.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdelicFormCongruences_IncMFromBlocks
import Definitions.hex_0c.hex_97.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ParabolicBlockForms_LagrangianConditionParabolicMul
import Theorems.hex_02.hex_3b.Thm_PositivityTheory_SiegelWeilFormula_Act_C4_Bq_QA_eq
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_31.hex_63.Thm_P2M_PositivityTheory_SiegelWeilFormula_kfour_incM_mul__8fe447301b7c
import Theorems.hex_94.hex_a3.Thm_P2M_PositivityTheory_SiegelWeilFormula_kunf_incM_mul__723c414932d5
import Theorems.hex_42.hex_68.Thm_PositivityTheory_SiegelWeilFormula_Act_C4_Bq_NQ_map
import Theorems.hex_52.hex_a8.Thm_PositivityTheory_SiegelWeilFormula_Afc_frame_form
import Theorems.hex_1e.hex_eb.Thm_PositivityTheory_SiegelWeilFormula_Afc_incM_map_cA
import Theorems.hex_50.hex_cd.Thm_PositivityTheory_SiegelWeilFormula_Afc_incM_transpose
import Theorems.hex_00.hex_f2.Thm_PositivityTheory_SiegelWeilFormula_kfour_incM_injective
import Theorems.hex_18.hex_3c.Thm_PositivityTheory_SiegelWeilFormula_kunf_incM_map_cA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical ComplexOrder
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open GlobalTheory.Doubling (absE)
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Act PositivityTheory.SiegelWeilFormula.Act.C4
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {d : SD σ} (L : LD d)
open PositivityTheory.SiegelWeilFormula.Act.C4.Bq
namespace PositivityTheory.SiegelWeilFormula.Act.C4.Bq
theorem _root_.solution {n : ℕ} {Y : Spc F E n} {b : GL (Fin n ⊕ Fin n) E} {ε : ℤˣ} (hb : kfour.FrameEq σ Y b ε) (g : G2 σ Y)
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E} (hM : inFrame b g = incM F M) :
    Mᵀ * QE n ε * M.map σ = QE n ε := by
  have h1 := Afc.frame_form hb g
  rw [hM, QA_eq, Afc.incM_transpose, Afc.incM_map_cA, ← kfour.incM_mul', ← kfour.incM_mul'] at h1
  exact kfour.incM_injective h1
end PositivityTheory.SiegelWeilFormula.Act.C4.Bq
