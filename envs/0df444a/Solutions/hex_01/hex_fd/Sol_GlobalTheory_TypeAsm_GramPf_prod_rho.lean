-- Prove2me | solution 1 for GlobalTheory.TypeAsm.GramPf.prod_rho
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:26:06.347725+00:00
-- url     : https://prove2.me/submissions/458af0f8-3f0b-4ea7-951b-1fdb3dd9c7f4

import Mathlib
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowsMeanC
import Definitions.hex_f8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopTermLem
import Definitions.hex_fb.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealPointGramMinorsAgreeProof
import Theorems.hex_44.hex_dc.Thm_GlobalTheory_TypeAsm_GramPf_frameExp_cast
import Theorems.hex_ef.hex_81.Thm_P2M_GlobalTheory_TypeAsm_GramPf_rdE_pos__97c8621e15c0
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.L2.SG.KappaOffDiagonal
open GlobalTheory GlobalTheory.TypeAsm GlobalTheory.TypeAsm.GramPf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D}
theorem solution (l : ℕ) (hl : l ≤ D.R.rS + 1) :
    ∏ i : Fin l, rhoF D (Fin.castLE hl i) = D.host.rdE ^ (-(frameExp D.R.rS l : ℝ)) := by
  rw [frameExp_cast _ _ hl, ← Finset.sum_neg_distrib, Real.rpow_sum_of_pos (rdE_pos' D)]
  rfl
