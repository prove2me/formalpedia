-- Prove2me | Definitions.hex_e4.hex_b4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WordInduction_BasePointSmoothAndMem
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WordInduction_BasePointSmoothAndMem
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T01:13:31.621187+00:00
-- url     : https://prove2.me/theorems/e4b4234c-713c-5c8f-abe2-5dc2d63ddf0a
-- title:
--   Base Point Smooth And Mem
-- statement:
--   Definitions and structural lemmas for Base Point Smooth And Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WordInduction/BasePointSmoothAndMem.lean

import Definitions.hex_77.hex_3f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WordInduction_DzFamilySmooth
import Theorems.hex_23.hex_dc.Thm_CCRuleCW_main
import Theorems.hex_3b.hex_42.Thm_Formalism_FourierDecayAlt_P_A6x7_Hess_main
import Theorems.hex_1c.hex_2f.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_main
import Theorems.hex_08.hex_11.Thm_Formalism_FourierDecayAlt_P_A6x7_Osc_main
import Theorems.hex_0c.hex_46.Thm_Formalism_FourierDecayAlt_P_A6x7_admitted_main
import Theorems.hex_17.hex_30.Thm_Formalism_FourierDecayAlt_P_CuspidalIrreducibleSubrep_geom
import Theorems.hex_1c.hex_03.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_main
import Theorems.hex_ff.hex_ff.Thm_Formalism_FourierDecayAlt_P_Dx3_geom
import Theorems.hex_1d.hex_02.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_Crit_main
import Theorems.hex_bb.hex_53.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_Lim_geom
import Theorems.hex_06.hex_4c.Thm_Formalism_FourierDecayAlt_P_PBJ_Asm_main
import Theorems.hex_3c.hex_70.Thm_Formalism_FourierDecayAlt_P_ProductIntervalFrames_main
import Theorems.hex_9e.hex_1e.Thm_Formalism_FourierDecayAlt_Q_Adapted_main
import Theorems.hex_b1.hex_bf.Thm_Formalism_FourierDecayAlt_Q_RttLevelZero_main
import Theorems.hex_00.hex_86.Thm_PI_QmLemDWork_main
import Theorems.hex_01.hex_de.Thm_PI_QmSandwichWork_main
import Theorems.hex_19.hex_3e.Thm_PI_QnWCellW_main
import Theorems.hex_9e.hex_0e.Thm_PI_UnitaryCorollaryDerivatives_CRH_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ContDiff ComplexConjugate
noncomputable section
namespace Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
def BasePointSmoothAndMem : Prop :=
  ∀ (k r j : ℕ) (hj : j + 1 ≤ r) (γ : B.Mat k (r - (j + 1))), γ ∈ B.GV k (r - (j + 1)) →
    ContDiffOn ℝ ∞ (fun q : ℂ × (Fin j → Fin j → ℂ) => x0 k r j hj (Matrix.of q.2) q.1 γ)
      {q | q.1 ≠ 0 ∧ (Matrix.of q.2).det ≠ 0} ∧
    ∀ q : ℂ × (Fin j → Fin j → ℂ), q.1 ≠ 0 → (Matrix.of q.2).det ≠ 0 →
      x0 k r j hj (Matrix.of q.2) q.1 γ ∈ Q.Glev k r 0
def Om (k r j : ℕ) (hj : j + 1 ≤ r) (Dm : Set (Q.Mx k r)) (γ : B.Mat k (r - (j + 1))) :
    Set (ℂ × (Fin j → Fin j → ℂ)) :=
  {q | q.1 ≠ 0 ∧ (Matrix.of q.2).det ≠ 0} ∩ (fun q => x0 k r j hj (Matrix.of q.2) q.1 γ) ⁻¹' Dm
section geom
variable {k r j : ℕ} {hj : j + 1 ≤ r} {Dm : Set (Q.Mx k r)} {γ : B.Mat k (r - (j + 1))}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
end geom
section main
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
end main
end Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf


