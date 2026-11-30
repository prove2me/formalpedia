-- Prove2me | solution 1 for GlobalTheory.WeilVacMove.heisO_line_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:29:14.870441+00:00
-- url     : https://prove2.me/submissions/3fdbef0e-cc4c-456d-97f8-26501e174c76

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_2a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseChart
import Definitions.hex_4a.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SymplecticRealPartVanish
import Definitions.hex_dd.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SmoothIffRealCoordinatesAndRealLines
import Definitions.hex_1b.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ContinuousOfHeisenbergLevelAndSmooth
import Definitions.hex_c8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasDerivAtZeroAndIsTheta
import Theorems.hex_65.hex_ca.Thm_GlobalTheory_WeilVacMove_symplOH_skew
import Theorems.hex_d6.hex_3a.Thm_GlobalTheory_WeilVacMove_continuous_symplOH
import Theorems.hex_a7.hex_49.Thm_GlobalTheory_WeilVacMove_exists_log
import Theorems.hex_18.hex_bf.Thm_GlobalTheory_WeilVacMove_heisO_heisO
import Theorems.hex_47.hex_e6.Thm_GlobalTheory_WeilVacMove_additive_real
import Theorems.hex_9f.hex_d8.Thm_GlobalTheory_WeilVacMove_psi_sympl_line

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff Topology
open GlobalTheory GlobalTheory.WeilVacMove
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FockCompare
variable {D : D7}
variable {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
variable {θ : InfFam D} {σ : (D.what₂.Tau → ℂ) →+ AE D}
namespace GlobalTheory.WeilVacMove
theorem _root_.solution (hψ : IsStdChar D ψ (-1)) {L : ℝ →+ WO S T} (hL : Continuous L)
    (hL0 : ∀ t, (L t).map (finPart D) = 0) (s t : ℝ) (f : WO S T → ℂ) :
    heisO ψ S T (L s) (heisO ψ S T (L t) f) = heisO ψ S T (L (s + t)) f := by
  obtain ⟨lam, hl, hlam⟩ := exists_log hψ
  have h1 : phase lam S T (L 1) (L 1) = 0 := by
    have : phase lam S T (L 1) (L 1) = -phase lam S T (L 1) (L 1) :=
      (congrArg lam (symplOH_skew S T (L 1) (L 1))).trans (map_neg lam _)
    exact self_eq_neg.1 this
  have h2 : phase lam S T (L 1) (L s) = 0 := by
    have := additive_real ((phase lam S T (L 1)).comp L)
      (hl.comp (continuous_symplOH S T hL continuous_const)) s
    exact this.trans (mul_eq_zero_of_right _ h1)
  rw [heisO_heisO, psi_sympl_line hl hlam hL hL0, h2, mul_zero, Complex.exp_zero, one_smul, map_add]
end GlobalTheory.WeilVacMove
