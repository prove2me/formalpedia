-- Prove2me | solution 1 for GlobalTheory.BesselMove.dsig_sigma
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:50:43.425255+00:00
-- url     : https://prove2.me/submissions/af00badf-597c-4d93-bef5-11e5ec614534

import Mathlib
import Definitions.hex_c2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OnePlaceKF
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_ab.hex_23.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmoothMapsClosure
import Definitions.hex_8f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UnitaryGroupMatGroupUnimodular
import Definitions.hex_9f.hex_ed.Def_Formalism_PeriodIntegrals_QuotSetU
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_aa.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TorusNormaliserBessel
import Theorems.hex_78.hex_78.Thm_P2M_GlobalTheory_BesselMove_mul_mem__49174b7e6baf
import Theorems.hex_f4.hex_f2.Thm_CCRuleCW_exp_mem_UH
import Theorems.hex_73.hex_78.Thm_CCRuleCW_lie_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport GlobalTheory.CellAmp Formalism.BasicNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.BesselMove
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
variable {R : Rep k r}
namespace GlobalTheory.BesselMove
theorem _root_.solution (hR : IsURepOn (GG k r) R.σ) {g : MM k r} (hg : g ∈ GG k r) {X : MM k r}
    (hX : PI.UpqRep.InLieHpk k r X) (v : R.H) :
    PI.UpqRep.dsig (k := k) (r := r) R.σ X (R.σ g v) =
      R.σ g (PI.UpqRep.dsig (k := k) (r := r) R.σ (g⁻¹ * X * g) v) := by
  unfold PI.UpqRep.dsig
  have e : (fun t : ℝ => R.σ (NormedSpace.exp ((t : ℂ) • X)) (R.σ g v)) =
      (sigEquiv hR hg) ∘ (fun t : ℝ => R.σ (NormedSpace.exp ((t : ℂ) • (g⁻¹ * X * g))) v) := by
    funext t
    have hm : NormedSpace.exp ((t : ℂ) • X) ∈ GG k r :=
      CCRuleCW.exp_mem_UH _ _ (CCRuleCW.lie_smul _ X hX t)
    show _ = R.σ g (R.σ (NormedSpace.exp ((t : ℂ) • (g⁻¹ * X * g))) v)
    have e1 : (t : ℂ) • (g⁻¹ * X * g) = g⁻¹ * ((t : ℂ) • X) * g := by
      rw [Matrix.mul_smul, Matrix.smul_mul]
    rw [e1, Matrix.exp_conj' _ _ (unit_of hg), ← sig_mul hR hm hg,
      ← sig_mul hR hg (mul_mem' (mul_mem' (inv_mem hg) hm) hg), Matrix.mul_assoc, mic hg]
  rw [e]
  unfold deriv
  rw [ContinuousLinearEquiv.comp_fderiv]
  rfl
end GlobalTheory.BesselMove
