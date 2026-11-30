-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.GsFr.fix_of_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:30:56.775705+00:00
-- url     : https://prove2.me/submissions/4c871ead-75c6-41af-8624-23d18dd2304a

import Definitions.hex_4f.hex_0e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_AdjugateLastEntrySum
import Definitions.hex_70.hex_e9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_FixOfPos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
open Matrix
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.GsFr
open PI.UnitaryGroupMassFormula.DLm.Gram
variable {k r : ℕ}
namespace PI.UnitaryGroupMassFormula.GsFr
theorem _root_.solution {v w : Fin (2 * r + k + 1) → ℂ} (hw : herm (Hpk k r) w w = 1) (hv : herm (Hpk k r) v v = 1)
    {t₁ t₂ : ℝ} (h1 : 0 < t₁) (h2 : 0 < t₂) (e : (t₁ : ℂ) • v = (t₂ : ℂ) • w) : v = w := by
  have hsc : ∀ (t : ℝ) (u : Fin (2 * r + k + 1) → ℂ),
      herm (Hpk k r) ((t : ℂ) • u) ((t : ℂ) • u) = ((t ^ 2 : ℝ) : ℂ) * herm (Hpk k r) u u := by
    intro t u
    simp only [herm, Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      Complex.star_def, Complex.conj_ofReal]
    push_cast
    ring
  have h3 := congrArg (fun u => herm (Hpk k r) u u) e
  rw [hsc, hsc, hv, hw, mul_one, mul_one] at h3
  have h4 : t₁ ^ 2 = t₂ ^ 2 := by exact_mod_cast h3
  have h5 : t₁ = t₂ := (pow_left_inj₀ h1.le h2.le two_ne_zero).mp h4
  subst h5
  exact smul_right_injective _ (by exact_mod_cast h1.ne') e
end PI.UnitaryGroupMassFormula.GsFr
