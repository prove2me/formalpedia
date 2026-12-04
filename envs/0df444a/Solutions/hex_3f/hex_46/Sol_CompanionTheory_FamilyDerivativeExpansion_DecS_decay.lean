-- Prove2me | solution 1 for CompanionTheory.FamilyDerivativeExpansion.DecS.decay
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:41:17.094627+00:00
-- url     : https://prove2.me/submissions/392dfc60-eba7-4b30-81d4-e38cc296d989

import Definitions.hex_e0.hex_21.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_DecBoundOfCompact
import Definitions.hex_50.hex_cf.Def_Formalism_HermitianCurvature_BesselNonvanishingReduction
import Definitions.hex_b5.hex_15.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialProperness_ZhatNormLinearBound
import Definitions.hex_47.hex_f9.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_AdmissibleOfIwasawa
import Definitions.hex_bd.hex_86.Def_CompanionTheory_AutomorphicTheory_KFiniteVectors_KDecay
import Definitions.hex_23.hex_46.Def_CompanionTheory_AutomorphicTheory_RankOneEstimates_DecSender
import Theorems.hex_66.hex_cd.Thm_CompanionTheory_FamilyDerivativeExpansion_DecS_room
import Theorems.hex_3f.hex_9e.Thm_CompanionTheory_FamilyDerivativeExpansion_DecS_decayM
import Theorems.hex_6e.hex_b8.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsEquivalent_trans
import Theorems.hex_7b.hex_62.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sum
import Theorems.hex_91.hex_05.Thm_PI_UnitaryGroupMassFormula_PolyCoef_IsPD_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData ReciprocityTheory.ChartRestriction.DS
open scoped InnerProductSpace
noncomputable section
open CompanionTheory CompanionTheory.FamilyDerivativeExpansion CompanionTheory.FamilyDerivativeExpansion.DecS
namespace CompanionTheory.FamilyDerivativeExpansion.DecS
theorem _root_.solution {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool} {lam : Fin (2 * r + k + 1) → ℝ} {h : ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {σ : Mx k r → (H →L[ℂ] H)}
    (hl : Formalism.QuantumDeterminants.IsHCParam lam) (hσ : PI.UpqRep.IsDSHpk k r ε lam σ) (hg : Formalism.QuantumDeterminants.GapAtLeast ε lam h)
    (hh : 120 * ((2 * r + k + 1 : ℕ) : ℝ) ^ 3 ≤ h) (v0 : H) (hv0 : v0 ∈ PI.UpqRep.smoothVecs (k := k) (r := r) σ) :
    ∃ (C : ℝ) (Ws : List (List (Mx k r))), (∀ W ∈ Ws, ∀ X ∈ W, PI.UpqRep.InLieHpk k r X) ∧
      ∀ b : ℝ, b ≤ aOf r h → ∀ w ∈ PI.UpqRep.smoothVecs (k := k) (r := r) σ, ∀ x ∈ Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk k r),
        ‖⟪v0, σ x w⟫_ℂ‖ ≤ C * (Ws.map fun W => ‖PI.UpqRep.dsigW (k := k) (r := r) σ W w‖).sum * B.gN x ^ (-b) := by
  have h0 : 0 ≤ h := le_trans (by positivity) hh
  have ha0 : 0 ≤ aOf r h := by unfold aOf; positivity
  have ha : aOf r h ≤ h / 8 := by
    unfold aOf
    have hs : (1 : ℝ) ≤ √(2 * ((r : ℝ) + 1)) := Real.one_le_sqrt.2 (by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)])
    exact div_le_div_of_nonneg_left h0 (by norm_num) (by linarith)
  have hm : thrStar ε + (⌈aOf r h⌉₊ : ℕ) < h := by
    have := room (by omega) ε hh
    have := Nat.ceil_lt_add_one ha0
    linarith
  obtain ⟨C, Ws, h1, h2⟩ := decayM hl hσ hg _ hm v0 hv0
  exact ⟨C, Ws, h1, fun b hb => h2 b (hb.trans (Nat.le_ceil _))⟩
end CompanionTheory.FamilyDerivativeExpansion.DecS
