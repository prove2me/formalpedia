-- Prove2me | solution 1 for GlobalTheory.Mean4O.exists_limFam_and_tiePs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:38:26.818753+00:00
-- url     : https://prove2.me/submissions/4fb870aa-26a5-4377-ad4f-0385f9567538

import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_9c.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvPolynomialEqZeroOfEvalEqZeroOnOpen
import Definitions.hex_6e.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CauchyLogSqrtTendstoStatement
import Definitions.hex_4f.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LimitFamilyExistsOfCauchyStatement
import Definitions.hex_09.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FamilyRegularityCauchyEstimateStatement
import Definitions.hex_5b.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LimitFamilyAndPolynomialsExist
import Theorems.hex_3e.hex_a4.Thm_GlobalTheory_Mean4O_exists_poly_lim
import Theorems.hex_b8.hex_8d.Thm_GlobalTheory_T_family_regularity_cauchy_estimate
import Theorems.hex_d6.hex_4e.Thm_GlobalTheory_T_limit_family_exists_of_cauchy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4 GlobalTheory.Mean4O
noncomputable section
open GlobalTheory GlobalTheory.Mean4O
variable {D : D7} {Y : ShimX D.what₂.Tau}
namespace GlobalTheory.Mean4O
theorem _root_.solution : ∀ (D : D7) (Y : ShimX D.what₂.Tau) (T : Real0 Y), (∀ c, (T.F c).FamR Y.j) →
    (TieDeg T → ∃ Φ, LimFam (Y := Y) Φ) ∧ ∀ A : SlopeTestRemainingChoices Y, ∃ Ps, TiePs T { A with Ps := Ps } := by
  intro D Y T hF
  refine ⟨fun hT => GlobalTheory.T.limit_family_exists_of_cauchy D Y fun B hB u hu hs => ?_, fun A => ?_⟩
  · obtain ⟨C, hC⟩ := GlobalTheory.T.family_regularity_cauchy_estimate D Y T hF 1
    refine ⟨Fintype.card Y.Comp * C, Real.exp 2, fun R R' hR hR' => ?_⟩
    have hn : ‖u‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun τ =>
      (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i =>
        (le_ciSup (f := fun x : Rt D.what₂.Tau Y.N => |u x.1 x.2|) (Set.finite_range _).bddAbove (τ, i)).trans hs
    rw [hT B hB R hR u, hT B hB R' (hR.trans hR') u, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun c _ =>
      hC B c u (fun τ a b h h' => sub_nonneg.1 (hu τ a b h h')) hn 0 ⟨le_rfl, zero_le_one⟩ R R' hR hR').trans_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  · choose Ps h using exists_poly_lim T hF
    exact ⟨Ps, fun B _ c => h B c⟩
end GlobalTheory.Mean4O
