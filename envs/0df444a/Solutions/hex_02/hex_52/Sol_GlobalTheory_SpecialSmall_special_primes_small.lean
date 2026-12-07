-- Prove2me | solution 1 for GlobalTheory.SpecialSmall.special_primes_small
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:56:28.506222+00:00
-- url     : https://prove2.me/submissions/ac5662a0-6201-45ae-bb15-640aa20e00f8

import Definitions.hex_ca.hex_39.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BoundAtTwoAndThreeForFamily
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_32.hex_ef.Def_Development_AutomorphicArithmetic_CyclotomicBounds_SmallFacts
import Definitions.hex_e5.hex_a3.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_JointConditionTameBound
import Definitions.hex_80.hex_ca.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CrysOnCond
import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_1c.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamifiedCoefficientChains
import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_44.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BaseSizes
import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Definitions.hex_6a.hex_91.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpecialPrimesSmallAlongFamily
import Theorems.hex_03.hex_9b.Thm_GlobalTheory_SpecialSmall_ev_pow_le_exp
import Theorems.hex_d4.hex_d1.Thm_GlobalTheory_SpecialSmall_at_one
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_ac.hex_92.Thm_Formalism_MainNotions_FamCore_L_ez
import Theorems.hex_bf.hex_2f.Thm_Formalism_MainNotions_FamCore_one_le_J
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_32.hex_f8.Thm_Formalism_MainNotions_Lnk_ev_pow_le_exp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.NLink
noncomputable section
noncomputable section
open Filter
namespace GlobalTheory.SpecialSmall
theorem _root_.solution : ∀ {eps : ℝ} (Fm : FamP eps), ∀ C : ℝ, 1 ≤ C → ∃ x0 : ℝ, ∀ x ≥ x0, Fm.x1 < x → ∀ i : Fm.Ix x, Small (Fm.L x i) C ∧ 8 ≤ (Fm.L x i).sc.L ∧ 60 ≤ (Fm.D x i).host.splitBound ∧ C ≤ (Fm.L x i).sc.b := by
  intro eps Fm C hC
  have he : 0 < eps := by
    obtain ⟨i⟩ := Fm.Ix_zero
    have := (Fm.L 0 i).sc.eps_pos
    rwa [Fm.L_eps] at this
  have hez : 0 < Fm.ez := div_pos he (lt_of_lt_of_le one_pos Fm.one_le_J)
  have ev1 : ∀ᶠ x : ℝ in atTop, (3 : ℝ) ≤ x := eventually_ge_atTop 3
  have ev2 : ∀ᶠ x : ℝ in atTop, max 16 C ≤ x ^ eps := (tendsto_rpow_atTop he).eventually_ge_atTop _
  have ev3 : ∀ᶠ x : ℝ in atTop, (60 : ℝ) ≤ x ^ (Fm.ez / 5) :=
    (tendsto_rpow_atTop (by positivity)).eventually_ge_atTop _
  have ev4 := GlobalTheory.SpecialSmall.ev_pow_le_exp he (4 * 2 ^ C) ((11 + |Fm.Ct|) * C + eps)
  have ev5 := GlobalTheory.SpecialSmall.ev_pow_le_exp he 32 (5 + eps)
  obtain ⟨x0, hx0⟩ := Filter.eventually_atTop.mp (ev1.and (ev2.and (ev3.and (ev4.and ev5))))
  refine ⟨x0, fun x hx hx1 i => ?_⟩
  obtain ⟨h3, h16, h60, hbig, hbig2⟩ := hx0 x hx
  have hLx : (Fm.L x i).sc.x = x := Fm.L_x x i hx1
  have hLe : (Fm.L x i).sc.eps = eps := Fm.L_eps x i
  have hCt : (Fm.L x i).Ct = Fm.Ct := Fm.Ct_eq x i
  exact GlobalTheory.SpecialSmall.at_one (Fm.L x i) (Fm.params x hx1 i) (Fm.sizes x hx1 i) C hC
    (by rw [hLx]; exact h3) (by rw [hLx, hLe]; exact h16) (by rw [hLx, Fm.L_ez]; exact h60)
    (by rw [hLx, hLe, hCt]; exact hbig) (by rw [hLx, hLe]; exact hbig2)
end GlobalTheory.SpecialSmall
