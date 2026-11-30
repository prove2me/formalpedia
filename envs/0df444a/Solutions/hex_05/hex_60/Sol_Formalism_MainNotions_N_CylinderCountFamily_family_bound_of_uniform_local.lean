-- Prove2me | solution 1 for Formalism.MainNotions.N.CylinderCountFamily.family_bound_of_uniform_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:08:11.84102+00:00
-- url     : https://prove2.me/submissions/c065881f-1790-441b-8688-9d541b000e59

import Definitions.hex_e6.hex_79.Def_Formalism_SharpRestriction_LevelLetterCocycles_FamilyStatementsLocal
import Definitions.hex_05.hex_94.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalShareBounds
import Definitions.hex_c7.hex_2a.Def_Formalism_PeriodIntegrals_ExplicitFormulaCounts_SqfCounts
import Definitions.hex_00.hex_84.Def_Formalism_SharpRestriction_LevelLetterCocycles_CylinderCountFamily
import Theorems.hex_3d.hex_41.Thm_Formalism_MainNotions_N_CylinderCountFamily_badAt_le
import Theorems.hex_eb.hex_11.Thm_Formalism_MainNotions_FamilyNumericLemmas_kF_nonneg
import Theorems.hex_4d.hex_72.Thm_Formalism_ResultantValuation_AdjugateJacobi_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.CylinderCountFamily
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders Formalism.MainNotions.FamilyNumericLemmas Filter Topology Polynomial
namespace Formalism.MainNotions.N.CylinderCountFamily
theorem _root_.solution {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (J : ∀ x, Fm.Ix x → Type) (Dall Dgood : ∀ x i, J x i → ℕ)
    (A : ∀ x (i : Fm.Ix x) (ι : J x i), AllRowsAt (Fm.D x i) (Dall x i ι) (Dgood x i ι)) (hL : LocU Fm J A) :
    FamilyDeficitTheorem Fm J Dall Dgood A := by
  unfold FamilyDeficitTheorem
  intro n₀ Alev C₃ c₃ cb CL x₂ hc hAdm hO
  obtain ⟨C, c, hc0, o, ho, x0, hx0⟩ :=
    hL CL x₂ (fun x hx i ι => ⟨(hAdm x hx i ι).2.1, (hAdm x hx i ι).2.2.2.2⟩) hO
  have hk := Formalism.MainNotions.FamilyNumericLemmas.kF_nonneg hc
  have key : ∀ x ≥ max x0 x₂, ∀ (i : Fm.Ix x) (ι : J x i),
      (Dall x i ι : ℝ) - Dgood x i ι ≤ (kF c₃ * (2 * C)) * br2 (Fm.D x i) c (o x) * Dall x i ι := by
    intro x hx i ι
    obtain ⟨S0, S1, h0, h1, hle⟩ := badAt_le (Fm.D x i) (A x i ι) n₀ Alev C₃ c₃ cb CL hc
      (hAdm x (le_trans (le_max_right _ _) hx) i ι)
    have hp := hx0 x (le_trans (le_max_left _ _) hx) i ι
    have e0 := hp 0 S0 h0
    have e1 := hp 1 S1 h1
    have hD : (0 : ℝ) ≤ Dall x i ι := Nat.cast_nonneg _
    calc (Dall x i ι : ℝ) - Dgood x i ι
        ≤ kF c₃ * (locShare (Fm.D x i) (A x i ι).eVec 0 S0 + locShare (Fm.D x i) (A x i ι).eVec 1 S1) *
          Dall x i ι := hle
      _ ≤ kF c₃ * (2 * C * br2 (Fm.D x i) c (o x)) * Dall x i ι := by
        apply mul_le_mul_of_nonneg_right _ hD
        apply mul_le_mul_of_nonneg_left _ hk
        linarith
      _ = (kF c₃ * (2 * C)) * br2 (Fm.D x i) c (o x) * Dall x i ι := by ring
  constructor
  · unfold FamilyDeficitBracketBound
    exact ⟨kF c₃ * (2 * C), c, hc0, o, ho, max x0 x₂, key⟩
  · intro hX
    unfold Formalism.MainNotions.ArithmeticCylinders.ParX at hX
    obtain ⟨x1, hx1⟩ := hX (kF c₃ * (2 * C)) c o hc0 ho
    unfold FamilyExpDeficitBound
    refine ⟨max x1 (max x0 x₂), fun x hx i ι => ?_⟩
    unfold ExpDeficitBound'
    exact le_trans (key x (le_trans (le_max_right _ _) hx) i ι)
      (mul_le_mul_of_nonneg_right (hx1 x (le_trans (le_max_left _ _) hx) i) (Nat.cast_nonneg _))
end Formalism.MainNotions.N.CylinderCountFamily
