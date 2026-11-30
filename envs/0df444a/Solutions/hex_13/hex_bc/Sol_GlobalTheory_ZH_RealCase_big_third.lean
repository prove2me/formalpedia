-- Prove2me | solution 1 for GlobalTheory.ZH.RealCase.big_third
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:38:56.137236+00:00
-- url     : https://prove2.me/submissions/122a3ff1-73f1-46a0-a50b-b4ec23e5b7a0

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_ce.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullCub
import Definitions.hex_17.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_RigGen
import Definitions.hex_ee.hex_fd.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_DeltaIsGreatest

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.RealCase
open ReciprocityTheory.ChartRestriction.G.Out Classical
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]
variable {S : ThetaSys o Ω} {ρ : S.Real} {p : ℕ} [Fact p.Prime] {y₀ : S.R →+* PadicAlgCl p} (u : ρ.UTest p y₀)
namespace GlobalTheory.ZH.RealCase
theorem _root_.solution (S : ThetaSys o Ω) (hg : 1 ≤ S.g)
    (h1 : 1 + 2 * (S.g : ℝ) * (2 : ℝ) ^ ((S.g : ℝ) / 2) < S.N)
    (h2 : 2 * ((S.N ^ S.g * S.g.factorial : ℕ) : ℝ) * ((S.g : ℝ) * (3 / 2 : ℝ) ^ S.g * (2 : ℝ) ^ ((S.g : ℝ) / 2 - 1)) * S.N
      < (S.r * S.N : ℕ)) : S.Big := by
  refine ⟨h1, h2, ?_⟩
  have hg' : (1:ℝ) ≤ S.g := by exact_mod_cast hg
  have hN3 : (3:ℝ) < S.N := by
    have h2g : (1:ℝ) ≤ (2:ℝ) ^ ((S.g:ℝ)/2) := Real.one_le_rpow (by norm_num) (by positivity)
    nlinarith
  have hN4 : (4:ℝ) ≤ S.N := by
    have h3 : 3 < S.N := by exact_mod_cast hN3
    have h4 : 4 ≤ S.N := h3
    exact_mod_cast h4
  have h32 : (3/2:ℝ) ≤ (3/2:ℝ) ^ S.g := by
    calc (3/2:ℝ) = (3/2) ^ 1 := by norm_num
      _ ≤ (3/2) ^ S.g := pow_le_pow_right₀ (by norm_num) hg
  have h12 : (1/2:ℝ) ≤ (2:ℝ) ^ ((S.g:ℝ)/2 - 1) := by
    calc (1/2:ℝ) = (2:ℝ) ^ (-1:ℝ) := by rw [Real.rpow_neg_one]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hB : (3/4:ℝ) ≤ (S.g : ℝ) * (3 / 2 : ℝ) ^ S.g * (2 : ℝ) ^ ((S.g : ℝ) / 2 - 1) := by
    calc (3/4:ℝ) = 1 * (3/2) * (1/2) := by norm_num
      _ ≤ _ := by gcongr
  have hBN : (3:ℝ) ≤ ((S.g : ℝ) * (3 / 2 : ℝ) ^ S.g * (2 : ℝ) ^ ((S.g : ℝ) / 2 - 1)) * S.N := by
    nlinarith
  generalize (S.g : ℝ) * (3 / 2 : ℝ) ^ S.g * (2 : ℝ) ^ ((S.g : ℝ) / 2 - 1) = B at h2 hBN
  generalize S.N ^ S.g * S.g.factorial = A at h2 ⊢
  generalize S.r * S.N = M at h2 ⊢
  have hA0 : (0:ℝ) ≤ (A : ℝ) := Nat.cast_nonneg _
  have hlt : ((6 * A : ℕ) : ℝ) < (M : ℝ) := by
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hBN hA0]
  exact_mod_cast hlt
end GlobalTheory.ZH.RealCase
