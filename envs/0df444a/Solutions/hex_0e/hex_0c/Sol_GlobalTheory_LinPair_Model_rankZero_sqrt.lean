-- Prove2me | solution 1 for GlobalTheory.LinPair.Model.rankZero_sqrt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:49:53.988668+00:00
-- url     : https://prove2.me/submissions/fb6dae5e-c3ec-48cc-8cc1-56361939d84f

import Mathlib
import Definitions.hex_48.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecMapApply
import Definitions.hex_2d.hex_24.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ConclusionRankZero_719714706465a47c
import Definitions.hex_5d.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCoinvQuotEmpty
import Theorems.hex_c6.hex_a7.Thm_GlobalTheory_LinPair_Model_rankZero
import Theorems.hex_62.hex_26.Thm_GlobalTheory_SplitUnitary_Model_isQuad_isHerm_continuous_resEtaPow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.WeilM GlobalTheory.Published.HoweDualityFiniteModel
open scoped Matrix
open GlobalTheory GlobalTheory.LinPair GlobalTheory.LinPair.Model
namespace GlobalTheory.LinPair.Model
theorem _root_.solution (K : Type) [Field K] [CharZero K] [Invertible (2 : K)] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (e : K) [Fact (∀ r : K, r ^ 2 ≠ e + 0 * r)] :
    ∃ (_ : TopologicalSpace (QuadraticAlgebra K e 0)) (_ : IsModuleTopology K (QuadraticAlgebra K e 0))
      (c : QuadraticAlgebra K e 0 →ₐ[K] QuadraticAlgebra K e 0) (δ : QuadraticAlgebra K e 0) (ψ : AddChar K ℂ),
      IsQuad c δ ∧ Continuous ψ ∧ (∀ t, ‖ψ t‖ = 1) ∧ ψ ≠ 1 ∧ RankZero c ψ := by
  obtain ⟨t, m, c, δ, -, ψ, -, hq, -, h1, h2, h3, -, -⟩ := GlobalTheory.SplitUnitary.Model.isQuad_isHerm_continuous_resEtaPow K e 0
  exact ⟨t, m, c, δ, ψ, hq, h1, h2, h3, rankZero c ψ⟩
end GlobalTheory.LinPair.Model
