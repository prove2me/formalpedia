-- Prove2me | solution 1 for GlobalTheory.FlagPush.LowMul.root_lower_pair_unique_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:59:06.823301+00:00
-- url     : https://prove2.me/submissions/5a445cf9-6b38-4448-8dfc-ba579cd63d9b

import Definitions.hex_73.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDominantOfSection
import Definitions.hex_90.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinorTwoByTwoTriangularProduct

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ZH GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.FlagPush
open Classical
set_option autoImplicit false
open GlobalTheory GlobalTheory.FlagPush GlobalTheory.FlagPush.LowMul
variable {K : Type} [Field K] {n : ℕ}
variable {ι : Type} {m : ι → ℕ} {τ : ι} {a b : Fin (m τ)}
namespace GlobalTheory.FlagPush.LowMul
theorem _root_.solution (hab : (b : ℕ) = a + 1) (σ : ι) : ∀ i j k : Fin (m σ),
    ((⟨σ, k⟩ : Root m) = ⟨τ, a⟩ ∧ (⟨σ, j⟩ : Root m) = ⟨τ, b⟩) → k ≤ i → i < j →
      ((⟨σ, i⟩ : Root m) = ⟨τ, a⟩ ∧ (⟨σ, j⟩ : Root m) = ⟨τ, b⟩) := by
  rintro i j k ⟨h1, h2⟩ hki hij
  obtain ⟨rfl, hk⟩ := Sigma.mk.inj_iff.1 h1
  obtain rfl := eq_of_heq hk
  obtain rfl := eq_of_heq (Sigma.mk.inj_iff.1 h2).2
  refine ⟨congrArg (Sigma.mk _) (Fin.ext ?_), rfl⟩
  rw [Fin.le_iff_val_le_val] at hki; rw [Fin.lt_iff_val_lt_val] at hij; omega
end GlobalTheory.FlagPush.LowMul
