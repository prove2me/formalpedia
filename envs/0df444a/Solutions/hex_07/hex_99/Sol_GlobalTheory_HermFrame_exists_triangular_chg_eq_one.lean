-- Prove2me | solution 1 for GlobalTheory.HermFrame.exists_triangular_chg_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:24:57.594178+00:00
-- url     : https://prove2.me/submissions/7b3b3f61-b76b-4628-aafb-bbd79756f673

import Mathlib
import Definitions.hex_a5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqOfNonneg
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_9b.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChgFromBlocksEqOne
import Theorems.hex_24.hex_50.Thm_GlobalTheory_HermFrame_exists_chg_eq_one
import Theorems.hex_ca.hex_42.Thm_GlobalTheory_HermFrame_exists_chg_fromBlocks_eq_one
import Theorems.hex_10.hex_b7.Thm_GlobalTheory_HermFrame_posDef_quotGram


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.CurveDens GlobalTheory.Cartier
open scoped ComplexOrder
open GlobalTheory GlobalTheory.HermFrame
open Matrix
variable {m l n : Type} [Fintype m] [Fintype l] [Fintype n] [DecidableEq m] [DecidableEq l]
  [DecidableEq n]
namespace GlobalTheory.HermFrame
theorem _root_.solution {H : Matrix (m ⊕ (l ⊕ n)) (m ⊕ (l ⊕ n)) ℂ} (hH : H.PosDef) :
    ∃ (A₁ : Matrix m m ℂ) (B : Matrix m (l ⊕ n) ℂ) (A₂ : Matrix l l ℂ) (C : Matrix l n ℂ)
      (A₃ : Matrix n n ℂ), IsUnit A₁.det ∧ IsUnit A₂.det ∧ IsUnit A₃.det ∧
        chg (fromBlocks A₁ B 0 (fromBlocks A₂ C 0 A₃)) H = 1 := by
  have hQ := posDef_quotGram hH
  obtain ⟨A₃, h₃, e₃⟩ := exists_chg_eq_one (posDef_quotGram hQ)
  obtain ⟨A₂, C, h₂, e₂⟩ := exists_chg_fromBlocks_eq_one hQ e₃
  obtain ⟨A₁, B, h₁, e₁⟩ := exists_chg_fromBlocks_eq_one hH e₂
  exact ⟨A₁, B, A₂, C, A₃, h₁, h₂, h₃, e₁⟩
end GlobalTheory.HermFrame
