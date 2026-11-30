-- Prove2me | solution 1 for GlobalTheory.Ex.RecPeriods.root_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T04:12:32.511049+00:00
-- url     : https://prove2.me/submissions/63f97816-d44c-44cb-b5f3-ac8719bac71a

import Mathlib
import Definitions.hex_91.hex_67.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_NotAllMatchRankZero
import Definitions.hex_13.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MulqLawsStatement
import Definitions.hex_22.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationDataTorsionStructureAlgClosed
import Definitions.hex_f6.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsoOnG
import Theorems.hex_86.hex_e6.Thm_GlobalTheory_Ex_RecPeriods_uth_prop

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Ex
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.RecPeriods
variable {C : Type} [NormedField C] {N N' : NumD C} {n : ℕ} (μ : Match N N' n)
namespace GlobalTheory.Ex.RecPeriods
theorem _root_.solution [IsAlgClosed C] (hn : Odd n) (hN : ∀ b : N.A, ∃ γ : N.Gt, γ.b = b) {g' : ℕ} (ht : N'.Tors n g')
    {e : N.X ≃+ N'.X} (hB : μ.B e) (hT : μ.Term e) {I : NumB.Iso N.toNumB N'.toNumB} (hI : μ.OnB I) (j : ℕ) (hj : 1 ≤ j)
    (p₁ : N.QT (n ^ j)) (p₁' : N'.QT (n ^ j)) (h₁ : μ.r _ p₁ p₁') (he : p₁'.1.1.toAdd = e p₁.1.1.toAdd) :
    p₁'.1.2.b = I.φ p₁.1.2.b := by
  refine ht.sep j hj _ _ (μ.c₀ * (N.ψ p₁.1.1.toAdd * mulq N.θ N.σ (n ^ j) p₁.1.2.b : Cˣ) /
    (N'.ψ (e p₁.1.1.toAdd) * mulq N'.θ N'.σ (n ^ j) p₁'.1.2.b * (I.lam * I.h p₁.1.2.b ^ (n ^ j) ^ 2) : Cˣ))
    (div_ne_zero (mul_ne_zero μ.c₀_ne (Units.ne_zero _)) (Units.ne_zero _)) fun b' hb' => ?_
  obtain ⟨b, rfl⟩ := I.φ.surjective b'
  rw [← map_pow, map_eq_one_iff _ I.φ.injective] at hb'
  rw [div_mul_eq_mul_div, eq_div_iff (Units.ne_zero _), ← uth_prop μ hn hN hB hT hI j p₁ p₁' h₁ he b hb', mul_comm]
end GlobalTheory.Ex.RecPeriods
