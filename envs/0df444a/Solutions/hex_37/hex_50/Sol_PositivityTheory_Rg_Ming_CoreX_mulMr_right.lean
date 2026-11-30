-- Prove2me | solution 1 for PositivityTheory.Rg.Ming.CoreX.mulMr_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:23:33.383894+00:00
-- url     : https://prove2.me/submissions/a541ed39-e65b-4f87-9495-b88b16f7aba0

import Definitions.hex_32.hex_e4.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_StepSt
import Definitions.hex_e9.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HermitianFormNormSqLeReMulReStatement
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_32.hex_f1.Def_Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_ValLeOneOfLc
import Theorems.hex_30.hex_d2.Thm_PositivityTheory_Rg_Ming_CoreX_sumJ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory PositivityTheory.Tls2.Ming3 GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL ValuativeRel
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Ming PositivityTheory.Rg.Ming.CoreX
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n r j : ℕ}
namespace PositivityTheory.Rg.Ming.CoreX
theorem _root_.solution (hjr : j ≤ r) (w c : k) (L : 𝓀[k] → 𝒪[k])
    (ρ : Fin j → {l : Fin r // j ≤ l.val} → 𝓀[k]) (x : Matrix (Fin n) (Fin r) k) (i : Fin n) (l : Fin r)
    (hl : j ≤ l.val) :
    (x * Mr j w c L ρ) i l =
      w * (∑ a : Fin j, x i (Fin.castLE hjr a) * ((c : k) * (L (ρ a ⟨l, hl⟩) : k)) + x i l) := by
  rw [Matrix.mul_apply]
  have e : ∀ l0 : Fin r, x i l0 * Mr j w c L ρ l0 l =
      w * (x i l0 * (if h2 : l0.val < j then (c : k) * (L (ρ ⟨l0.val, h2⟩ ⟨l, hl⟩) : k) else 0)) +
        w * (x i l0 * if l0 = l then 1 else 0) := by
    intro l0
    simp only [Mr, Matrix.of_apply, dif_neg (not_lt.2 hl)]
    ring
  rw [Finset.sum_congr rfl (fun l0 _ => e l0), Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← mul_add]
  congr 2
  · rw [sumJ hjr]
    · apply Finset.sum_congr rfl
      intro a _
      simp [a.isLt]
    · intro l0 hl0
      simp [not_lt.2 hl0]
  · simp
end PositivityTheory.Rg.Ming.CoreX
