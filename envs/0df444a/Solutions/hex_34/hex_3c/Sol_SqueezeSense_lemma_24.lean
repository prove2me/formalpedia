-- Prove2me | solution 1 for SqueezeSense.lemma_24
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-11T22:18:54.989544+00:00
-- url     : https://prove2.me/submissions/74a17f17-14a2-4fc9-9e64-1b6be21d6b86
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_f5.hex_b8.Def_SqueezeSense_Basic
import Definitions.hex_13.hex_d4.Def_SqueezeSense_Signal
import Definitions.hex_b0.hex_c0.Def_SqueezeSense_GaussProtocol
import Definitions.hex_9e.hex_c9.Def_SqueezeSense_Simplified
import Definitions.hex_28.hex_97.Def_SqueezeSense_Meas
import Theorems.hex_d0.hex_4f.Thm_SqueezeSense_lemma_24_meas

/-!
# The platform's `lemma_24`, recovered from its measurable form

`lemma_24_meas` concludes `F.Valid S ⌈S/T⌉₊ 0`, `FTree.Meas (vz z) F`, the pointwise density
identity, and the Fubini–Tonelli exchange.  The platform's `lemma_24` asks only for the first and
the third of these, so it is the forgetful image of `lemma_24_meas`: dropping the two extra
conjuncts proves it outright.
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace SqueezeSense

/-- `lemma_24` (the original platform statement), derived from `lemma_24_meas`. -/
theorem lemma_24_solution (T : ℕ) (hT : 1 ≤ T) (z : ℝ) (hz : 1 ≤ z) {α : Type} (S : ℝ) (G : GTree α)
    (hG : IsGaussProtocol z S stepSig G) :
    ∃ F : FTree T α, F.Valid S ⌈S / T⌉₊ 0 ∧
      ∀ (m : ℕ → ℝ) (g : α → ENNReal),
        fInt (fun l => ENNReal.ofReal (F.dens (vz z) m 0 l) * F.ansVal g l) =
          G.acc (stepSig m) g 0 := by
  obtain ⟨F, hValid, _hMeas, hId, _hSwap⟩ := lemma_24_meas T hT z hz (α := α) S G hG
  exact ⟨F, hValid, hId⟩

end SqueezeSense

open SqueezeSense in
/-- The platform statement `SqueezeSense.lemma_24`, proved from `SqueezeSense.lemma_24_meas`. -/
theorem solution (T : ℕ) (hT : 1 ≤ T) (z : ℝ) (hz : 1 ≤ z) {α : Type} (S : ℝ) (G : GTree α)
    (hG : IsGaussProtocol z S stepSig G) :
    ∃ F : FTree T α, F.Valid S ⌈S / T⌉₊ 0 ∧
      ∀ (m : ℕ → ℝ) (g : α → ENNReal),
        fInt (fun l => ENNReal.ofReal (F.dens (vz z) m 0 l) * F.ansVal g l) =
          G.acc (stepSig m) g 0 :=
  lemma_24_solution T hT z hz S G hG
