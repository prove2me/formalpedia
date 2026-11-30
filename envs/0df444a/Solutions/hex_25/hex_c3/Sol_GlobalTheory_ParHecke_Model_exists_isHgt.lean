-- Prove2me | solution 1 for GlobalTheory.ParHecke.Model.exists_isHgt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:41:39.542805+00:00
-- url     : https://prove2.me/submissions/0a5f9a2e-8306-4a75-8a22-e97672e55bb4

import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_b7.hex_62.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCompactParahoric
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_a6.hex_8c.Thm_GlobalTheory_GLDoubling_sphSection_io_biinv
import Theorems.hex_a0.hex_ae.Thm_GlobalTheory_GLDoubling_sphSection_torusElt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf



set_option autoImplicit false
noncomputable section
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition
open GlobalTheory GlobalTheory.ParHecke GlobalTheory.ParHecke.Model
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {A D D' : Type} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D] [Fintype D'] [DecidableEq D']
namespace GlobalTheory.ParHecke.Model
theorem _root_.solution {n : Type} [Fintype n] [DecidableEq n] {ϖ : kˣ} (hϖ : valuation k (ϖ : k) = uniformizer k) :
    ∃ H : GL n k → ℝ, IsHgt ϖ H := by
  refine ⟨fun g => (sphSection k n (1 - (Fintype.card n : ℂ) / 2) (io k n (g, 1))).re, fun κ hκ g => ⟨?_, ?_⟩, fun e => ?_⟩
  · have := sphSection_io_biinv (1 - (Fintype.card n : ℂ) / 2) g hκ (one_mem _)
    rw [mul_one] at this
    simp only [this]
  · have := sphSection_io_biinv (1 - (Fintype.card n : ℂ) / 2) g (one_mem _) hκ
    rw [one_mul] at this
    simp only [this]
  · simp only [sphSection_torusElt hϖ]
    have : -((Fintype.card n : ℂ) / 2 + (1 - (Fintype.card n : ℂ) / 2)) * ((∑ i, |e i| : ℤ) : ℂ) =
        ((-(sumAbs e) : ℤ) : ℂ) := by
      simp [sumAbs]
    rw [this, Complex.cpow_intCast, ← Complex.ofReal_natCast, ← Complex.ofReal_zpow, Complex.ofReal_re]
end GlobalTheory.ParHecke.Model
