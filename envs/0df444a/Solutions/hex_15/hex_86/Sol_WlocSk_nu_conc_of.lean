-- Prove2me | solution 1 for WlocSk.nu_conc_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:48:16.734134+00:00
-- url     : https://prove2.me/submissions/c9d94ef4-c965-4702-9521-11d2e7d86196

import Definitions.hex_1f.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_WavePacketL1L2
import Definitions.hex_72.hex_cc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_Unfold
import Theorems.hex_7c.hex_0d.Thm_WlocSk_nu_conc
import Theorems.hex_8f.hex_6f.Thm_WlocSk_S_sub_G

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Formalism.L2.SG.SplitPrimeNormLemmas
open scoped ENNReal
open WlocSk
variable {k r : ℕ} {z : Fin (2 * r + k + 1) → ℂ} {c : Fin r → ℂ} {u : Fin k → ℝ} {v : Fin (k - 1) → ℝ}
  {b : Fin (2 * r + 2) → ℝ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {σ : Mat k r → (H →L[ℂ] H)} {Vp : Type} [NormedAddCommGroup Vp] [InnerProductSpace ℂ Vp]
  [FiniteDimensional ℂ Vp] {π : Mat k r → (Vp →L[ℂ] Vp)} {w : H}
  {μG μS ν μW μN : Measure (Formalism.QuantumDeterminants.Mt k r)}
namespace WlocSk
theorem _root_.solution (hSG : SGrp) (hyp : Hyp k r z c u v b σ π w μG μS ν μW μN) :
    ν {x | Matrix.of x ∉ Gr k r} = 0 := by
  have hS := S_sub_G hSG hyp
  obtain ⟨-, -, -, -, hG, hSm, hQ, -⟩ := hyp
  exact nu_conc hQ hG.2.2.1 hSm.2.1 hSm.2.2.1 hS
end WlocSk
