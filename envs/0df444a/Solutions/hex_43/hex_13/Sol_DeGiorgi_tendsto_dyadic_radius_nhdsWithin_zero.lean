-- Prove2me | solution 1 for DeGiorgi.tendsto_dyadic_radius_nhdsWithin_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:27:30.765857+00:00
-- url     : https://prove2.me/submissions/bab305e4-fa88-49a8-9069-1a6215cc3b34

import Definitions.hex_08.hex_57.Def_DeGiorgi_Oscillation_BMO
import Definitions.hex_93.hex_46.Def_DeGiorgi_Oscillation_Campanato

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace DeGiorgi
theorem _root_.solution {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun n : ℕ => ρ / (2 : ℝ) ^ n) atTop (𝓝[>] 0) := by
  refine (tendsto_nhdsWithin_iff).2 ?_
  refine ⟨?_, Eventually.of_forall ?_⟩
  · have hpow :
        Tendsto (fun n : ℕ => ((1 / 2 : ℝ) ^ n)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [div_eq_mul_inv, one_div, inv_pow, mul_assoc, mul_left_comm, mul_comm] using
      hpow.const_mul ρ
  · intro n
    show ρ / (2 : ℝ) ^ n ∈ Set.Ioi (0 : ℝ)
    simpa [Set.mem_Ioi] using (show 0 < ρ / (2 : ℝ) ^ n by positivity)
end DeGiorgi
