-- Prove2me | solution 1 for UnitaryProducts.Prose.jrs_bound_of_distinct_band_count
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:40:55.643699+00:00
-- url     : https://prove2.me/submissions/8444a219-c71b-43fa-b5d8-ccd6aaab07bc

module
public import Definitions.hex_a7.hex_60.Def_UnitaryProducts_Paper_OneVariable
public import Definitions.hex_26.hex_5d.Def_UnitaryProducts_Approximation_JRSComparison
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
public import Theorems.hex_1a.hex_a2.Thm_UnitaryProducts_Prose_distinct_band_card_le
public import Theorems.hex_4c.hex_10.Thm_UnitaryProducts_Prose_jrsFunctional_mono_band_size

set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology ENNReal
open Set MeasureTheory Filter
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Prose
theorem _root_.solution {A W P Q : 𝕄} (hA : A.IsHermitian)
    (S : Finset (Fin d)) {T : ℝ} (hT : 0 < T) {u v g : ℝ → ℝ}
    (hu : ContinuousOn u (Icc 0 1)) (hv : ContinuousOn v (Icc 0 1))
    (hg : ContinuousOn g (Icc 0 1)) (hu0 : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ u s)
    (hv0 : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ v s) (hg0 : ∀ s ∈ Icc (0 : ℝ) 1, 0 < g s)
    (hJRS : ‖(1 - Q) * W * P‖ ≤ jrsFunctional (S.image hA.eigenvalues).card u v g / T) :
    ‖(1 - Q) * W * P‖ ≤ jrsFunctional S.card u v g / T := by
  classical
  exact hJRS.trans (div_le_div_of_nonneg_right (jrsFunctional_mono_band_size (Nat.cast_nonneg _)
    (by exact_mod_cast distinct_band_card_le hA S) hu hv hg hu0 hv0 hg0) hT.le)
end UnitaryProducts.Prose
