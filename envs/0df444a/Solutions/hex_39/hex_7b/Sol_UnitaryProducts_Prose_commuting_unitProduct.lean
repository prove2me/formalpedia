-- Prove2me | solution 1 for UnitaryProducts.Prose.commuting_unitProduct
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:30:22.342479+00:00
-- url     : https://prove2.me/submissions/2de098d7-cc87-4c1e-981f-1471723a2dcc

module
public import Definitions.hex_6f.hex_41.Def_UnitaryProducts_Prose_SharpnessExpansion
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Definitions.hex_52.hex_c1.Def_UnitaryProducts_Prose_UnifiedQuadrature
public import Theorems.hex_ff.hex_15.Thm_UnitaryProducts_Prose_commuting_pieceProduct

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Real Set Matrix Filter MeasureTheory NormedSpace
open UnitaryProducts UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Prose
theorem _root_.solution {H : ℝ → 𝕄} {T : ℕ} (hT : 0 < T)
    (hc : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, Commute (H s) (H t)) :
    (unitProduct H T).1 = evol (∑ j ∈ Finset.range T, H (j / T)) 1 := by
  have hsample (j : ℕ) (hj : j ≤ T) : (j : ℝ) / T ∈ Icc (0 : ℝ) 1 := by
    refine ⟨by positivity, (div_le_one (Nat.cast_pos.mpr hT)).mpr ?_⟩
    exact_mod_cast hj
  exact commuting_pieceProduct _ T fun j hj k hk ↦
    hc _ (hsample j hj.le) _ (hsample k hk.le)
end UnitaryProducts.Prose
