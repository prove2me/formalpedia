-- Prove2me | solution 2 for SingularityLab.MatrixODE.PlateauAverageNonneg.comp_affine
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T09:46:48.460769+00:00
-- url     : https://prove2.me/submissions/71d5f97b-27ed-4912-8c3d-ab7c0065f0c3

import Mathlib
import Definitions.hex_f9.hex_90.Def_SingularityLab_C2Context_MatrixODE_Riccati
import Definitions.hex_2e.hex_21.Def_SingularityLab_C2ProofContext_MatrixODE_Amplitude
import Definitions.hex_16.hex_7f.Def_SingularityLab_C2ProofContext_MatrixODE_Calculus
import Definitions.hex_71.hex_00.Def_SingularityLab_C2ProofContext_MatrixODE_IndexForm
import Definitions.hex_43.hex_1f.Def_SingularityLab_C2ProofContext_MatrixODE_PlateauAverage
import Definitions.hex_e1.hex_58.Def_SingularityLab_C2ProofContext_MatrixODE_Riccati
import Definitions.hex_3b.hex_8f.Def_SingularityLab_C2ProofContext_MatrixODE_TidalVanish
import Theorems.hex_77.hex_83.Thm_SingularityLab_MatrixODE_plateauQ_comp_affine

namespace SingularityLab
end SingularityLab
namespace SingularityLab.MatrixODE
end SingularityLab.MatrixODE
namespace SingularityLab.Scalar
end SingularityLab.Scalar
namespace SingularityLab.MatrixODE.HasMDerivAt
end SingularityLab.MatrixODE.HasMDerivAt
namespace SingularityLab.MatrixODE.HasVDerivAt
end SingularityLab.MatrixODE.HasVDerivAt

section




set_option linter.unusedSectionVars false

namespace SingularityLab.MatrixODE

open Matrix Finset Filter Topology Set MeasureTheory intervalIntegral

variable {d : ℕ}













/-- The averaged condition survives an affine change of parameter (one direction). -/
private theorem PlateauAverageNonneg.__p2m_sourceProof_a4c3b43f911868e4 {r : ℝ → ℝ} (hr : PlateauAverageNonneg r) {a : ℝ}
    (ha : a ≠ 0) (b : ℝ) : PlateauAverageNonneg fun s => a ^ 2 * r (a * s + b) := by
  intro s₀ ε hε
  have hpa : 0 < |a| := abs_pos.2 ha
  obtain ⟨R₀, hR₀1, hR₀⟩ := hr (a * s₀ + b) (ε / |a|) (div_pos hε hpa)
  refine ⟨max 1 (R₀ / |a|), le_max_left _ _, fun R hR => ?_⟩
  have hR' : R₀ ≤ |a| * R := by
    have := (le_max_right _ _).trans hR
    rw [div_le_iff₀ hpa] at this; linarith
  have h := hR₀ _ hR'
  rw [plateauQ_comp_affine r ha]
  have : |a| * (-(ε / |a|)) = -ε := by field_simp
  nlinarith















end SingularityLab.MatrixODE

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.MatrixODE.PlateauAverageNonneg.__p2m_sourceProof_a4c3b43f911868e4) := @SingularityLab.MatrixODE.PlateauAverageNonneg.__p2m_sourceProof_a4c3b43f911868e4
