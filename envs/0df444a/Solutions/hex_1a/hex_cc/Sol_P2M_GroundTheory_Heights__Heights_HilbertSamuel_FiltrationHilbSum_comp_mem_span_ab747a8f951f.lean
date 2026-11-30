-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_FiltrationHilbSum_comp_mem_span_ab747a8f951f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-25T03:55:29.151518+00:00
-- url     : https://prove2.me/submissions/607cf37b-d6e5-4c30-855e-ebd3b6d8045b

import Mathlib
import Definitions.hex_08.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFiltrationHilbSum
import Definitions.hex_26.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PFiltrationStepHilb
import Definitions.hex_fd.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PGradedPieceQuot
import Definitions.hex_e3.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PFiltrationHilbSum
import Theorems.hex_3d.hex_13.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FiltrationHilbSum_comp_smul_f065e44fd581

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR
noncomputable section
universe u v
open GroundTheory.Heights₂.Heights.HilbertSamuel.FiltrationHilbSum
variable {F : Type u} [Field F] {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type}
  {M : Type v} [AddCommGroup M] [Module (MRing ι F) M] [Module F M]
  [IsScalarTower F (MRing ι F) M] {piece : (K → ℤ) → Submodule F M}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.FiltrationHilbSum
theorem _root_.solution (hM : IsMultigrading ι M piece) [DirectSum.Decomposition piece]
    {c : K → ℤ} {x : M} (hx : x ∈ piece c) {y : M}
    (hy : y ∈ Submodule.span (MRing ι F) {x}) (m : K → ℤ) :
    comp (piece := piece) m y ∈ Submodule.span (MRing ι F) {x} := by
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hy
  rw [comp_smul hM hx]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x)
end GroundTheory.Heights₂.Heights.HilbertSamuel.FiltrationHilbSum
