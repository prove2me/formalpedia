-- Prove2me | solution 1 for MassDataLevelSSteps.localLattice_le_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:55:40.008109+00:00
-- url     : https://prove2.me/submissions/720d1228-432f-412d-97e0-445180dadd79

import Mathlib
import Definitions.hex_dd.hex_0b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_LeviInt
import Definitions.hex_8c.hex_c5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_StabilizerPreservesComplement
import Theorems.hex_05.hex_73.Thm_MassDataLevelSSteps_rational_vector_mem_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataLevelSSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E} (v : HeightOneSpectrum (𝓞 F))
namespace MassDataLevelSSteps
theorem _root_.solution {r : ℕ} (Y : Fin r → Fin n → E) (A : Set (Fin n → E))
    (hA : ∀ x ∈ A, x ∈ Submodule.span E (Set.range Y)) :
    latLoc (E := E) v A ≤ (spanR (F := F) (Fv F v) Y Set.univ).restrictScalars (v.adicCompletionIntegers F) := by
  unfold latLoc
  rw [Submodule.span_le]
  rintro _ ⟨x, hx, rfl⟩
  exact rational_vector_mem_span (F := F) Y x (hA x hx)
end MassDataLevelSSteps
