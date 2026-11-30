-- Prove2me | Definitions.hex_9e.hex_28.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_TraceFormula
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_TraceFormula
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-30T17:01:00.476246+00:00
-- url     : https://prove2.me/theorems/9e282ace-dcf5-5f74-a84e-21a6884324ec
-- title:
--   Trace Formula
-- statement:
--   Definitions and structural lemmas for Trace Formula, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/TraceFormula.lean

import Definitions.hex_d1.hex_71.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_Decomp
import Definitions.hex_a6.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Unitary
import Definitions.hex_0a.hex_87.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_TraceFormulaA
import Definitions.hex_6b.hex_fe.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_TraceFormulaM
import Theorems.hex_eb.hex_54.Thm_PI_WeylForKWork_DimensionInduction_Good_inner

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
namespace ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
open MeasureTheory
instance closGen_completeSpace {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} (E : Fin n → Fin n → Module.End ℂ D) (V : Submodule ℂ D) : CompleteSpace (closGen E V) := by
  unfold closGen; infer_instance
def formB {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Submodule ℂ H} (ε : Fin n → Bool)
    (f g : Fin n → D) : ℂ :=
  ∑ c, (if ε c then (1 : ℂ) else -1) * inner ℂ ((f c : D) : H) ((g c : D) : H)
section FormB
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Submodule ℂ H} {ε : Fin n → Bool}
end FormB
def closRep {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H))
    (S : Submodule ℂ H) [S.HasOrthogonalProjection] (g : Matrix (Fin n) (Fin n) ℂ) : S →L[ℂ] S :=
  S.orthogonalProjection ∘L σ g ∘L S.subtypeL
end ReciprocityTheory.ChartRestriction.DS


