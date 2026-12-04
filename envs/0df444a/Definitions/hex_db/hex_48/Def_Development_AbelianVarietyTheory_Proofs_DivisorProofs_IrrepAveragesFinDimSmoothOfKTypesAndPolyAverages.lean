-- Prove2me | Definitions.hex_db.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrrepAveragesFinDimSmoothOfKTypesAndPolyAverages
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrrepAveragesFinDimSmoothOfKTypesAndPolyAverages
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T02:11:49.339779+00:00
-- url     : https://prove2.me/theorems/db48110b-ddbf-5144-8433-ebeb277a1ccd
-- title:
--   Irrep Averages Fin Dim Smooth Of KTypes And Poly Averages
-- statement:
--   Definitions and structural lemmas for Irrep Averages Fin Dim Smooth Of KTypes And Poly Averages, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrrepAveragesFinDimSmoothOfKTypesAndPolyAverages.lean

import Mathlib
import Definitions.hex_1d.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinDimStableIsSumOfKTypes
import Definitions.hex_a4.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolyAveragesFiniteWeightStableSubspace
import Definitions.hex_63.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumEquiv
import Definitions.hex_2c.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_VdmSplit
import Definitions.hex_4a.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdmissibleSubTop
import Definitions.hex_1e.hex_60.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_SubquotientNontrivial
import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ReciprocityTheory.ChartRestriction.DS
namespace GlobalTheory.PsCo.PcEF
open GlobalTheory.PsCo.PcEG
variable {n : ℕ}
def typesIn (ε : Fin n → Bool) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (σ : GlobalTheory.PsCo.Pc1.Mat n → (H →L[ℂ] H)) (A : Set (Fin n → ℝ)) : Submodule ℂ H :=
  ⨆ μ : A, (sSup {S : Submodule ℂ H | S ≤ ⊤ ∧ Formalism.MainNotions.S.IsKTypeOf ε σ μ S} : Submodule ℂ H)
end GlobalTheory.PsCo.PcEF
namespace GlobalTheory.PsCo.PcEF
open GlobalTheory.PsCo.PcEG
end GlobalTheory.PsCo.PcEF


