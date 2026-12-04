-- Prove2me | Definitions.hex_7d.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModuliLawsCoefficientFieldChange
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModuliLawsCoefficientFieldChange
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T04:44:10.430245+00:00
-- url     : https://prove2.me/theorems/7d286103-8d41-521f-8129-a3c23df9564b
-- title:
--   Moduli Laws Coefficient Field Change
-- statement:
--   Definitions and structural lemmas for Moduli Laws Coefficient Field Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModuliLawsCoefficientFieldChange.lean

import Mathlib
import Definitions.hex_2c.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CongModRefl
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_d6.hex_41.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsEmbExt
import Definitions.hex_79.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldingFrameDeltaChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.L2.Theta Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.AllWt GlobalTheory.LevGeo GlobalTheory.LevPull GlobalTheory.FieldBC
open scoped ENNReal
noncomputable section
namespace GlobalTheory.LawsFieldChange
section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c c' : Coeff l} (hle : c.F ≤ c'.F)
variable {r : ℕ} (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r)
end
end GlobalTheory.LawsFieldChange


