-- Prove2me | Definitions.hex_a4.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicDiscriminantDualBasisBoundStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicDiscriminantDualBasisBoundStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T10:00:43.457621+00:00
-- url     : https://prove2.me/theorems/a4f15236-5d4a-532e-b9b3-d5e0230375d6
-- title:
--   Padic Discriminant Dual Basis Bound Statement
-- statement:
--   Definitions and structural lemmas for Padic Discriminant Dual Basis Bound Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PadicDiscriminantDualBasisBoundStatement.lean

import Mathlib
import Definitions.hex_14.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicDiscriminantDualBasisBound
import Mathlib
import Definitions.hex_eb.hex_26.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLatBasisHtLatIffSpanEq
import Definitions.hex_1a.hex_80.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IdemEvalAndDualDiffIff
import Definitions.hex_59.hex_90.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ValuesOfDiscrFormula
import Definitions.hex_69.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_DiscriminantEstimates_DiscriminantTheorems_TBIdemDen
import Definitions.hex_7c.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_PadicValNatAbsNormEqZero
import Theorems.hex_d5.hex_1f.Thm_GlobalTheory_PadicComplexHost_isAdicComplete

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.EigenSplit GlobalTheory.Frames GlobalTheory.AllWt GlobalTheory.CompHt
attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] algPadicInt algPadicField towerPadic factPadic GlobalTheory.PadicComplexHost.isAdicComplete
open Classical


