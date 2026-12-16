-- Prove2me | Definitions.hex_83.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GlueIntegralDecompositionsOverRationalPrime
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GlueIntegralDecompositionsOverRationalPrime
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:01:59.803627+00:00
-- url     : https://prove2.me/theorems/835cc768-dd7a-58c2-a352-e05ebdaf94a1
-- title:
--   Glue Integral Decompositions Over Rational Prime
-- statement:
--   Definitions and structural lemmas for Glue Integral Decompositions Over Rational Prime, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GlueIntegralDecompositionsOverRationalPrime.lean

import Mathlib
import Definitions.hex_17.hex_4f.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_TwistSeries
import Definitions.hex_3c.hex_30.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_RationalRayLevels
import Definitions.hex_22.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPartitionOneIntegralAtPlaces
import Definitions.hex_00.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUnitScalarSmulCoreIntegralAdelicFormPlacesStatement
import Definitions.hex_0f.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelFormCompatBaseEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped TensorProduct
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj GlobalTheory.CoverRead
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.DescGlue
open GlobalTheory.IndefiniteRowSideFullHecke.TwistSeries
end GlobalTheory.DescGlue


