-- Prove2me | Definitions.hex_29.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RationalRowSeries
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RationalRowSeries
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T16:43:36.548904+00:00
-- url     : https://prove2.me/theorems/291ce9b2-a0c9-5faa-87d0-66d7be48d474
-- title:
--   Rational Row Series
-- statement:
--   Definitions and structural lemmas for Rational Row Series, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RationalRowSeries.lean

import Mathlib
import Definitions.hex_9a.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FockOfApply
import Definitions.hex_54.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AuxiliaryPrimeNeTypePrime
import Definitions.hex_09.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistOfCuspParams
import Definitions.hex_d7.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaSeriesRationalityAndCoefficientBoundStatement
import Definitions.hex_ef.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesCharacterInverseStatement
import Definitions.hex_e5.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRationalHeckeOperatorsAdelicReading
import Definitions.hex_83.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SXdAll
import Definitions.hex_3a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StandardLatticesDiagonal
import Definitions.hex_9b.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EventuallyDefiniteSpacesStandardAndLarge
import Definitions.hex_99.hex_61.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_RamDiscr
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
namespace GlobalTheory.PlaceRead.SeriesAtState
end GlobalTheory.PlaceRead.SeriesAtState


