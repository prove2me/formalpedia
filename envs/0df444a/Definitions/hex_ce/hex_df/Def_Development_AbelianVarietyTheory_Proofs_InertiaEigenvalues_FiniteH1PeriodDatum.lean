-- Prove2me | Definitions.hex_ce.hex_df.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteH1PeriodDatum
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteH1PeriodDatum
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T14:19:50.676042+00:00
-- url     : https://prove2.me/theorems/cedf1fe8-9838-5207-b11b-53c4e8163e6d
-- title:
--   Finite H1 Period Datum
-- statement:
--   Definitions and structural lemmas for Finite H1 Period Datum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteH1PeriodDatum.lean

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_53.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientOfCompleteNakayamaStatement
import Definitions.hex_71.hex_82.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FreeModuleAdicCompleteSeparatedStatement
import Definitions.hex_4d.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodCoefficientsExplicitSumsStatement
import Definitions.hex_78.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeCocyclesFinitelyGeneratedModPrimeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
namespace GlobalTheory.TateFiniteH1
end GlobalTheory.TateFiniteH1


