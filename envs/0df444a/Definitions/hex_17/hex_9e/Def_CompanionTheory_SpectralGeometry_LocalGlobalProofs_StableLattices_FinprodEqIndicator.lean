-- Prove2me | Definitions.hex_17.hex_9e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_FinprodEqIndicator
-- name    : CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_FinprodEqIndicator
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T14:57:26.000127+00:00
-- url     : https://prove2.me/theorems/179e0ea7-0ba9-58fc-bd02-974d2b162a27
-- title:
--   Finprod Eq Indicator
-- statement:
--   Definitions and structural lemmas for Finprod Eq Indicator, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/FinprodEqIndicator.lean

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_6d.hex_95.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteProductMultipliable
import Definitions.hex_1e.hex_10.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicTupleProjections
import Definitions.hex_bf.hex_90.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_UnitProductClosureProperties
import Definitions.hex_1c.hex_19.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_PureAdelicFunctionMeasurable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
namespace GlobalTheory.CompanionTheory.SW.EulerPos
end GlobalTheory.CompanionTheory.SW.EulerPos


