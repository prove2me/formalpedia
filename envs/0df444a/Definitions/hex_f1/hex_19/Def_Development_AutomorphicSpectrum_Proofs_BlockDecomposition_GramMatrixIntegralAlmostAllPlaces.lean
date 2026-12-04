-- Prove2me | Definitions.hex_f1.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GramMatrixIntegralAlmostAllPlaces
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GramMatrixIntegralAlmostAllPlaces
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T15:33:25.994487+00:00
-- url     : https://prove2.me/theorems/f119d009-65d3-586c-a035-af758faf033f
-- title:
--   Gram Matrix Integral Almost All Places
-- statement:
--   Definitions and structural lemmas for Gram Matrix Integral Almost All Places, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GramMatrixIntegralAlmostAllPlaces.lean

import Mathlib
import Definitions.hex_52.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnitHermOfDet
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_d2.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SubQRMemIntegers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published.SiegelOneVector GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.SiegelND.Coef
open scoped TensorProduct ENNReal
noncomputable section
namespace GlobalTheory.CompanionTheory.SiegelND.Coef
open Formalism.L2.SG.LocVol Formalism.L2.SG.Pf.NcS.KfOrbPf Formalism.L2.SG.Pf.NcS.IntWittPf
end GlobalTheory.CompanionTheory.SiegelND.Coef


