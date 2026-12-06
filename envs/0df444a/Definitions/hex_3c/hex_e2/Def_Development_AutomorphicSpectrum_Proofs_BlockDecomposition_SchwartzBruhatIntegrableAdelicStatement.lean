-- Prove2me | Definitions.hex_3c.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzBruhatIntegrableAdelicStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzBruhatIntegrableAdelicStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T00:55:27.692195+00:00
-- url     : https://prove2.me/theorems/3ce23733-9feb-53bc-8e9e-8b0c2eaad97a
-- title:
--   Schwartz Bruhat Integrable Adelic Statement
-- statement:
--   Definitions and structural lemmas for Schwartz Bruhat Integrable Adelic Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SchwartzBruhatIntegrableAdelicStatement.lean

import Mathlib
import Definitions.hex_ec.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzBruhatIntegrableAdelic
import Mathlib
import Definitions.hex_52.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnitHermOfDet
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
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


