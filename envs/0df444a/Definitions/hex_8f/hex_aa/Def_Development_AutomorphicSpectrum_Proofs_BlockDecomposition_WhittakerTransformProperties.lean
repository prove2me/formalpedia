-- Prove2me | Definitions.hex_8f.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerTransformProperties
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerTransformProperties
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T16:16:23.524499+00:00
-- url     : https://prove2.me/theorems/8faaac8e-8412-5c31-9de6-0f947a5c5a8a
-- title:
--   Whittaker Transform Properties
-- statement:
--   Definitions and structural lemmas for Whittaker Transform Properties, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerTransformProperties.lean

import Mathlib
import Definitions.hex_77.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CstD
import Definitions.hex_75.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TransposeInverseLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open Ad3.R (G2 Jd md Dt KA Set0 Coord LInv pt dia2 pri)
open GlobalTheory.CompanionTheory.UnfoldingAlt
open scoped NumberField.AdeleRing ENNReal
namespace GlobalTheory.CompanionTheory.UnfoldingAlt.TrBasic
end GlobalTheory.CompanionTheory.UnfoldingAlt.TrBasic
end


