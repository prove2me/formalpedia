-- Prove2me | Definitions.hex_02.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemStabOfInvCol
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemStabOfInvCol
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T09:33:11.144349+00:00
-- url     : https://prove2.me/theorems/02ccd0e8-eca3-5785-9a50-d5aa3fb8e1ee
-- title:
--   Mem Stab Of Inv Col
-- statement:
--   Definitions and structural lemmas for Mem Stab Of Inv Col, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemStabOfInvCol.lean

import Definitions.hex_e0.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_UnitTestFunctions_LiftUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Topology
open scoped NumberField.AdeleRing Nat
namespace GlobalTheory.CompanionTheory.RgEisSupp
open PositivityTheory.RgEis PositivityTheory.RgEis.TF
end GlobalTheory.CompanionTheory.RgEisSupp


