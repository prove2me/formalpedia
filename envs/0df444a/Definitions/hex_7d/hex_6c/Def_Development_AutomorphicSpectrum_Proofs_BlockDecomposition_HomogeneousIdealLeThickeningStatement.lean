-- Prove2me | Definitions.hex_7d.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HomogeneousIdealLeThickeningStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HomogeneousIdealLeThickeningStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T02:49:50.677521+00:00
-- url     : https://prove2.me/theorems/7d6c28b3-7c33-5acb-a181-c6e854329017
-- title:
--   Homogeneous Ideal Le Thickening Statement
-- statement:
--   Definitions and structural lemmas for Homogeneous Ideal Le Thickening Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HomogeneousIdealLeThickeningStatement.lean

import Mathlib
import Definitions.hex_dc.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HomogeneousIdealLeThickening
import Mathlib
import Definitions.hex_ae.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VanIdealHomog
import Definitions.hex_c8.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemVanishingIdealIffKillsFormStatement
import Definitions.hex_0c.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartVanishingKillsFormMulPowStatement
import Definitions.hex_c3.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsPullbackOfKernelSupStatement
import Definitions.hex_7d.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningSectionHomogeneousFormStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Out MvPolynomial GlobalTheory.CompanionTheory.GE
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (PSpace)


