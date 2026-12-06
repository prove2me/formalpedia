-- Prove2me | Definitions.hex_8c.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeCosetSumCompactStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeCosetSumCompactStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-05T21:11:07.439589+00:00
-- url     : https://prove2.me/theorems/8ccb8305-6624-5fc4-a24a-b7787af3177d
-- title:
--   Hecke Coset Sum Compact Statement
-- statement:
--   Definitions and structural lemmas for Hecke Coset Sum Compact Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeckeCosetSumCompactStatement.lean

import Mathlib
import Definitions.hex_1f.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeCosetSumCompact
import Definitions.hex_d3.hex_b1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LeviOf
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT PositivityTheory.Rg.BcN.F2
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField


