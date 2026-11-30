-- Prove2me | Definitions.hex_b3.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TemperedOfRankOneUnitary
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_TemperedOfRankOneUnitary
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T13:26:37.114108+00:00
-- url     : https://prove2.me/theorems/b38a3d0e-3dea-5d58-9975-a9267a5cb61e
-- title:
--   Tempered Of Rank One Unitary
-- statement:
--   Definitions and structural lemmas for Tempered Of Rank One Unitary, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TemperedOfRankOneUnitary.lean

import Mathlib
import Definitions.hex_6a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsobaricDiscreteSelfDualStrongMultiplicityOne
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RankOneUnitary
import Definitions.hex_ec.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TemperedOfLpDimLeOneOfUnitEigenvaluesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
namespace GlobalTheory.RowTie
open GlobalTheory.WeilDeligne
end GlobalTheory.RowTie


