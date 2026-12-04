-- Prove2me | Definitions.hex_07.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemUnipBOfMemUnipotent
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemUnipBOfMemUnipotent
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T10:04:02.516004+00:00
-- url     : https://prove2.me/theorems/076446b4-5f94-5bca-923e-d3129c869a30
-- title:
--   Mem Unip BOf Mem Unipotent
-- statement:
--   Definitions and structural lemmas for Mem Unip BOf Mem Unipotent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemUnipBOfMemUnipotent.lean

import Mathlib
import Definitions.hex_32.hex_4d.Def_P2M_Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_lift_levelP_alt__5bbeee27cb21a42c
import Definitions.hex_99.hex_b9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsGenericIffIsGenericFor_8a4406ca3ef79c9c
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep GroundTheory.Automorphic Matrix
open scoped ValuativeRel
open PositivityTheory.JacquetShalikaLocal
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace GlobalTheory.CompanionTheory.JSBound
section Local
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
end Local
end GlobalTheory.CompanionTheory.JSBound


