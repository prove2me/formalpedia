-- Prove2me | Definitions.hex_03.hex_b5.Def_GroundTheory_GlobalFields_SplittingFromInequality
-- name    : GroundTheory_GlobalFields_SplittingFromInequality
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T05:15:49.422524+00:00
-- url     : https://prove2.me/theorems/03b53efe-1b91-502b-a666-353cf88dad4d
-- title:
--   Splitting From Inequality
-- statement:
--   Definitions and structural lemmas for Splitting From Inequality, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/SplittingFromInequality.lean

import Mathlib
import Definitions.hex_f3.hex_f9.Def_GroundTheory_GlobalFields_FirstInequalityStatement
import Definitions.hex_65.hex_77.Def_GroundTheory_GlobalFields_IdeleGroups_LocalNormsEverywhere
import Definitions.hex_31.hex_2c.Def_GroundTheory_GlobalFields_Adele_WeakApproxUnits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
namespace GroundTheory.Global
open IsDedekindDomain NumberField Filter Topology
open SemiLocal IdeleNorm
noncomputable section
section Approximation
variable {K : Type*} [Field K] [NumberField K] {L : Type*} [Field L] [NumberField L] [Algebra K L]
end Approximation
section Cyclic
universe u
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] [IsCyclic Gal(L/K)]
end Cyclic
end
end GroundTheory.Global


