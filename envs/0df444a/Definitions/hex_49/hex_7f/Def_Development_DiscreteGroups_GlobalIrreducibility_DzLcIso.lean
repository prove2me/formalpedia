-- Prove2me | Definitions.hex_49.hex_7f.Def_Development_DiscreteGroups_GlobalIrreducibility_DzLcIso
-- name    : Development_DiscreteGroups_GlobalIrreducibility_DzLcIso
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T04:22:35.296472+00:00
-- url     : https://prove2.me/theorems/497fa665-9e3e-590a-8dca-92363a440c6c
-- title:
--   Dz Lc Iso
-- statement:
--   Definitions and structural lemmas for Dz Lc Iso, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzLcIso.lean

import Mathlib
import Definitions.hex_5e.hex_ed.Def_GroundTheory_AutomorphicForms_Iwasawa
import Definitions.hex_8d.hex_85.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCharLab
import Definitions.hex_39.hex_12.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_BlockTriangularOfSubOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory.Automorphic
namespace DiscreteGroups.sglob.DzLc
variable {g : ℕ} [Fact g.Prime] {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]
end DiscreteGroups.sglob.DzLc


