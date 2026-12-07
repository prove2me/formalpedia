-- Prove2me | Definitions.hex_a2.hex_2b.Def_GroundTheory_GlobalFields_Artin_AbelianHecke
-- name    : GroundTheory_GlobalFields_Artin_AbelianHecke
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T07:53:50.777959+00:00
-- url     : https://prove2.me/theorems/a22b46a0-69c1-521f-a386-f103b5985588
-- title:
--   Abelian Hecke
-- statement:
--   Definitions and structural lemmas for Abelian Hecke, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/AbelianHecke.lean

import Mathlib
import Definitions.hex_68.hex_66.Def_GroundTheory_GlobalFields_Artin_Brauer
import Definitions.hex_e5.hex_85.Def_GroundTheory_GlobalFields_Artin_OneDimExistence
import Definitions.hex_5d.hex_19.Def_GroundTheory_GlobalFields_TateThesis_FiniteOrderParams
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open IsDedekindDomain NumberField IntermediateField Filter Topology Set Complex
namespace GroundTheory.Global
open GroundTheory.LocalField
section Group
variable {G : Type*} [Group G] [Fintype G]
end Group
namespace HeckeCharacter
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
end HeckeCharacter
section Hecke
universe u
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]
end Hecke
end GroundTheory.Global


