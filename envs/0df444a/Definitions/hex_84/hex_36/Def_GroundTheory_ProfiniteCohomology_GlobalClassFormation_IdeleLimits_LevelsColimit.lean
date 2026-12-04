-- Prove2me | Definitions.hex_84.hex_36.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_LevelsColimit
-- name    : GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_LevelsColimit
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T00:36:46.08738+00:00
-- url     : https://prove2.me/theorems/84361ff3-15b4-5625-8b85-8cab89b828bd
-- title:
--   Levels Colimit
-- statement:
--   Definitions and structural lemmas for Levels Colimit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleLimits/LevelsColimit.lean

import Mathlib
import Definitions.hex_72.hex_1e.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_Levels
import Definitions.hex_85.hex_b9.Def_GroundTheory_ProfiniteCohomology_FilteredHomology
import Definitions.hex_f9.hex_c9.Def_GroundTheory_ProfiniteCohomology_Factor
import Definitions.hex_8b.hex_20.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_DegreeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.ProfCoh
open CategoryTheory NumberField IntermediateField GroundTheory.Global GroundTheory.Global.AdeleBaseChange
  FiniteSubfield IdeleLimit
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
variable (K : FiniteSubfield)
instance compactSpace_fixingSubgroup : CompactSpace K.1.fixingSubgroup :=
  isCompact_iff_compactSpace.1 K.1.fixingSubgroup_isClosed.isCompact
variable {K}
abbrev levelCochainsInfl (p : GLevel K) :
    cochainsComplex (ideleRep K.1 p.1.1) ⟶ cochainsComplex (limitRep K) :=
  cochainsMapAlong restrictHom continuous_restrictHom (levelMor K p.1)
abbrev levelCochainsMap {p q : GLevel K} (h : p ≤ q) :
    cochainsComplex (ideleRep K.1 p.1.1) ⟶ cochainsComplex (ideleRep K.1 q.1.1) :=
  haveI : Fact (p.1 ≤ q.1) := ⟨h⟩
  cochainsMapAlong (levelRestrict K p.1 q.1) continuous_levelRestrict (levelMap K p.1 q.1)
end
end GroundTheory.ProfCoh


