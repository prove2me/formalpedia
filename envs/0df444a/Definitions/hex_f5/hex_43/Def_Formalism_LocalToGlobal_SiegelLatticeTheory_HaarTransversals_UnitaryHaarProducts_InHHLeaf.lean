-- Prove2me | Definitions.hex_f5.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHLeaf
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHLeaf
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T07:55:30.07432+00:00
-- url     : https://prove2.me/theorems/f5432e49-2d50-5b32-93da-eaff121c95bb
-- title:
--   In HHLeaf
-- statement:
--   Definitions and structural lemmas for In HHLeaf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/InHHLeaf.lean

import Mathlib
import Definitions.hex_5f.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHCut
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.PoincareInHH.Cut
namespace Formalism.L2.SG.Pf
variable {D : D7} (X : HidaSetting D)
namespace InHHLeaf
open MeasureTheory Set Formalism.MainNotions.LeviCoordinates
open scoped ENNReal InnerProductSpace
variable {G H : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  {μ : Measure G} [SigmaFinite μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
  {Γ : Subgroup G} [Countable Γ] {D : Set G} [MeasurableSpace H] {ν : Measure H} [SigmaFinite ν]
end InHHLeaf
namespace InHHLeaf
open MeasureTheory Set Formalism.MainNotions.LeviCoordinates
open scoped ENNReal InnerProductSpace
variable {G H : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  {μ : Measure G} [SigmaFinite μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
  {Γ : Subgroup G} [Countable Γ] {D : Set G} [MeasurableSpace H] {ν : Measure H} [SigmaFinite ν]
end InHHLeaf
section Fix
open MeasureTheory Formalism.MainNotions.LeviCoordinates
variable {D : D7} (X : HidaSetting D)
end Fix
namespace InHHLeaf
open MeasureTheory Set Formalism.MainNotions.LeviCoordinates
open scoped ENNReal Pointwise
section Unfold
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  {μ : Measure G} [SigmaFinite μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
  {Γ : Subgroup G} [Countable Γ] {D : Set G}
end Unfold
end InHHLeaf
namespace InHHLeaf
open MeasureTheory Set Formalism.MainNotions.LeviCoordinates
open scoped ENNReal Pointwise
section Unfold2
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  {μ : Measure G} [SigmaFinite μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
  {Γ : Subgroup G} [Countable Γ] {D : Set G}
end Unfold2
end InHHLeaf
section PserRphSec
open MeasureTheory Formalism.MainNotions.LeviCoordinates
open scoped ENNReal
variable {D : D7} (X : HidaSetting D)
end PserRphSec
end Formalism.L2.SG.Pf


