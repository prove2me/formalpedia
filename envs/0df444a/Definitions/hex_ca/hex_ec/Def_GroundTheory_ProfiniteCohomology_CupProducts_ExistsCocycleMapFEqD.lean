-- Prove2me | Definitions.hex_ca.hex_ec.Def_GroundTheory_ProfiniteCohomology_CupProducts_ExistsCocycleMapFEqD
-- name    : GroundTheory_ProfiniteCohomology_CupProducts_ExistsCocycleMapFEqD
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-02T09:36:56.555314+00:00
-- url     : https://prove2.me/theorems/caecc115-7cf2-5a07-acfd-6282489c164b
-- title:
--   Exists Cocycle Map FEq D
-- statement:
--   Definitions and structural lemmas for Exists Cocycle Map FEq D, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CupProducts/ExistsCocycleMapFEqD.lean

import Mathlib
import Definitions.hex_04.hex_1f.Def_GroundTheory_ProfiniteCohomology_CupProducts
import Definitions.hex_00.hex_79.Def_GroundTheory_ProfiniteCohomology_CupProducts_Cocycles
import Definitions.hex_01.hex_80.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_LongExactSequence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory groupCohomology GroundTheory.GroupCoh
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
section Cochains
variable {A B : Rep.{u} k G} [IsDiscreteRep A] [IsDiscreteRep B]
end Cochains
section Connecting
variable {S : ShortComplex (Rep.{u} k G)} [IsDiscreteRep S.X₁] [IsDiscreteRep S.X₂]
  [IsDiscreteRep S.X₃]
end Connecting
section TensorRight
variable {S : ShortComplex (Rep.{u} k G)} [IsDiscreteRep S.X₁] [IsDiscreteRep S.X₂]
  [IsDiscreteRep S.X₃] (B : Rep.{u} k G) [IsDiscreteRep B]
instance isDiscreteRep_map_tensorRight_X₁ : IsDiscreteRep (S.map (tensorRight B)).X₁ :=
  isDiscreteRep_tensor S.X₁ B
instance isDiscreteRep_map_tensorRight_X₂ : IsDiscreteRep (S.map (tensorRight B)).X₂ :=
  isDiscreteRep_tensor S.X₂ B
instance isDiscreteRep_map_tensorRight_X₃ : IsDiscreteRep (S.map (tensorRight B)).X₃ :=
  isDiscreteRep_tensor S.X₃ B
variable {B}
end TensorRight
section TensorLeft
variable {S : ShortComplex (Rep.{u} k G)} [IsDiscreteRep S.X₁] [IsDiscreteRep S.X₂]
  [IsDiscreteRep S.X₃] (B : Rep.{u} k G) [IsDiscreteRep B]
instance isDiscreteRep_map_tensorLeft_X₁ : IsDiscreteRep (S.map (tensorLeft B)).X₁ :=
  isDiscreteRep_tensor B S.X₁
instance isDiscreteRep_map_tensorLeft_X₂ : IsDiscreteRep (S.map (tensorLeft B)).X₂ :=
  isDiscreteRep_tensor B S.X₂
instance isDiscreteRep_map_tensorLeft_X₃ : IsDiscreteRep (S.map (tensorLeft B)).X₃ :=
  isDiscreteRep_tensor B S.X₃
variable {B}
end TensorLeft
end GroundTheory.ProfCoh


