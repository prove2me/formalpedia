-- Prove2me | Definitions.hex_b7.hex_33.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Devissage
-- name    : GroundTheory_ProfiniteCohomology_PoincareDuality_Devissage
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T16:01:27.365402+00:00
-- url     : https://prove2.me/theorems/b73328f8-8797-5204-ac93-3e4680c556f3
-- title:
--   Devissage
-- statement:
--   Definitions and structural lemmas for Devissage, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincareDuality/Devissage.lean

import Mathlib
import Definitions.hex_ec.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Torsion
import Definitions.hex_87.hex_ec.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_TensorHomZmodDualIsoZmodMulPairing
import Definitions.hex_55.hex_7f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Induced
import Definitions.hex_6e.hex_a4.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_CupPairingEvalPairingCohomologyMap
import Definitions.hex_81.hex_e4.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_DeltaPairing
import Definitions.hex_01.hex_e5.Def_GroundTheory_ProfiniteCohomology_Characters
import Definitions.hex_f2.hex_58.Def_GroundTheory_ProfiniteCohomology_CupProducts_Graded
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
open CategoryTheory MonoidalCategory Limits
universe u
attribute [local instance 2000] Rep.hV2
section Helpers
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
end Helpers
section Naturality
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {D : Rep.{u} (ULift.{u} ℤ) G} [IsDiscreteRep D] {n : ℕ} {t : cohomology D 2 →+ ZMod n}
end Naturality
section Core
variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
structure GroupDualityHypotheses (n : ℕ) (D : Rep.{u} (ULift.{u} ℤ) Γ) [IsDiscreteRep D]
    (t : cohomology D 2 →+ ZMod n) : Prop where
  nonempty_addEquiv : Nonempty (D ≃+ ZMod n)
  finite_two : ∀ (M : Rep.{u} (ULift.{u} ℤ) Γ) [IsDiscreteRep M] [Finite M],
    (∀ m : M, n • m = 0) → Finite (cohomology M 2)
  subsingleton_three : ∀ (M : Rep.{u} (ULift.{u} ℤ) Γ) [IsDiscreteRep M] [Finite M],
    (∀ m : M, n • m = 0) → Subsingleton (cohomology M 3)
  bijective_cores : ∀ W : OpenSubgroup Γ,
    Function.Bijective (t.comp (cohomologyCores W D 2).hom.toAddMonoidHom)
  isPerfectPairing : ∀ W : OpenSubgroup Γ,
    IsPerfectPairing
      (bilinAddHom (cupPairing (zmodMulPairing n (Rep.res (W : Subgroup Γ).subtype D)
        (nsmul_eq_zero_of_nonempty_addEquiv nonempty_addEquiv)) (show 1 + 1 = 2 from rfl)))
      (t.comp (cohomologyCores W D 2).hom.toAddMonoidHom)
namespace GroupDualityHypotheses
variable {n : ℕ} [NeZero n] {D : Rep.{u} (ULift.{u} ℤ) Γ} [IsDiscreteRep D]
  {t : cohomology D 2 →+ ZMod n} (H : GroupDualityHypotheses n D t)
end GroupDualityHypotheses
end Core
section Steps
variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
  {n : ℕ} [NeZero n] {D : Rep.{u} (ULift.{u} ℤ) Γ} [IsDiscreteRep D]
  {t : cohomology D 2 →+ ZMod n}
namespace GroupDualityHypotheses
variable (H : GroupDualityHypotheses n D t)
end GroupDualityHypotheses
end Steps
section Generic
variable {k Γ : Type u} [CommRing k] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [CompactSpace Γ] [TotallyDisconnectedSpace Γ] (D : Rep.{u} k Γ) [IsDiscreteRep D]
end Generic
section Two
variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
  [TotallyDisconnectedSpace Γ] {n : ℕ} [NeZero n] {D : Rep.{u} (ULift.{u} ℤ) Γ} [IsDiscreteRep D]
  {t : cohomology D 2 →+ ZMod n}
namespace GroupDualityHypotheses
variable (H : GroupDualityHypotheses n D t)
end GroupDualityHypotheses
end Two
end GroundTheory.ProfCoh


