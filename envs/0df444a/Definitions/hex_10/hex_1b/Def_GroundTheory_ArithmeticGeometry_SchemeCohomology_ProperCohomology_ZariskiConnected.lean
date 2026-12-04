-- Prove2me | Definitions.hex_10.hex_1b.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ZariskiConnected
-- name    : GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ZariskiConnected
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T13:54:54.859356+00:00
-- url     : https://prove2.me/theorems/101b64d1-4c70-587b-a474-a558054c38cf
-- title:
--   Zariski Connected
-- statement:
--   Definitions and structural lemmas for Zariski Connected, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/ZariskiConnected.lean

import Mathlib
import Definitions.hex_c1.hex_57.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ZariskiSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits IsLocalRing MonoidalCategory
universe u
noncomputable section
attribute [local instance] algebraOfOver
instance flat_fromSpecStalk (Y : Scheme.{u}) (y : Y) : Flat (Y.fromSpecStalk y) := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hyV, -⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ y) isOpen_univ
  replace hV : IsAffineOpen V := hV
  rw [← hV.fromSpecStalk_eq_fromSpecStalk hyV]
  change Flat (Spec.map (Y.presheaf.germ V y hyV) ≫ hV.fromSpec)
  have : Flat (Spec.map (Y.presheaf.germ V y hyV)) := by
    let _ : Algebra Γ(Y, V) (Y.presheaf.stalk y) := (Y.presheaf.germ V y hyV).hom.toAlgebra
    have := hV.isLocalization_stalk ⟨y, hyV⟩
    exact Flat.SpecMap_iff.2 (RingHom.flat_algebraMap_iff.2
      (IsLocalization.flat (Y.presheaf.stalk y) (hV.primeIdealOf ⟨y, hyV⟩).asIdeal.primeCompl))
  infer_instance
variable {X Y : Scheme.{u}} (f : X ⟶ Y) (y : Y)
end
end GroundTheory.Arith.SchemeCoh


