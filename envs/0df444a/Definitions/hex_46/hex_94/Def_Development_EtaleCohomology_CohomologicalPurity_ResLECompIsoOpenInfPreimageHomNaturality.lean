-- Prove2me | Definitions.hex_46.hex_94.Def_Development_EtaleCohomology_CohomologicalPurity_ResLECompIsoOpenInfPreimageHomNaturality
-- name    : Development_EtaleCohomology_CohomologicalPurity_ResLECompIsoOpenInfPreimageHomNaturality
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T20:04:28.896384+00:00
-- url     : https://prove2.me/theorems/4694dbdc-e54a-43d5-bb02-ae8bfb3ff868
-- title:
--   Res LEComp Iso Open Inf Preimage Hom Naturality
-- statement:
--   Definitions and structural lemmas for Res LEComp Iso Open Inf Preimage Hom Naturality, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/ResLECompIsoOpenInfPreimageHomNaturality.lean

import Definitions.hex_b4.hex_7f.Def_Development_EtaleCohomology_CohomologicalPurity_OffChaseGeoOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
namespace LateralTheory.CohomologicalPurity
theorem pre_inf {X : Scheme.{0}} (U V : X.Opens) : V.ι ⁻¹ᵁ (U ⊓ V) = V.ι ⁻¹ᵁ U := by
  apply le_antisymm
  · intro x hx; exact hx.1
  · intro x hx
    refine ⟨hx, ?_⟩
    change V.ι x ∈ (V : Set X)
    rw [← Scheme.Opens.range_ι]
    exact ⟨x, rfl⟩
def isoW {X : Scheme.{0}} (U V W : X.Opens) (e : W = U ⊓ V) : W.toScheme ≅ (V.ι ⁻¹ᵁ U).toScheme :=
  X.isoOfEq e ≪≫ (Scheme.Opens.isoOfLE (inf_le_right : U ⊓ V ≤ V)).symm ≪≫ Scheme.isoOfEq _ (pre_inf U V)
end LateralTheory.CohomologicalPurity


