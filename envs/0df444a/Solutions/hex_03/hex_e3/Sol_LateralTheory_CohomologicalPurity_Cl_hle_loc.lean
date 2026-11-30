-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Cl.hle_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:40:13.683611+00:00
-- url     : https://prove2.me/submissions/66ff3885-1512-460d-a239-6488f1853056

import Definitions.hex_e4.hex_7e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafGenPf
import Definitions.hex_9c.hex_a1.Def_Development_EtaleCohomology_CohomologicalPurity_LeafGenKerPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Cl
namespace LateralTheory.CohomologicalPurity.Cl
theorem _root_.solution {X : Scheme.{0}} (V : X.affineOpens) (r : Γ(X, V.1))
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, V.1) (Localization.Away r))) ≫ V.2.fromSpec)] :
    (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, V.1) (Localization.Away r))) ≫ V.2.fromSpec) ''ᵁ ⊤ ≤ V.1 := by
  rw [Scheme.Hom.image_top_eq_opensRange]
  rintro _ ⟨y, rfl⟩
  show V.2.fromSpec _ ∈ (V.1 : Set X)
  rw [← V.2.range_fromSpec]; exact ⟨_, rfl⟩
end LateralTheory.CohomologicalPurity.Cl
