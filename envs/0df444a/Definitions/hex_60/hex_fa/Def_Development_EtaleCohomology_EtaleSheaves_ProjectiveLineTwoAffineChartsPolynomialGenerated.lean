-- Prove2me | Definitions.hex_60.hex_fa.Def_Development_EtaleCohomology_EtaleSheaves_ProjectiveLineTwoAffineChartsPolynomialGenerated
-- name    : Development_EtaleCohomology_EtaleSheaves_ProjectiveLineTwoAffineChartsPolynomialGenerated
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T20:23:20.111332+00:00
-- url     : https://prove2.me/theorems/60fa1ea0-de6f-5bd0-9ea4-6df0a0e575a1
-- title:
--   Projective Line Two Affine Charts Polynomial Generated
-- statement:
--   Definitions and structural lemmas for Projective Line Two Affine Charts Polynomial Generated, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ProjectiveLineTwoAffineChartsPolynomialGenerated.lean

import Definitions.hex_fe.hex_c4.Def_Development_EtaleCohomology_EtaleSheaves_EmbedNonDeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut LateralTheory.E.GeometricData
namespace LateralTheory.E.ProjectiveLineCharts₂
def ProjectiveLineTwoAffineChartsPolynomialGenerated : Prop :=
  ∃ (U V : P1.Opens) (s : Γ(P1, U)) (s' : Γ(P1, V)), IsAffineOpen U ∧ IsAffineOpen V ∧ U ⊔ V = ⊤ ∧
    P1.basicOpen s = U ⊓ V ∧ P1.basicOpen s' = U ⊓ V ∧
    P1.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op s *
      P1.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op s' = 1 ∧
    Function.Surjective (Polynomial.eval₂RingHom (Int.castRingHom Γ(P1, U)) s) ∧
    Function.Surjective (Polynomial.eval₂RingHom (Int.castRingHom Γ(P1, V)) s')
def ChartBC : Prop := ∀ (A : Type) [CommRing A] {L : Scheme.{0}} (l : L ⟶ Spec (CommRingCat.of A)) (f : L ⟶ P1),
  IsPullback f l (terminal.from P1) (terminal.from _) → ∀ (W : P1.Opens) (x : Γ(P1, W)), IsAffineOpen W →
  Function.Surjective (Polynomial.eval₂RingHom (Int.castRingHom Γ(P1, W)) x) →
  IsAffineOpen (f ⁻¹ᵁ W) ∧ Function.Surjective (Polynomial.eval₂RingHom (rA l (f ⁻¹ᵁ W)) (f.app W x))
end LateralTheory.E.ProjectiveLineCharts₂


