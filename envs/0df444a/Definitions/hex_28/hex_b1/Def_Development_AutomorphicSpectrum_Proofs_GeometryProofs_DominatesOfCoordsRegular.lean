-- Prove2me | Definitions.hex_28.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DominatesOfCoordsRegular
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_DominatesOfCoordsRegular
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T09:19:35.768835+00:00
-- url     : https://prove2.me/theorems/28b17b3f-6014-431a-98c1-f93412f51239
-- title:
--   Dominates Of Coords Regular
-- statement:
--   Definitions and structural lemmas for Dominates Of Coords Regular, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DominatesOfCoordsRegular.lean

import Mathlib
import Definitions.hex_4b.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EtaleLocalizationAtPrimeTensorOfLowHeight
import Definitions.hex_f8.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapGermEqGenMapGerm
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
namespace GlobalTheory.CompanionTheory.Ar.CoordMap
variable {W Y : Scheme.{0}} {Ω Ω' : Type} [Field Ω] [Field Ω']
noncomputable def val (ζ : Spec (CommRingCat.of Ω) ⟶ W) : Γ(W, ⊤) ⟶ CommRingCat.of Ω :=
  ζ.appTop ≫ (Scheme.ΓSpecIso _).hom
section Transfer
variable {j : W ⟶ Y} [IsOpenImmersion j] {ζ : Spec (CommRingCat.of Ω) ⟶ W}
theorem specializes_comp_iff {w : W} : genPt (ζ ≫ j) ⤳ j w ↔ genPt ζ ⤳ w :=
  j.isOpenEmbedding.isInducing.specializes_iff
end Transfer
section Points
variable {ξ : Spec (CommRingCat.of Ω) ⟶ W}
end Points
section Charts
variable {X X' : Scheme.{0}} {ξ : Spec (CommRingCat.of Ω) ⟶ X} {ζ : Spec (CommRingCat.of Ω') ⟶ X'}
  {g : X' ⟶ X} {i : Ω →+* Ω'} {κ : Type} {x : κ → Ω}
end Charts
section Main
variable {X X' : Scheme.{0}} {ξ : Spec (CommRingCat.of Ω) ⟶ X} {ξ' : Spec (CommRingCat.of Ω') ⟶ X'}
  {i : Ω →+* Ω'} {κ : Type} {x : κ → Ω}
variable {o : Type} [CommRing o] [Algebra o Ω]
end Main
end GlobalTheory.CompanionTheory.Ar.CoordMap


