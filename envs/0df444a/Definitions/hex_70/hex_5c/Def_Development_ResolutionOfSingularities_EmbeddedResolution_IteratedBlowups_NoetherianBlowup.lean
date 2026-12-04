-- Prove2me | Definitions.hex_70.hex_5c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_NoetherianBlowup
-- name    : Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_NoetherianBlowup
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T15:06:20.264149+00:00
-- url     : https://prove2.me/theorems/705cb582-accc-5ee7-bed5-6d78e7dc3559
-- title:
--   Noetherian Blowup
-- statement:
--   Definitions and structural lemmas for Noetherian Blowup, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/IteratedBlowups/NoetherianBlowup.lean

import Mathlib
import Definitions.hex_7d.hex_37.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupProper
import Definitions.hex_9b.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_BlowupSequenceBasic
import Definitions.hex_37.hex_dd.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_AffineSpaceCoordinates
import Definitions.hex_6b.hex_2b.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_AffineResolutionRule
import Definitions.hex_2d.hex_ef.Def_Development_ResolutionOfSingularities_Foundations_Schemes_AffineOpens
import Definitions.hex_58.hex_f1.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_FunctorialPrincipalization
import Definitions.hex_3b.hex_b8.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_EmbeddedStrictTransform
import Definitions.hex_7d.hex_b4.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_DiscardedLocus
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Theorems.hex_c9.hex_6f.Thm_FunctorialResolution_Blowup_blowupIsProper
import Theorems.hex_52.hex_f6.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_isBlowupAlongIdealSheaf_blowupMorphism

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
namespace FunctorialResolution.EmbeddedResolution
theorem isNoetherian_of_locallyOfFiniteType {X Y : Scheme.{u}} (f : X ⟶ Y)
    [AlgebraicGeometry.IsNoetherian Y] [AlgebraicGeometry.LocallyOfFiniteType f]
    [AlgebraicGeometry.QuasiCompact f] :
    AlgebraicGeometry.IsNoetherian X := by
  have : AlgebraicGeometry.IsLocallyNoetherian X :=
    AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace ↥X := AlgebraicGeometry.QuasiCompact.compactSpace_of_compactSpace f
  constructor
theorem isNoetherian_of_iso {X Y : Scheme.{u}} (e : X ≅ Y)
    [AlgebraicGeometry.IsNoetherian X] :
    AlgebraicGeometry.IsNoetherian Y := by
  have : AlgebraicGeometry.LocallyOfFiniteType e.inv := inferInstance
  have : AlgebraicGeometry.QuasiCompact e.inv := inferInstance
  exact isNoetherian_of_locallyOfFiniteType e.inv
theorem isNoetherian_of_isBlowupAlongIdealSheaf {X X' : Scheme.{u}} [AlgebraicGeometry.IsNoetherian X]
    {π : X' ⟶ X} {I : X.IdealSheafData} (h : Blowup.IsBlowupAlongIdealSheaf π I) :
    AlgebraicGeometry.IsNoetherian X' := by
  have : AlgebraicGeometry.IsProper π := Blowup.blowupIsProper.{u} X X' π I h
  have : AlgebraicGeometry.LocallyOfFiniteType π := inferInstance
  have : AlgebraicGeometry.QuasiCompact π := inferInstance
  exact isNoetherian_of_locallyOfFiniteType π
instance instIsNoetherianAffineSpaceIdx (k : Type u) [Field k] (n : Type u) [Finite n] :
    AlgebraicGeometry.IsNoetherian (affineSpaceIndexedBy k n) := by
  have : IsNoetherianRing ↑(CommRingCat.of (MvPolynomial n k)) :=
    inferInstanceAs (IsNoetherianRing (MvPolynomial n k))
  have : AlgebraicGeometry.IsNoetherian
      (Spec (CommRingCat.of (MvPolynomial n k))) := inferInstance
  exact isNoetherian_of_iso
    (AlgebraicGeometry.AffineSpace.SpecIso n (CommRingCat.of k)).symm
theorem isNoetherian_schemeAt {X : Scheme.{u}} (B : SequenceOfBlowups X)
    [AlgebraicGeometry.IsNoetherian X] (i : ℕ) (hi : i ≤ B.length) :
    AlgebraicGeometry.IsNoetherian (B.schemeAt i) := by
  revert hi
  induction i with
  | zero =>
    intro _
    exact isNoetherian_of_iso B.isoZero.symm
  | succ n ih =>
    intro hi
    have hn : n < B.length := hi
    exact @isNoetherian_of_isBlowupAlongIdealSheaf (B.schemeAt n) (B.schemeAt (n + 1)) (ih (le_of_lt hn)) _ _
      (B.isBlowupAlongIdealSheaf_blowupMorphism n hn)
instance SequenceOfBlowups.instIsNoetherianTop {X : Scheme.{u}} (B : SequenceOfBlowups X)
    [AlgebraicGeometry.IsNoetherian X] : AlgebraicGeometry.IsNoetherian B.lastObj :=
  isNoetherian_schemeAt B B.length le_rfl
end FunctorialResolution.EmbeddedResolution


