-- Prove2me | Definitions.hex_84.hex_51.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedOrderReduction_MarkedSchemeWithCenter
-- name    : Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedOrderReduction_MarkedSchemeWithCenter
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T14:06:48.116699+00:00
-- url     : https://prove2.me/theorems/84512087-4af0-5f50-b7c4-8d1a8bb91628
-- title:
--   Marked Scheme With Center
-- statement:
--   Definitions and structural lemmas for Marked Scheme With Center, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/IdealPrincipalization/MarkedOrderReduction/MarkedSchemeWithCenter.lean

import Mathlib
import Definitions.hex_d8.hex_82.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_BlowupSequenceData
import Definitions.hex_c0.hex_78.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_Append
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry
noncomputable section
namespace FunctorialResolution.EmbeddedResolution
structure MarkedSchemeWithCenter (k : Type u) [Field k] where
  ambient : Scheme.{u}
  ideal : ambient.IdealSheafData
  boundary : List ambient.IdealSheafData
  structMap : ambient ⟶ Spec (CommRingCat.of k)
  center : ambient.IdealSheafData
namespace MarkedSchemeWithCenter
variable {k : Type u} [Field k]
def transport (D : MarkedSchemeWithCenter k) {A : Scheme.{u}} (e : A ≅ D.ambient) : MarkedSchemeWithCenter k where
  ambient := A
  ideal := D.ideal.comap e.hom
  boundary := D.boundary.map (fun J => J.comap e.hom)
  structMap := e.hom ≫ D.structMap
  center := D.center.comap e.hom
end MarkedSchemeWithCenter
def IsInvariantUnderIso {k : Type u} [Field k] (P : MarkedSchemeWithCenter.{u} k → Prop) : Prop :=
  ∀ (D : MarkedSchemeWithCenter.{u} k) (A : Scheme.{u}) (e : A ≅ D.ambient), P D → P (D.transport e)
namespace MarkedBlowupSequenceData
variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
def dataAt (s : MarkedBlowupSequenceData p I m E) (i : ℕ) : MarkedSchemeWithCenter.{u} k where
  ambient := s.toBlowupSequenceData.obj i
  ideal := s.ideal i
  boundary := s.boundary i
  structMap := s.proj i ≫ p
  center := s.toBlowupSequenceData.center i
variable (s : MarkedBlowupSequenceData p I m E)
  (t : MarkedBlowupSequenceData (s.proj s.toBlowupSequenceData.length ≫ p) (s.ideal s.toBlowupSequenceData.length) m
    (s.boundary s.toBlowupSequenceData.length))
end MarkedBlowupSequenceData
end FunctorialResolution.EmbeddedResolution
end


