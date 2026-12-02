-- Prove2me | Definitions.hex_73.hex_7b.Def_Development_EtaleCohomology_WeilConjectures_AcycPf
-- name    : Development_EtaleCohomology_WeilConjectures_AcycPf
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-02T10:36:07.588767+00:00
-- url     : https://prove2.me/theorems/737b45c9-8795-5f9e-80b7-06def2d56f71
-- title:
--   Acyc Pf
-- statement:
--   Definitions and structural lemmas for Acyc Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/WeilConjectures/AcycPf.lean

import Definitions.hex_af.hex_0e.Def_Development_EtaleCohomology_WeilConjectures_PushCxTPf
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
open LateralTheory.EWeil.ArtinCut LateralTheory.EWeil.LerayCut LateralTheory.EWeil.PushPf LateralTheory.EWeil.PushCxTPf
namespace LateralTheory.EWeil.AcycPf
def incl (S : Scheme.{0}) : S.Etale ⥤ Over S := MorphismProperty.Over.forget _ _ _
def ResInj : Prop := ∀ (R : Type) [CommRing R] (F : Shv R) (s : ℤ), Injective ((res R F).X s)
def RestrInj : Prop := ∀ (R : Type) [CommRing R] (S : Scheme.{0})
  (G : Sheaf (Scheme.etaleTopology.over S) (ModuleCat.{1} (ULift.{1} R))) [Injective G],
  ∃ h : Presheaf.IsSheaf S.smallEtaleTopology ((incl S).op ⋙ G.val),
    Injective (⟨_, h⟩ : Sheaf S.smallEtaleTopology (ModuleCat.{1} (ULift.{1} R)))
def ModAcyc : Prop := Base → ∀ (q : ℕ) (A : CommRingCat.{0})
  (G : Sheaf (Spec A).smallEtaleTopology (ModuleCat.{1} (ULift.{1} (ZMod q)))) [Injective G]
  (h : Presheaf.IsSheaf (Spec A).smallEtaleTopology (G.val ⋙ forget₂ (ModuleCat.{1} (ULift.{1} (ZMod q))) AddCommGrpCat.{1}))
  (n : ℕ), 0 < n → Subsingleton (Sheaf.H.{1} (⟨_, h⟩ : Sm A) n)
end LateralTheory.EWeil.AcycPf


