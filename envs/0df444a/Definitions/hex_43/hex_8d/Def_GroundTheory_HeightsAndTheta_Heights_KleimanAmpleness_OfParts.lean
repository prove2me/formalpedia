-- Prove2me | Definitions.hex_43.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_OfParts
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_OfParts
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T23:06:34.627773+00:00
-- url     : https://prove2.me/theorems/438d746e-606d-5a49-bf03-40c1be267bae
-- title:
--   Of Parts
-- statement:
--   Definitions and structural lemmas for Of Parts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/OfParts.lean

import Mathlib
import Definitions.hex_2a.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsFieldSubalgebraSelf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver)
open IndefiniteRowSideFullHecke.Kleiman2 (locIn modelPts SameModel modVec resImage residue ResField)
def RestrictionPoints.Statement : Prop :=
  ∀ (S : Type) [CommRing S] (K : Type) [Fintype K] (ι : K → Type) (Ω : Type) [Field Ω] [Algebra S Ω]
    (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (p : Ideal (chartRingOver S y c)) [p.IsPrime],
    (∀ k, y ⟨k, c k⟩ ≠ 0) →
      modelPts S (modVec S y c p) =
        {z' | ∃ z ∈ modelPts S y, z ≤ locIn (chartRingOver S y c) p ∧
          z' = Subring.closure (resImage S y c p z)}
def RestrictionSections.Statement : Prop :=
  ∀ (S : Type) [CommRing S] (K : Type) [Fintype K] (ι : K → Type) (Ω : Type) [Field Ω] [Algebra S Ω]
    (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (p : Ideal (chartRingOver S y c)) [p.IsPrime],
    (∀ k, y ⟨k, c k⟩ ≠ 0) →
      ∀ β : K → ℤ, ∀ s ∈ secOver S y β,
        residue S y c p (s * ∏ k, y ⟨k, c k⟩ ^ (-β k)) ∈ secOver S (modVec S y c p) β
def RestrictionSame.Statement : Prop :=
  ∀ (S : Type) [CommRing S] (K : Type) [Fintype K] (ι : K → Type) (K' : Type) (ι' : K' → Type)
    (Ω : Type) [Field Ω] [Algebra S Ω] (y : (Σ k, ι k) → Ω) (y' : (Σ k, ι' k) → Ω),
    SameModel S y y' →
    ∀ (c : ∀ k, ι k) (p : Ideal (chartRingOver S y c)) [p.IsPrime], (∀ k, y ⟨k, c k⟩ ≠ 0) →
      ∀ (c' : ∀ k, ι' k) (p' : Ideal (chartRingOver S y' c')) [p'.IsPrime],
        (∀ k, y' ⟨k, c' k⟩ ≠ 0) →
        locIn (chartRingOver S y' c') p' = locIn (chartRingOver S y c) p →
        ∃ φ : ResField S y c p ≃ₐ[S] ResField S y' c' p',
          (∀ z ∈ modelPts S y, z ≤ locIn (chartRingOver S y c) p →
            φ '' resImage S y c p z = resImage S y' c' p' z) ∧
          SameModel S (fun q => φ (modVec S y c p q)) (modVec S y' c' p')
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


