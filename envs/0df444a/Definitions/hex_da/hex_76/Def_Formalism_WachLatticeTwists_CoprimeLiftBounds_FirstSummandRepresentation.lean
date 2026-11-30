-- Prove2me | Definitions.hex_da.hex_76.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_FirstSummandRepresentation
-- name    : Formalism_WachLatticeTwists_CoprimeLiftBounds_FirstSummandRepresentation
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T18:24:47.64632+00:00
-- url     : https://prove2.me/theorems/da76bcc7-d301-4f9e-83ff-bfa35d6a890e
-- title:
--   First Summand Representation
-- statement:
--   Definitions and structural lemmas for First Summand Representation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/CoprimeLiftBounds/FirstSummandRepresentation.lean

import Definitions.hex_25.hex_47.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_Statement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Classical
noncomputable section
namespace Formalism.RepresentationBoundsCohomology.BR
open Formalism.NG
section Lattices
variable {A T' G : Type*} [Ring A] [CommRing T'] [Algebra T' A] [Group G]
theorem yY_one (r : G →* A) (χ : G →* T'ˣ) (E : A) : yY r χ E 1 = 0 := by
  apply Subtype.ext
  show ((((χ 1)⁻¹ : T'ˣ) : T') • r 1 - 1) * E = 0
  rw [map_one, map_one, inv_one, Units.val_one, one_smul, sub_self, zero_mul]
theorem yY_mul (r : G →* A) (χ : G →* T'ˣ) (E : A) (g h : G) :
    yY r χ E (g * h) = yY r χ E g + uElt r χ g • yY r χ E h := by
  apply Subtype.ext
  have hc : ∀ k, ycoc r χ E k = (uElt r χ k - 1) * E := fun k => rfl
  show ycoc r χ E (g * h) = ycoc r χ E g + uElt r χ g * ycoc r χ E h
  rw [hc, hc, hc, uElt_mul, sub_mul, sub_mul, sub_mul, mul_sub, one_mul, mul_assoc]
  abel
def ytRep (O : Type*) [CommRing O] [Algebra O A] (r : G →* A) (χ : G →* T'ˣ) (E : A) :
    Representation O G (Ymod r χ E × O) where
  toFun g :=
    { toFun := fun p => (uElt r χ g • p.1 + p.2 • yY r χ E g, p.2)
      map_add' := fun p p' => Prod.ext (by
        show uElt r χ g • (p.1 + p'.1) + (p.2 + p'.2) • yY r χ E g = _ + _
        rw [smul_add, add_smul]; exact add_add_add_comm _ _ _ _) rfl
      map_smul' := fun c p => Prod.ext (by
        show uElt r χ g • (c • p.1) + (c • p.2) • yY r χ E g = c • (_ + _)
        rw [smul_add, smul_comm, smul_assoc]) rfl }
  map_one' := LinearMap.ext fun p => Prod.ext (by
    show uElt r χ 1 • p.1 + p.2 • yY r χ E 1 = p.1
    rw [uElt_one, one_smul, yY_one, smul_zero, add_zero]) rfl
  map_mul' g h := LinearMap.ext fun p => Prod.ext (by
    show uElt r χ (g * h) • p.1 + p.2 • yY r χ E (g * h) =
      uElt r χ g • (uElt r χ h • p.1 + p.2 • yY r χ E h) + p.2 • yY r χ E g
    rw [uElt_mul, yY_mul, mul_smul, smul_add, smul_add, smul_comm (uElt r χ g) p.2]; abel) rfl
def ytEmb (O : Type*) [CommRing O] [Algebra O A] (r : G →* A) (χ : G →* T'ˣ) (E : A) :
    Ymod r χ E × O →ₗ[O] A × O where
  toFun p := ((p.1 : A) + p.2 • E, p.2)
  map_add' p p' := Prod.ext (by
    show ((p.1 + p'.1 : Ymod r χ E) : A) + (p.2 + p'.2) • E = _ + _
    rw [Submodule.coe_add, add_smul]; exact add_add_add_comm _ _ _ _) rfl
  map_smul' c p := Prod.ext (by
    show ((c • p.1 : Ymod r χ E) : A) + (c • p.2) • E = c • (_ + _)
    rw [Submodule.coe_smul_of_tower, smul_add, smul_assoc]) rfl
def FirstSummandSubmodule (O : Type*) [CommRing O] [Algebra O A] (e₁ : A) : Submodule O A :=
  LinearMap.range (LinearMap.mulLeft O e₁)
end Lattices
def StatYtilde : Prop :=
  ∀ (O A T' G : Type*) [CommRing O] [Ring A] [Algebra O A] [CommRing T'] [Algebra T' A] [Group G]
    (r : G →* A) (χ : G →* T'ˣ) (E : A),
    (∀ g y, ytRep O r χ E g (y, 0) = (uElt r χ g • y, 0)) ∧
    (∀ g, ytRep O r χ E g (0, 1) - (0, 1) = (yY r χ E g, 0)) ∧
    (∀ g p, (ytRep O r χ E g p).2 = p.2) ∧
    (∀ g p, ytEmb O r χ E (ytRep O r χ E g p) =
      (uElt r χ g * (ytEmb O r χ E p).1, (ytEmb O r χ E p).2)) ∧
    Function.Injective (ytEmb O r χ E) ∧
    (∀ p, ∃ a : A, (ytEmb O r χ E p).1 = a * E)
def FirstSummandRepresentation : Prop :=
  ∀ (O A T' G : Type*) [CommRing O] [Ring A] [Algebra O A] [CommRing T'] [Algebra T' A] [Group G]
    (r : G →* A) (χ : G →* T'ˣ) (e₁ : A) (ε : G →* Oˣ),
    ∃ ρ₁ : Representation O G (FirstSummandSubmodule O e₁), ∀ g b, ((ρ₁ g b : FirstSummandSubmodule O e₁) : A) =
      ((ε g : Oˣ) : O) • (((χ g : T'ˣ) : T') • ((b : A) * r g⁻¹))
end Formalism.RepresentationBoundsCohomology.BR


