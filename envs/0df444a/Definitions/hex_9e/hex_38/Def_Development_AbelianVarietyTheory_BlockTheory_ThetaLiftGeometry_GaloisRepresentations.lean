-- Prove2me | Definitions.hex_9e.hex_38.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_GaloisRepresentations
-- name    : Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_GaloisRepresentations
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T12:49:50.844926+00:00
-- url     : https://prove2.me/theorems/9e38f2cf-85c2-49b5-9054-5fa5ff1d27c7
-- title:
--   Galois Representations
-- statement:
--   Definitions and structural lemmas for Galois Representations, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ThetaLiftGeometry/GaloisRepresentations.lean

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.GaloisRepresentations
open Formalism.BasicNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N)
abbrev Rep (i : N.Loc) (a : ℕ) : Type := G H.E N.Om →* GL (Fin a) (Qbar (N.l i))
def IsCont (i : N.Loc) {a : ℕ} (r : Rep N i a) : Prop :=
  Continuous fun g => ((r g : GL (Fin a) (Qbar (N.l i))) : Matrix (Fin a) (Fin a) (Qbar (N.l i)))
def cycPow (i : N.Loc) (k : ℤ) (g : G H.E N.Om) : Qbar (N.l i) :=
  algebraMap ℚ_[N.l i] (Qbar (N.l i))
    ((((cycZ (F := H.E) (Ω := N.Om) (N.l i) g) ^ k : ℤ_[N.l i]ˣ) : ℤ_[N.l i]) : ℚ_[N.l i])
def IsPolarized (i : N.Loc) {a : ℕ} (r : Rep N i a) : Prop :=
  ∀ c : N.Om ≃+* N.Om, (∀ x : H.E, c (algebraMap H.E N.Om x) = algebraMap H.E N.Om (H.conj x)) →
    ∃ P : GL (Fin a) (Qbar (N.l i)), ∀ g g' : G H.E N.Om, (∀ y, g' y = c (g (c.symm y))) →
      ((r g' : GL (Fin a) (Qbar (N.l i))) : Matrix (Fin a) (Fin a) (Qbar (N.l i))) *
          (P : Matrix (Fin a) (Fin a) (Qbar (N.l i))) =
        (P : Matrix (Fin a) (Fin a) (Qbar (N.l i))) *
          (cycPow N i (1 - (a : ℤ)) g •
            (((r g)⁻¹ : GL (Fin a) (Qbar (N.l i))) : Matrix (Fin a) (Fin a) (Qbar (N.l i))).transpose)
def IsGalRep (i : N.Loc) {a : ℕ} (π : A.CG a) (r : Rep N i a) : Prop :=
  IsCont N i r ∧ IsSSRep r ∧
  (∀ w : PlE H, A.wdOf i r w = A.lpTw (A.locG π w) ((1 - (a : ℝ)) / 2)) ∧
  (∀ w ∈ placesOver H.E (N.l i), A.IsdRW i r w) ∧
  ∀ τ : H.E →+* Qbar (N.l i), (A.jumpsW i r τ).map (fun n : ℤ => (n : ℂ)) =
    (A.infG π ((A.iotaQC i).toRingHom.comp τ)).map (fun α => ((a : ℂ) - 1) / 2 - α)
def GalRep (i : N.Loc) : Prop :=
  ∀ (a : ℕ) (π : A.CG a), 1 ≤ a → A.csd π → A.ralg π →
    (∃ r : Rep N i a, IsGalRep N A i π r) ∧
    ∀ w : PlE H, w ∉ placesOver H.E (N.l i) → A.tempered (A.locG π w)
def GalRepFull (i : N.Loc) : Prop :=
  ∀ (a : ℕ) (π : A.CG a), 1 ≤ a → A.csd π → A.ralg π →
    (∃ r : Rep N i a, IsGalRep N A i π r ∧ IsPolarized N i r ∧
      ∀ w ∈ placesOver H.E (N.l i), A.unr (A.locG π w) → A.IsCrysW i r w) ∧
    ∀ w : PlE H, A.tempered (A.locG π w)
def IsAlg {a : ℕ} (π : A.CG a) : Prop :=
  ∀ τ : H.E →+* ℂ, ∀ z ∈ A.infG π τ, ∃ n : ℤ, z = (n : ℂ) + ((a : ℂ) - 1) / 2
def ClozelPurity : Prop :=
  ∀ (a : ℕ) (π : A.CG a), 1 ≤ a → IsAlg N A π →
    ∃ u : ℤ, (∀ τ : H.E →+* ℂ,
        A.infG π ((starRingEnd ℂ).comp τ) = (A.infG π τ).map (fun z => (u : ℂ) - z)) ∧
      (A.csd π → u = 0)
def ExistsGaloisRepresentationOfHeckeCharacter (i : N.Loc) : Prop :=
  ∀ (χ : A.CG 1) (s : ℝ) (n : (H.E →+* ℂ) → ℤ),
    (∀ τ, (A.infG χ τ).map (fun z => z + (s : ℂ)) = {(n τ : ℂ)}) →
    ∃ r : Rep N i 1, IsCont N i r ∧
      (∀ w : PlE H, A.wdOf i r w = A.lpTw (A.locG χ w) s) ∧
      (∀ w ∈ placesOver H.E (N.l i), A.IsdRW i r w) ∧
      ∀ τ : H.E →+* Qbar (N.l i), A.jumpsW i r τ = {-n ((A.iotaQC i).toRingHom.comp τ)}
def Gal : Prop :=
  ∀ i : N.Loc, GalRep N A i ∧ ClozelPurity N A ∧ ExistsGaloisRepresentationOfHeckeCharacter N A i
def GalFull : Prop :=
  ∀ i : N.Loc, GalRepFull N A i ∧ ClozelPurity N A ∧ ExistsGaloisRepresentationOfHeckeCharacter N A i
end GlobalTheory.IndefiniteRowSideFullHecke.GaloisRepresentations


