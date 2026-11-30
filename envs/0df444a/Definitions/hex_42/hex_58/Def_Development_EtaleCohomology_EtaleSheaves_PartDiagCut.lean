-- Prove2me | Definitions.hex_42.hex_58.Def_Development_EtaleCohomology_EtaleSheaves_PartDiagCut
-- name    : Development_EtaleCohomology_EtaleSheaves_PartDiagCut
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T19:52:48.540466+00:00
-- url     : https://prove2.me/theorems/425883cc-574e-4cf4-9871-aa2b5330ca37
-- title:
--   Part Diag Cut
-- statement:
--   Definitions and structural lemmas for Part Diag Cut, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PartDiagCut.lean

import Definitions.hex_dc.hex_54.Def_Development_EtaleCohomology_EtaleSheaves_HensCut
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


set_option autoImplicit false
noncomputable section
open CategoryTheory Limits GlobalTheory.EtC
namespace LateralTheory.E.PartDiagCut
structure Part (A : Type) [CommRing A] : Type where

  blocks : Finset A
  idem : ∀ e ∈ blocks, IsIdempotentElem e ∧ e ≠ 0
  orth : ∀ e ∈ blocks, ∀ e' ∈ blocks, e ≠ e' → e * e' = 0
  sum_eq : ∑ e ∈ blocks, e = 1
instance (A : Type) [CommRing A] : Preorder (Part A) where
  le P Q := ∀ e' ∈ Q.1, ∃ e ∈ P.1, e' * e = e'
  le_refl P := fun e he => ⟨e, he, (P.idem e he).1.eq⟩
  le_trans P Q R hPQ hQR := fun e'' he'' => by
    obtain ⟨e', he', h1⟩ := hQR e'' he''
    obtain ⟨e, he, h2⟩ := hPQ e' he'
    exact ⟨e, he, by rw [← h1, mul_assoc, h2]⟩
variable {B : Type} [CommRing B]
def S (I : Ideal B) (e : B ⧸ I) : Submonoid B where
  carrier := {s | ∃ t, Ideal.Quotient.mk I s * t * e = e}
  one_mem' := ⟨1, by simp⟩
  mul_mem' := by
    rintro a b ⟨t, ht⟩ ⟨u, hu⟩
    refine ⟨t * u, ?_⟩
    show Ideal.Quotient.mk I (a * b) * (t * u) * e = e
    rw [map_mul]
    calc _ = Ideal.Quotient.mk I a * t * (Ideal.Quotient.mk I b * u * e) := by ring
      _ = e := by rw [hu, ht]
theorem S_mono (I : Ideal B) {e e' : B ⧸ I} (h : e' * e = e') : S I e ≤ S I e' := by
  rintro s ⟨t, ht⟩
  refine ⟨t, ?_⟩
  calc Ideal.Quotient.mk I s * t * e' = Ideal.Quotient.mk I s * t * (e' * e) := by rw [h]
    _ = e' * (Ideal.Quotient.mk I s * t * e) := by ring
    _ = e' := by rw [ht, h]
abbrev PiLocalization₂ (I : Ideal B) (P : Part (B ⧸ I)) : Type := ∀ e : P.1, Localization (S I e.1)
def par {A : Type} [CommRing A] {P Q : Part A} (h : P ≤ Q) (e : Q.1) : P.1 :=
  ⟨Classical.choose (h e.1 e.2), (Classical.choose_spec (h e.1 e.2)).1⟩
theorem par_spec {A : Type} [CommRing A] {P Q : Part A} (h : P ≤ Q) (e : Q.1) : e.1 * (par h e).1 = e.1 :=
  (Classical.choose_spec (h e.1 e.2)).2
def stageMap (I : Ideal B) {P Q : Part (B ⧸ I)} (h : P ≤ Q) : PiLocalization₂ I P →+* PiLocalization₂ I Q :=
  RingHom.pi fun e => (IsLocalization.map (M := S I (par h e).1) (T := S I e.1) (Localization (S I e.1)) (RingHom.id B)
    (S_mono I (par_spec h e)) : Localization (S I (par h e).1) →+* _).comp (Pi.evalRingHom _ (par h e))
def βP (I : Ideal B) (P : Part (B ⧸ I)) : B →+* PiLocalization₂ I P :=
  RingHom.pi fun e => algebraMap B (Localization (S I e.1))
def DiagId : Prop := ∀ (B : Type) [CommRing B] (I : Ideal B) (P : Part (B ⧸ I)) (h : P ≤ P),
  stageMap I h = RingHom.id (PiLocalization₂ I P)
def DiagComp : Prop := ∀ (B : Type) [CommRing B] (I : Ideal B) (P Q R : Part (B ⧸ I)) (h1 : P ≤ Q) (h2 : Q ≤ R),
  stageMap I (h1.trans h2) = (stageMap I h2).comp (stageMap I h1)
def DiagNat : Prop := ∀ (B : Type) [CommRing B] (I : Ideal B) (P Q : Part (B ⧸ I)) (h : P ≤ Q),
  (stageMap I h).comp (βP I P) = βP I Q
def PartDirected : Prop := ∀ (A : Type) [CommRing A], IsDirected (Part A) (· ≤ ·) ∧ Nonempty (Part A)
def StageProd : Prop := ∀ (q : ℕ) (B : Type) [CommRing B] [IsDomain B] (I : Ideal B), AIC B → IsUnit (q : B) →
  ∀ P : Part (B ⧸ I), ∃ (m : ℕ) (R : Fin m → Type) (_ : ∀ k, CommRing (R k)),
    (∀ k, IsDomain (R k) ∧ AIC (R k) ∧ IsUnit (q : R k)) ∧ Nonempty (PiLocalization₂ I P ≃+* ∀ k, R k)
def PartA : Prop := ∀ (B : Type) [CommRing B] (I : Ideal B) (P : Part (B ⧸ I)),
  Function.Bijective (Ideal.quotientMap (I.map (βP I P)) (βP I P) Ideal.le_comap_map)
def PartB : Prop := ∀ (B : Type) [CommRing B] (I : Ideal B) (P : Part (B ⧸ I)) (x : PiLocalization₂ I P),
  x ∈ I.map (βP I P) → IsUnit (1 + x)
def PartC : Prop := ∀ (B : Type) [CommRing B] [IsDomain B] (I : Ideal B), AIC B →
  ∀ (P : Part (B ⧸ I)) (p : Polynomial (PiLocalization₂ I P)) (a₀ : PiLocalization₂ I P), p.Monic → p.eval a₀ ∈ I.map (βP I P) →
    IsUnit (Ideal.Quotient.mk (I.map (βP I P)) (p.derivative.eval a₀)) →
    ∃ (Q : Part (B ⧸ I)) (h : P ≤ Q) (a : PiLocalization₂ I Q), (p.map (stageMap I h)).IsRoot a ∧
      a - stageMap I h a₀ ∈ I.map (βP I Q)
def diag (I : Ideal B) (hid : DiagId) (hcomp : DiagComp) : Part (B ⧸ I) ⥤ CommRingCat.{0} where
  obj P := CommRingCat.of (PiLocalization₂ I P)
  map f := CommRingCat.ofHom (stageMap I (leOfHom f))
  map_id P := by
    apply CommRingCat.hom_ext
    rw [CommRingCat.hom_id, CommRingCat.hom_ofHom]
    exact hid B I P _
  map_comp f g := by
    apply CommRingCat.hom_ext
    rw [CommRingCat.hom_comp, CommRingCat.hom_ofHom, CommRingCat.hom_ofHom, CommRingCat.hom_ofHom]
    exact hcomp B I _ _ _ _ _
def diagβ (I : Ideal B) (hid : DiagId) (hcomp : DiagComp) (hnat : DiagNat) :
    (Functor.const _).obj (CommRingCat.of B) ⟶ diag I hid hcomp where
  app P := CommRingCat.ofHom (βP I P)
  naturality P Q f := by
    apply CommRingCat.hom_ext
    refine RingHom.ext fun x => ?_
    change βP I Q x = stageMap I (leOfHom f) (βP I P x)
    rw [← RingHom.comp_apply, hnat]
end LateralTheory.E.PartDiagCut


