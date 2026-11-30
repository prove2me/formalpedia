-- Prove2me | Definitions.hex_3c.hex_20.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_TopLePreimageOfEpsFibreSndComp
-- name    : Development_WeilBound_CoreStatements_AmpleLineBundles_TopLePreimageOfEpsFibreSndComp
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T09:00:20.111988+00:00
-- url     : https://prove2.me/theorems/3c20ec2b-0a34-4200-acf5-0b2016334f97
-- title:
--   Top Le Preimage Of Eps Fibre Snd Comp
-- statement:
--   Definitions and structural lemmas for Top Le Preimage Of Eps Fibre Snd Comp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/TopLePreimageOfEpsFibreSndComp.lean

import Mathlib
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace CoverDenseAlt
variable {Z : Scheme.{0}} {A A' : Type} [CommRing A] [CommRing A']
def val (z : Sp A ⟶ Z) (V : Z.Opens) (h : ⊤ ≤ z ⁻¹ᵁ V) : Γ(Z, V) →+* A :=
  (z.appLE V ⊤ h ≫ (Scheme.ΓSpecIso (CommRingCat.of A)).hom).hom
theorem mul_zero_of {J : Ideal A} (hJ : J ^ 2 = ⊥) {a b : A} (ha : a ∈ J) (hb : b ∈ J) : a * b = 0 := by
  have := Ideal.mul_mem_mul ha hb
  rwa [← pow_two, hJ, Ideal.mem_bot] at this
def Tri (J : Ideal A) : Subring (A × A × A) where
  carrier := {t | t.1 - t.2.1 ∈ J ∧ t.2.2 - t.2.1 ∈ J}
  mul_mem' := fun {a b} ha hb => ⟨by
      have := J.add_mem (J.mul_mem_right b.1 ha.1) (J.mul_mem_left a.2.1 hb.1)
      convert this using 1
      simp only [Prod.fst_mul, Prod.snd_mul]; ring, by
      have := J.add_mem (J.mul_mem_right b.2.2 ha.2) (J.mul_mem_left a.2.1 hb.2)
      convert this using 1
      simp only [Prod.fst_mul, Prod.snd_mul]; ring⟩
  one_mem' := ⟨by simp, by simp⟩
  add_mem' := fun {a b} ha hb => ⟨by
      have := J.add_mem ha.1 hb.1
      convert this using 1
      simp only [Prod.fst_add, Prod.snd_add]; ring, by
      have := J.add_mem ha.2 hb.2
      convert this using 1
      simp only [Prod.fst_add, Prod.snd_add]; ring⟩
  zero_mem' := ⟨by simp, by simp⟩
  neg_mem' := fun {a} ha => ⟨by
      have := J.neg_mem ha.1
      convert this using 1
      simp only [Prod.fst_neg, Prod.snd_neg]; ring, by
      have := J.neg_mem ha.2
      convert this using 1
      simp only [Prod.fst_neg, Prod.snd_neg]; ring⟩
variable (J : Ideal A)
def p1 : Tri J →+* A := (RingHom.fst _ _).comp (Tri J).subtype
def p2 : Tri J →+* A := ((RingHom.fst _ _).comp (RingHom.snd _ _)).comp (Tri J).subtype
def p3 : Tri J →+* A := ((RingHom.snd _ _).comp (RingHom.snd _ _)).comp (Tri J).subtype
def triLift {C : Type} [CommRing C] (a b c : C →+* A) (h1 : ∀ s, a s - b s ∈ J) (h2 : ∀ s, c s - b s ∈ J) :
    C →+* Tri J :=
  (a.prod (b.prod c)).codRestrict (Tri J) fun s => ⟨h1 s, h2 s⟩
def dg : A →+* Tri J := triLift J (RingHom.id A) (RingHom.id A) (RingHom.id A) (by simp) (by simp)
def mal (hJ : J ^ 2 = ⊥) : Tri J →+* A where
  toFun t := t.1.1 - t.1.2.1 + t.1.2.2
  map_one' := by simp
  map_zero' := by simp
  map_add' a b := by simp only [Subring.coe_add, Prod.fst_add, Prod.snd_add]; ring
  map_mul' a b := by
    have e1 := mul_zero_of hJ a.2.1 b.2.1
    have e2 := mul_zero_of hJ a.2.1 b.2.2
    have e3 := mul_zero_of hJ a.2.2 b.2.1
    have e4 := mul_zero_of hJ a.2.2 b.2.2
    simp only [Subring.coe_mul, Prod.fst_mul, Prod.snd_mul]
    linear_combination (-1 : A) * e2 - e3
end CoverDenseAlt


