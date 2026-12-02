-- Prove2me | Definitions.hex_ae.hex_02.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_PFamComp
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_PFamComp
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-02T10:35:47.831416+00:00
-- url     : https://prove2.me/theorems/ae021bf1-65d3-534e-8952-d8643ec4e225
-- title:
--   PFam Comp
-- statement:
--   Definitions and structural lemmas for PFam Comp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TranscendenceTraces/PFamComp.lean

import Mathlib
import Definitions.hex_0c.hex_8b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_IsolateSpec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Gal.TranscendenceTraces
noncomputable section
namespace UpperTheory.Gal.TranscendenceTraces.FamilyComposition
variable {W Z S : Scheme.{0}} (r : W ⟶ Z) (p : Z ⟶ S)
def cr (A : Sq (r ≫ p)) : A.V ⟶ pullback p A.u :=
  pullback.lift (A.v ≫ r) A.r (by rw [Category.assoc]; exact A.pb.w)
lemma cr_fst (A : Sq (r ≫ p)) : cr r p A ≫ pullback.fst p A.u = A.v ≫ r := pullback.lift_fst _ _ _
lemma cr_snd (A : Sq (r ≫ p)) : cr r p A ≫ pullback.snd p A.u = A.r := pullback.lift_snd _ _ _
abbrev sqB (A : Sq (r ≫ p)) : Sq p := Sq.of p A.u
def sqC (A : Sq (r ≫ p)) : Sq r :=
  ⟨pullback p A.u, A.V, pullback.fst p A.u, A.v, cr r p A,
    IsPullback.of_bot (by rw [cr_snd]; exact A.pb) (cr_fst r p A).symm (IsPullback.of_hasPullback p A.u)⟩
variable {r p}
def mid {A A' : Sq (r ≫ p)} (t : A.To A') : pullback p A.u ⟶ pullback p A'.u :=
  pullback.lift (pullback.fst p A.u) (pullback.snd p A.u ≫ t.g)
    (by rw [Category.assoc, t.hu]; exact pullback.condition)
lemma mid_fst {A A' : Sq (r ≫ p)} (t : A.To A') : mid t ≫ pullback.fst p A'.u = pullback.fst p A.u :=
  pullback.lift_fst _ _ _
lemma mid_snd {A A' : Sq (r ≫ p)} (t : A.To A') :
    mid t ≫ pullback.snd p A'.u = pullback.snd p A.u ≫ t.g := pullback.lift_snd _ _ _
def toB {A A' : Sq (r ≫ p)} (t : A.To A') : (sqB r p A).To (sqB r p A') :=
  ⟨t.g, mid t, t.hu, mid_fst t, mid_snd t⟩
def toC {A A' : Sq (r ≫ p)} (t : A.To A') : (sqC r p A).To (sqC r p A') :=
  ⟨mid t, t.k, mid_fst t, by
      have := t.hv
      exact this, by
      change t.k ≫ cr r p A' = cr r p A ≫ mid t
      apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, cr_fst, mid_fst, cr_fst, ← Category.assoc, t.hv]
      · rw [Category.assoc, Category.assoc, cr_snd, mid_snd, ← Category.assoc, cr_snd, t.hr]⟩
variable (r p)
def comp0 {R₁ R₂ R₃ : Type} [CommRing R₁] [CommRing R₂] [CommRing R₃] {F : Shv R₁} {G : Shv R₂} {H : Shv R₃}
    (a : Fam0 r F G) (b : Fam0 p G H) : Fam0 (r ≫ p) F H where
  app A := (b.app (sqB r p A)).comp (a.app (sqC r p A))
  nat {A A'} t x := by
    have h1 := b.nat (toB t) (a.app (sqC r p A') x)
    have h2 := a.nat (toC t) x
    exact h1.trans (congrArg (b.app (sqB r p A)) h2)
end UpperTheory.Gal.TranscendenceTraces.FamilyComposition


