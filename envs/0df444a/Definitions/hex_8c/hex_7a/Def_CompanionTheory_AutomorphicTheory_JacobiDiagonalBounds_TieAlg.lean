-- Prove2me | Definitions.hex_8c.hex_7a.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieAlg
-- name    : CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieAlg
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T03:42:58.409934+00:00
-- url     : https://prove2.me/theorems/8c7afe0b-56e7-4ed8-86fc-7ee2a467bc2a
-- title:
--   Tie Alg
-- statement:
--   Definitions and structural lemmas for Tie Alg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/TieAlg.lean

import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.FourierDecayAlt.P.NormalFormRelations
open Matrix Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr
noncomputable section
structure SRel (A A' : Type) [Ring A] [StarRing A] [Algebra ℂ A] [Ring A'] [StarRing A'] [Algebra ℂ A'] where
  r : A → A' → Prop
  zero : r 0 0
  one : r 1 1
  add : ∀ {a a' b b'}, r a a' → r b b' → r (a + b) (a' + b')
  mul : ∀ {a a' b b'}, r a a' → r b b' → r (a * b) (a' * b')
  smul : ∀ (c : ℂ) {a a'}, r a a' → r (c • a) (c • a')
  star : ∀ {a a'}, r a a' → r (star a) (star a')
namespace SRel
variable {A A' : Type} [Ring A] [StarRing A] [Algebra ℂ A] [Ring A'] [StarRing A'] [Algebra ℂ A'] (R : SRel A A')
def InvClosed : Prop :=
  ∀ a a' b b', R.r a a' → a * b = 1 → b * a = 1 → a' * b' = 1 → b' * a' = 1 → R.r b b'
variable {R}
theorem neg {a a'} (h : R.r a a') : R.r (-a) (-a') := by
  have := R.smul (-1) h
  rwa [neg_one_smul, neg_one_smul] at this
theorem sub {a a' b b'} (h : R.r a a') (h' : R.r b b') : R.r (a - b) (a' - b') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact R.add h (neg h')
theorem sum {ι : Type} (s : Finset ι) {f : ι → A} {f' : ι → A'} (h : ∀ i ∈ s, R.r (f i) (f' i)) :
    R.r (∑ i ∈ s, f i) (∑ i ∈ s, f' i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using R.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact R.add (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
theorem ite (p : Prop) [Decidable p] {a a' b b'} (h : R.r a a') (h' : R.r b b') :
    R.r (if p then a else b) (if p then a' else b') := by
  split_ifs; exacts [h, h']
variable (R)
def mat (n : Type) [Fintype n] [DecidableEq n] : SRel (Matrix n n A) (Matrix n n A') where
  r M M' := ∀ i j, R.r (M i j) (M' i j)
  zero _ _ := R.zero
  one i j := by rw [Matrix.one_apply, Matrix.one_apply]; exact ite _ R.one R.zero
  add h h' i j := R.add (h i j) (h' i j)
  mul h h' i j := by
    rw [Matrix.mul_apply, Matrix.mul_apply]; exact sum _ fun k _ => R.mul (h i k) (h' k j)
  smul c _ _ h i j := R.smul c (h i j)
  star h i j := by rw [Matrix.star_apply, Matrix.star_apply]; exact R.star (h j i)
variable {R}
variable {S : Type} [Fintype S] [DecidableEq S]
theorem io {x : A} {x' : A'} (h : R.r x x') : (R.mat (Ix S)).r (Wd.io x) (Wd.io x') := fun i j => by
  simp only [Wd.io, Matrix.scalar_apply, Matrix.diagonal_apply]; exact ite _ h R.zero
def Site (σ : Wd.Site A) (σ' : Wd.Site A') : Prop := R.r σ.p σ'.p ∧ R.r σ.c σ'.c ∧ R.r σ.ci σ'.ci
end SRel
section frames
variable {A A' : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Ring A'] [StarRing A'] [Algebra ℂ A']
  [StarModule ℂ A'] {S : Type} [Fintype S] [DecidableEq S] {r : ℕ}
structure FnRel (R : SRel A A') (L : LevelData A r) (L' : LevelData A' r) : Prop where
  ζ : R.r L.ζ L'.ζ
  ζi : R.r L.ζi L'.ζi
  ζb : R.r L.ζb L'.ζb
  ζbi : R.r L.ζbi L'.ζbi
  GG : R.r L.GG L'.GG
  GGi : R.r L.GGi L'.GGi
structure FrRel (R : SRel A A') (I : Set ℂ) (f : FrameData S A) (f' : FrameData S A') : Prop where
  inv : f.inv = f'.inv
  sub : f.inv ⊆ I
  q : f.q = f'.q
  N : f.N = f'.N
  TT : ∀ Y, star Y = Y → ((R.mat (Ix S)).mat (Fin 2)).r (f.TT Y) (f'.TT Y)
  F : (R.mat (Ix S)).r f.F f'.F
  Fi : (R.mat (Ix S)).r f.Fi f'.Fi
  x : ∀ Y, star Y = Y → (R.mat (Ix S)).r (f.x Y) (f'.x Y)
  xi : ∀ Y, star Y = Y → Y ∈ I → (R.mat (Ix S)).r (f.xi Y) (f'.xi Y)
  c : (R.mat (Ix S)).r f.c f'.c
  ci : (R.mat (Ix S)).r f.ci f'.ci
end frames
end
end Formalism.FourierDecayAlt.P.NormalFormRelations


