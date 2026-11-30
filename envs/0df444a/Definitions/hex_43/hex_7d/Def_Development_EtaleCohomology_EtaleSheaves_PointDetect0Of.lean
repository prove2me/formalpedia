-- Prove2me | Definitions.hex_43.hex_7d.Def_Development_EtaleCohomology_EtaleSheaves_PointDetect0Of
-- name    : Development_EtaleCohomology_EtaleSheaves_PointDetect0Of
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T19:43:56.209077+00:00
-- url     : https://prove2.me/theorems/437dc480-70f0-5cb7-9573-2fcc6f2ec2e7
-- title:
--   Point Detect0 Of
-- statement:
--   Definitions and structural lemmas for Point Detect0 Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PointDetect0Of.lean

import Definitions.hex_2f.hex_8d.Def_Development_EtaleCohomology_EtaleSheaves_LeafLocStalkPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4
namespace LateralTheory.E.PointDetect0Pf
def SecDetect : Prop := ∀ (q : ℕ) [NeZero q] (X : Scheme.{0}) (i : ℤ) (s : Sec (tw q i) X),
  (∀ (A : Type) [CommRing A] (t : Sp A ⟶ X), SH A → IsUnit (q : A) → Sec.res t s = 0) → s = 0
def NbhdKillGood : Prop := ∀ (q : ℕ) [NeZero q] (X : Scheme.{0}) (i : ℤ) (s : Sec (tw q i) X) (x : X),
  IsUnit (q : X.residueField x) →
  (∀ (A : Type) [CommRing A] (t : Sp A ⟶ X), SH A → IsUnit (q : A) → Sec.res t s = 0) →
  ∃ (U : Scheme.{0}) (g : U ⟶ X), Etale g ∧ x ∈ Set.range g.base ∧ Sec.res g s = 0
def NbhdKillBad : Prop := ∀ (q : ℕ) [NeZero q] (X : Scheme.{0}) (i : ℤ) (s : Sec (tw q i) X) (x : X),
  ¬ IsUnit (q : X.residueField x) →
  ∃ (U : Scheme.{0}) (g : U ⟶ X), Etale g ∧ x ∈ Set.range g.base ∧ Sec.res g s = 0
def EtSep : Prop := ∀ (R : Type) [CommRing R] (F : Shv R) (X : Scheme.{0}) (s : Sec F X),
  (∀ x : X, ∃ (U : Scheme.{0}) (g : U ⟶ X), Etale g ∧ x ∈ Set.range g.base ∧ Sec.res g s = 0) → s = 0
end LateralTheory.E.PointDetect0Pf


