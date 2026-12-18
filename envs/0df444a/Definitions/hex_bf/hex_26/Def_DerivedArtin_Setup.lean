-- Prove2me | Definitions.hex_bf.hex_26.Def_DerivedArtin_Setup
-- name    : DerivedArtin_Setup
-- status  : Definition
-- author  : @LG
-- created : 2026-12-17T22:33:35.244707+00:00
-- url     : https://prove2.me/theorems/bf2686e5-8c24-5c95-80c6-55a69177b5ac
-- title:
--   Derived Artin representability setup
-- statement:
--   The setup for Lurie's derived Artin representability theorem: a base Noetherian ring R (Mathlib CommRing, IsNoetherianRing), the category of simplicial commutative R-algebras, a space-valued moduli functor F, the six Artin conditions (almost of finite presentation, etale sheaf, infinitesimal cohesiveness, nilcompleteness, effectivity, cotangent complex) as predicates tied to F, representability by a derived stack almost of finite presentation, and non-vacuity. The genuine SCR/infinity-category/derived-stack machinery is the campaign's work; this is the non-vacuous interface.
-- source:
--   https://dspace.mit.edu/bitstreams/183aba7c-c2ac-4453-9430-02c3ca4263d5/download

import Mathlib

namespace DerivedArtin

/-- The setup for the derived Artin representability theorem (Lurie, Derived Algebraic Geometry,
Thm 7.5.1). A base Noetherian ring R, the category of simplicial commutative R-algebras, a
space-valued moduli functor F, the six Artin conditions as predicates tied to F, and
representability by a derived stack almost of finite presentation. Non-vacuity is required.
The genuine simplicial-commutative-ring / infinity-category / derived-stack machinery is the
campaign's work; this is the non-vacuous interface. -/
structure Setup where
  R : Type
  [commRing : CommRing R]
  [noetherian : IsNoetherianRing R]
  /-- The category of simplicial commutative R-algebras (test objects). -/
  Alg : Type
  /-- The target infinity-category of spaces. -/
  Space : Type
  /-- The moduli functor, preserving weak homotopy equivalences. -/
  F : Alg → Space
  /-- (1) almost of finite presentation: commutes with filtered colimits up to homotopy. -/
  almostFP : Prop
  /-- (2) etale sheaf. -/
  etaleSheaf : Prop
  /-- (3) infinitesimal cohesiveness: preserves certain homotopy pullbacks. -/
  infinitesimalCohesive : Prop
  /-- (4) nilcomplete. -/
  nilcomplete : Prop
  /-- (5) effectivity of formal deformations over complete local Noetherian rings. -/
  effective : Prop
  /-- (6) existence of a cotangent complex (finitely generated tangent modules). -/
  hasCotangentComplex : Prop
  /-- Representable by a derived stack almost of finite presentation over R. -/
  representable : Prop
  /-- Non-vacuity: the test-object category is nonempty. -/
  algNonempty : Nonempty Alg

end DerivedArtin


