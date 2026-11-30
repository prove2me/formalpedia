-- Prove2me | Definitions.hex_20.hex_46.Def_Development_EtaleCohomology_EtaleSheaves_LocSecPf
-- name    : Development_EtaleCohomology_EtaleSheaves_LocSecPf
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T19:35:56.425181+00:00
-- url     : https://prove2.me/theorems/2046b874-1e4a-591c-bd86-3ef912a904dc
-- title:
--   Loc Sec Pf
-- statement:
--   Definitions and structural lemmas for Loc Sec Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocSecPf.lean

import Definitions.hex_5b.hex_5f.Def_Development_EtaleCohomology_EtaleSheaves_LeafLocPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4 CochainComplex CochainComplex.HomComplex
namespace LateralTheory.E.LocSecPf
abbrev pt (R : Type) [CommRing R] (X : Scheme.{0}) : Cx R :=
  (HomologicalComplex.single (Shv R) (ComplexShape.up ℤ) 0).obj ((free R).obj (yoneda.obj X))
def LocSecA : Prop := ∀ (R : Type) [CommRing R] (X : Scheme.{0}) (F : Shv R) (n : ℤ),
  Nonempty (H R (sch.obj X) F n ≃+ CohomologyClass (pt R X) (res R F) n)
def LocSecB : Prop := ∀ (R : Type) [CommRing R] (X : Scheme.{0}) (F : Shv R) (n : ℤ),
  Nonempty (CohomologyClass (pt R X) (res R F) n ≃+ (LateralTheory.E.LeafLocPf.secCx F X).homology n)
end LateralTheory.E.LocSecPf


