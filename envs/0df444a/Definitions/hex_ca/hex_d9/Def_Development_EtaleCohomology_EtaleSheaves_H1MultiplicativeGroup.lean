-- Prove2me | Definitions.hex_ca.hex_d9.Def_Development_EtaleCohomology_EtaleSheaves_H1MultiplicativeGroup
-- name    : Development_EtaleCohomology_EtaleSheaves_H1MultiplicativeGroup
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T19:25:50.867419+00:00
-- url     : https://prove2.me/theorems/cad9e8df-4d2c-56fc-8712-fb4cc8b2f0da
-- title:
--   H1 Multiplicative Group
-- statement:
--   Definitions and structural lemmas for H1 Multiplicative Group, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/H1MultiplicativeGroup.lean

import Definitions.hex_ee.hex_5a.Def_Development_EtaleCohomology_EtaleSheaves_LeafKumCut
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
namespace LateralTheory.E.H1MultiplicativeGroup
structure Cov (A : Type) [CommRing A] where

  B : Type
  [cr : CommRing B]
  [alg : Algebra A B]
  [et : Algebra.Etale A B]
  [ff : Module.FaithfullyFlat A B]
attribute [instance] Cov.cr Cov.alg Cov.et Cov.ff
def kerH (A : Type) [CommRing A] (U : Cov A) : AddSubgroup (H ℤ (sp A) Gm 1) :=
  (pull ℤ (spMap (algebraMap A U.B)) Gm 1).ker
def kerP (A : Type) [CommRing A] (U : Cov A) : AddSubgroup (Additive (CommRing.Pic A)) :=
  (CommRing.Pic.mapAlgebra A U.B).toAdditive.ker
def LeafKill : Prop := Hyps → ∀ (A : Type) [CommRing A] (x : H ℤ (sp A) Gm 1), ∃ U : Cov A, x ∈ kerH A U
def LeafTriv : Prop := ∀ (A : Type) [CommRing A] (c : Additive (CommRing.Pic A)), ∃ U : Cov A, c ∈ kerP A U
def LeafRefine : Prop := ∀ (A : Type) [CommRing A] (U V : Cov A), ∃ W : Cov A,
  Nonempty (U.B →ₐ[A] W.B) ∧ Nonempty (V.B →ₐ[A] W.B)
def LeafDesc : Prop := Hyps → ∀ (A : Type) [CommRing A], ∃ e : ∀ U : Cov A, kerH A U ≃+ kerP A U,
  ∀ (U V : Cov A) (_g : U.B →ₐ[A] V.B) (x : H ℤ (sp A) Gm 1) (hU : x ∈ kerH A U) (hV : x ∈ kerH A V),
    (e U ⟨x, hU⟩ : Additive (CommRing.Pic A)) = e V ⟨x, hV⟩
end LateralTheory.E.H1MultiplicativeGroup


