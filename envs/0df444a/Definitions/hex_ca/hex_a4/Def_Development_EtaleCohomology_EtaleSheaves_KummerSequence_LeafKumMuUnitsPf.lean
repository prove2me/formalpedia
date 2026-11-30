-- Prove2me | Definitions.hex_ca.hex_a4.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuUnitsPf
-- name    : Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuUnitsPf
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T21:28:20.011967+00:00
-- url     : https://prove2.me/theorems/caa41f63-3c06-551a-a1af-d09912c4d3e0
-- title:
--   Leaf Kum Mu Units Pf
-- statement:
--   Definitions and structural lemmas for Leaf Kum Mu Units Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/LeafKumMuUnitsPf.lean

import Definitions.hex_e0.hex_3f.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuPf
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
namespace LateralTheory.E.H2CurveOrder.LeafKumMuUnitsPf
def Gen (q : ℕ) (κ : (restr (Int.castRingHom (ZMod q))).obj (tw q 1) ⟶ Gm) : Prop :=
  ∀ (U : Scheme.{0}) (ζ : Prim q Γ(U, ⊤)) (u : (Γ(U, ⊤))ˣ), (u : Γ(U, ⊤)) = ζ.1 →
    Sec.map κ (U := U) (twGen 1 ζ) = (ofRings.sec unitsF U ⟨Additive.ofMul u⟩ : Sec Gm U)
def LeafKumMuMap : Prop := ∀ (q : ℕ) [NeZero q] (B : Type) [CommRing B], IsUnit (q : B) →
  ∃ κ : (restr (Int.castRingHom (ZMod q))).obj (tw q 1) ⟶ Gm, κ ≫ LateralTheory.E.H2CurveOrder.LeafKumSeqPf.powGm q = 0 ∧ Gen q κ
def LeafKumMuInj : Prop := ∀ (q : ℕ) [NeZero q] (B : Type) [CommRing B], IsUnit (q : B) →
  ∀ κ : (restr (Int.castRingHom (ZMod q))).obj (tw q 1) ⟶ Gm, Gen q κ →
    ∀ U : Scheme.{0}, Nonempty (Sx (sp B) 0 U) → Function.Injective (Sec.map κ (U := U))
def LeafKumMuSurj : Prop := ∀ (q : ℕ) [NeZero q] (B : Type) [CommRing B], IsUnit (q : B) →
  ∀ κ : (restr (Int.castRingHom (ZMod q))).obj (tw q 1) ⟶ Gm, Gen q κ →
    ∀ U : Scheme.{0}, Nonempty (Sx (sp B) 0 U) →
      ∀ s : Sec Gm U, Sec.map (LateralTheory.E.H2CurveOrder.LeafKumSeqPf.powGm q) s = 0 → ∃ t, Sec.map κ t = s
end LateralTheory.E.H2CurveOrder.LeafKumMuUnitsPf


