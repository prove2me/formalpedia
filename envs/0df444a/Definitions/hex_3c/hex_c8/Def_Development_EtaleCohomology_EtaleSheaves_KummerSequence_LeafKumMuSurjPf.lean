-- Prove2me | Definitions.hex_3c.hex_c8.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuSurjPf
-- name    : Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuSurjPf
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T21:29:33.709825+00:00
-- url     : https://prove2.me/theorems/3cc8cb6b-1d01-51f3-b0a9-7e2152b36a6b
-- title:
--   Leaf Kum Mu Surj Pf
-- statement:
--   Definitions and structural lemmas for Leaf Kum Mu Surj Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/LeafKumMuSurjPf.lean

import Definitions.hex_ca.hex_a4.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuUnitsPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4 LateralTheory.E.H2CurveOrder.LeafKumMuUnitsPf
namespace LateralTheory.E.H2CurveOrder.LeafKumMuSurjPf
def LeafKumMuSurjLoc : Prop := ∀ (q : ℕ) [NeZero q] (B : Type) [CommRing B], IsUnit (q : B) →
  ∀ κ : (restr (Int.castRingHom (ZMod q))).obj (tw q 1) ⟶ Gm, Gen q κ →
    ∀ U : Scheme.{0}, Nonempty (Sx (sp B) 0 U) →
      ∀ s : Sec Gm U, Sec.map (LateralTheory.E.H2CurveOrder.LeafKumSeqPf.powGm q) s = 0 →
        ∃ S ∈ Scheme.etaleTopology U, ∀ ⦃V : Scheme.{0}⦄ (f : V ⟶ U), S f → ∃ t, Sec.map κ t = Sec.res f s
def LeafKumMuSurjInj : Prop := LeafKumMuInj
def LeafKumMuSurjUnit : Prop := ∀ (q : ℕ) (U : Scheme.{0}) (s : Sec Gm U),
  Sec.map (LateralTheory.E.H2CurveOrder.LeafKumSeqPf.powGm q) s = 0 →
    ∃ S ∈ Scheme.etaleTopology U, ∀ ⦃V : Scheme.{0}⦄ (f : V ⟶ U), S f →
      ∃ u : (Γ(V, ⊤))ˣ, u ^ q = 1 ∧ Sec.res f s = (ofRings.sec unitsF V ⟨Additive.ofMul u⟩ : Sec Gm V)
def LeafKumMuSurjRoot : Prop := ∀ (q : ℕ) [NeZero q] (B : Type) [CommRing B], IsUnit (q : B) →
  ∀ κ : (restr (Int.castRingHom (ZMod q))).obj (tw q 1) ⟶ Gm, Gen q κ →
    ∀ U : Scheme.{0}, Nonempty (Sx (sp B) 0 U) → ∀ u : (Γ(U, ⊤))ˣ, u ^ q = 1 →
      ∃ S ∈ Scheme.etaleTopology U, ∀ ⦃V : Scheme.{0}⦄ (f : V ⟶ U), S f →
        ∃ t, Sec.map κ t = Sec.res f (ofRings.sec unitsF U ⟨Additive.ofMul u⟩ : Sec Gm U)
def LeafKumMuSurjPrim : Prop := ∀ (q : ℕ) [NeZero q] (B : Type) [CommRing B], IsUnit (q : B) →
  ∀ U : Scheme.{0}, Nonempty (Sx (sp B) 0 U) →
    ∃ S ∈ Scheme.etaleTopology U, ∀ ⦃V : Scheme.{0}⦄ (f : V ⟶ U), S f → Nonempty (Prim q Γ(V, ⊤))
def LeafKumMuSurjPow : Prop := ∀ (q : ℕ) [NeZero q] (U : Scheme.{0}) (ζ : Prim q Γ(U, ⊤)) (u : (Γ(U, ⊤))ˣ), u ^ q = 1 →
  ∃ S ∈ Scheme.etaleTopology U, ∀ ⦃V : Scheme.{0}⦄ (f : V ⟶ U), S f →
    ∃ a : ℕ, (Scheme.Γ.map f.op).hom (u : Γ(U, ⊤)) = ((Scheme.Γ.map f.op).hom ζ.1) ^ a
end LateralTheory.E.H2CurveOrder.LeafKumMuSurjPf


