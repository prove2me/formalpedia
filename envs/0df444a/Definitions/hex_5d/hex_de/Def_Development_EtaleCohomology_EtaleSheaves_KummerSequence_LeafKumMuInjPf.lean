-- Prove2me | Definitions.hex_5d.hex_de.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuInjPf
-- name    : Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuInjPf
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T21:30:40.599287+00:00
-- url     : https://prove2.me/theorems/5ddeaecf-c21c-4d4a-9373-535405a30c8a
-- title:
--   Leaf Kum Mu Inj Pf
-- statement:
--   Definitions and structural lemmas for Leaf Kum Mu Inj Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/LeafKumMuInjPf.lean

import Definitions.hex_ca.hex_a4.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuUnitsPf
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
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
namespace LateralTheory.E.H2CurveOrder.LeafKumMuInjPf
def ShfSep : Prop := ∀ (R : Type) [CommRing R] (F : Shv R) (U : Scheme.{0}) (y : Sec F U),
  (Loc U fun V g => Sec.res g y = 0) → y = 0
def TwLocGen : Prop := ∀ (q : ℕ) [NeZero q] (U : Scheme.{0}) (y : Sec (tw q 1) U),
  Loc U fun V g => Sec.res g y = 0 ∨ ∃ (ζ : Prim q Γ(V, ⊤)) (c : ℕ), Sec.res g y = c • twGen 1 ζ
def GmSep : Prop := ∀ (V : Scheme.{0}) (u : (Γ(V, ⊤))ˣ),
  (ofRings.sec unitsF V ⟨Additive.ofMul u⟩ : Sec Gm V) = 0 → u = 1
def CycPow : Prop := ∀ (q : ℕ) (A : Type) [CommRing A] (ζ : Prim q A),
  ∃ u : Aˣ, (u : A) = ζ.1 ∧ ∀ c : ℕ, u ^ c = 1 → q ∣ c ∨ Subsingleton A
def EmptySec : Prop := ∀ (R : Type) [CommRing R] (F : Shv R) (V : Scheme.{0}), Subsingleton Γ(V, ⊤) →
  ∀ y : Sec F V, y = 0
def KerGen : Prop := ∀ (q : ℕ) [NeZero q] (κ : (restr (Int.castRingHom (ZMod q))).obj (tw q 1) ⟶ Gm),
  LateralTheory.E.H2CurveOrder.LeafKumMuUnitsPf.Gen q κ → ∀ (V : Scheme.{0}) (ζ : Prim q Γ(V, ⊤)) (c : ℕ),
    Sec.map κ (U := V) (c • twGen 1 ζ) = 0 → (c • twGen 1 ζ : Sec (tw q 1) V) = 0
end LateralTheory.E.H2CurveOrder.LeafKumMuInjPf


