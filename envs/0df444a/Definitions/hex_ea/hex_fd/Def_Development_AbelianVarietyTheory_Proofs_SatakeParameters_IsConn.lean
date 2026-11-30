-- Prove2me | Definitions.hex_ea.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsConn
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsConn
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T19:59:44.964309+00:00
-- url     : https://prove2.me/theorems/eafdadbd-3a80-5936-b0ed-78d3149f23d0
-- title:
--   Is Conn
-- statement:
--   Definitions and structural lemmas for Is Conn, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsConn.lean

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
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
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
namespace GlobalTheory.EtC.Bock
variable (Q q : ℕ) (hq : q ∣ Q) (i : ℤ)
def IsRed (φ : tw Q i ⟶ (restr (ZMod.castHom hq (ZMod q))).obj (tw q i)) : Prop :=
  ∀ (U : Scheme.{0}) (ζ : Prim Q Γ(U, ⊤)) (ξ : Prim q Γ(U, ⊤)), ξ.1 = ζ.1 ^ (Q / q) →
    Sec.map φ (twGen i ζ) = (show Sec ((restr (ZMod.castHom hq (ZMod q))).obj (tw q i)) U from twGen i ξ)
def redS : tw Q i ⟶ (restr (ZMod.castHom hq (ZMod q))).obj (tw q i) := pick (IsRed Q q hq i)
def IsIncl (φ : (restr (ZMod.castHom hq (ZMod q))).obj (tw q i) ⟶ tw Q i) : Prop :=
  ∀ (U : Scheme.{0}) (ζ : Prim Q Γ(U, ⊤)) (ξ : Prim q Γ(U, ⊤)), ξ.1 = ζ.1 ^ (Q / q) →
    Sec.map φ (show Sec ((restr (ZMod.castHom hq (ZMod q))).obj (tw q i)) U from twGen i ξ) = (Q / q) • twGen i ζ
def inclS : (restr (ZMod.castHom hq (ZMod q))).obj (tw q i) ⟶ tw Q i := pick (IsIncl Q q hq i)
def inc (E : Spc) (n : ℤ) : Ht q E n i →+ Ht Q E n i :=
  (HK.post (ZMod Q) ((chains (ZMod Q)).obj E) (inclS Q q hq i) n).comp (restrH (ZMod.castHom hq (ZMod q)) E (tw q i) n)
def IsConn {R : Type} [CommRing R] (S : ShortComplex (Shv R)) (z : Cocycle (res R S.X₃) (res R S.X₁) 1) (s : ℤˣ) : Prop :=
  ∀ (φ : S.X₂ ⟶ (res R S.X₁).X 0) (ψ : S.X₃ ⟶ (res R S.X₁).X 1),
    S.f ≫ φ = resι R S.X₁ → S.g ≫ ψ = φ ≫ (res R S.X₁).d 0 1 →
    ∀ w : Cocycle (sgl S.X₃) (res R S.X₁) 1, sglι S.X₃ ≫ w.1.v 0 1 (zero_add 1) = ψ →
      CohomologyClass.mk (zcomp (Cocycle.ofHom (resAug S.X₃)) z (zero_add 1)) = s • CohomologyClass.mk w
end GlobalTheory.EtC.Bock
end


