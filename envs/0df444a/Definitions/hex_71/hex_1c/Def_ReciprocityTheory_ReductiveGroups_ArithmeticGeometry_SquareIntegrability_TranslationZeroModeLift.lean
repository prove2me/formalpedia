-- Prove2me | Definitions.hex_71.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TranslationZeroModeLift
-- name    : ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TranslationZeroModeLift
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-02T11:00:23.129517+00:00
-- url     : https://prove2.me/theorems/711cd17a-5001-578e-ba93-301db72a6bb8
-- title:
--   Translation Zero Mode Lift
-- statement:
--   Definitions and structural lemmas for Translation Zero Mode Lift, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/TranslationZeroModeLift.lean

import Definitions.hex_8a.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_QuotientTorusMinimumBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace ReciprocityTheory.ChartRestriction.G.I2
open Complex NumberField
open scoped InnerProductSpace
noncomputable section
namespace Col
variable {E : Type} [Field E] [NumberField E]
def Uq {dim : (E →+* ℂ) → ℕ} (q : ℕ) (a : Vsp dim) (F : Vsp dim → ℂ) : Vsp dim → ℂ :=
  fun v => cexp (q * Real.pi * Hf v a - q * Real.pi * Hf a a / 2) * F (v - a)
def Uh (X : PT E) (q : ℕ) (a : Vsp X.dim) (F : Vsp X.dim → ℂ) : Vsp X.dim → ℂ :=
  fun v => (X.eps a : ℂ) ^ q * Uq q a F v
def F0 {dim : (E →+* ℂ) → ℕ} (I : Submodule ℤ (Vsp dim)) (q : ℕ)
    (β : EuclideanSpace ℂ (Fin (gB (IR I))) → ℂ) : Vsp dim → ℂ :=
  fun v => cexp ((q * Real.pi / 2 : ℂ) * S (IR I) v) * β (wmap (IR I) v)
section F0sec
variable {X : PT E} {I : Submodule ℤ (Vsp X.dim)} {DF : ℕ} {P : Par X DF} (hI : IsSplit P I)
  (hP : Ext.PackingCount) (q : ℕ) {β : EuclideanSpace ℂ (Fin (gB (IR I))) → ℂ}
  (hβ : β ∈ (YB hI hP q).Sec q)
include hI hβ
end F0sec
def NIp (X : PT E) (I : Submodule ℤ (Vsp X.dim)) : Submodule ℤ X.L := (Ip X I).comap X.L.subtype
abbrev Qc (X : PT E) (I : Submodule ℤ (Vsp X.dim)) := X.L ⧸ NIp X I
def Tm (X : PT E) (I : Submodule ℤ (Vsp X.dim)) (q : ℕ) (β : EuclideanSpace ℂ (Fin (gB (IR I))) → ℂ)
    (γ : X.L) : Vsp X.dim → ℂ :=
  Uh X q γ (F0 I q β)
def Tc (X : PT E) (I : Submodule ℤ (Vsp X.dim)) (q : ℕ) (β : EuclideanSpace ℂ (Fin (gB (IR I))) → ℂ)
    (c : Qc X I) : Vsp X.dim → ℂ :=
  Tm X I q β (Quotient.out c)
def sP (X : PT E) (I : Submodule ℤ (Vsp X.dim)) (q : ℕ) (β : EuclideanSpace ℂ (Fin (gB (IR I))) → ℂ)
    (v : Vsp X.dim) : ℂ :=
  ∑' c : Qc X I, Tc X I q β c v
section Tsec
variable {X : PT E} {I : Submodule ℤ (Vsp X.dim)} {DF : ℕ} {P : Par X DF} (hI : IsSplit P I)
  (hP : Ext.PackingCount) (q : ℕ) {β : EuclideanSpace ℂ (Fin (gB (IR I))) → ℂ}
  (hβ : β ∈ (YB hI hP q).Sec q)
include hI hβ
end Tsec
end Col
end
end ReciprocityTheory.ChartRestriction.G.I2


