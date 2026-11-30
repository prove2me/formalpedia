-- Prove2me | Definitions.hex_02.hex_09.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_DatEqZero
-- name    : Development_AbelianVarietyTheory_Definitions_SpanningFamilies_DatEqZero
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T16:29:20.396171+00:00
-- url     : https://prove2.me/theorems/02091ff7-82f7-5be6-96d7-08180a140675
-- title:
--   Dat Eq Zero
-- statement:
--   Definitions and structural lemmas for Dat Eq Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SpanningFamilies/DatEqZero.lean

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_3e.hex_34.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClass
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj GlobalTheory.Dict
open scoped Classical
namespace GlobalTheory.ClsVal
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g q0 n : ℕ} {H : Host E} {Dw : Datum H}
  {l : Geo.Tor.Level H} {Xo : Moduli Dw l} {c : Coeff l}
def clsSum (σ : c.F →+* ℂ) (X : Data E r) (hr : X.p0 + q0 = r) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ)
    (idx : Fin g ≃ X.Ψ × Fin r) (eL : LtN Dw n ≃ Harm.Var X.Ψ q0 X.p0 (Fin n)) {l₂ : Geo.Tor.Level H} {Cl : Type}
    [Fintype Cl] (w : Cl → (Fin n → LevQ Dw l₂) → c.F) (La : Cl → GenLat E n) (Nc gam : Cl → ℕ) (vol : c.F)
    (ep : Cl → c.F) (P : Cl → MvPolynomial (LtN Dw n) c.F) (L : Lt E r) (v : TF n g)
    (Y : Cl → (Fin n → LevQ Dw l₂) → Matrix (Fin n) (Fin r) E) (x : Frame X.Ψ r) : ℂ :=
  ∑ k, σ (vol * ((gam k : c.F))⁻¹ * ep k * ((((La k).mIdx (Nc k) r : c.F))⁻¹ *
      ((Nat.card (Fin n → LevQ Dw l₂) : c.F))⁻¹ * ((La k).zCard (Nc k) r : c.F))) *
    thP X hr bas idx (gphi X bas (H.w0 : E) (La k).La L v (fun q => σ (w k q)) (Y k))
      (MvPolynomial.rename eL (MvPolynomial.map σ (P k))) x
def CvIs (d : DeltaDat Xo c n) [Algebra d.c₂.F ℂ] (X : Data E r) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ)
    (idx : Fin g ≃ X.Ψ × Fin r) (e : Fin g ≃ Lt1 Dw) (L : Lt E r) (cv : (Dw.La →ₗ[𝓞 E] (Fin r → E)) → ℂ) : Prop :=
  ∀ x ∈ X.dom, ∀ (y₂ : FrPt d.Xo₂ d.c₂ ℂ) (A : AnFib X bas idx e x L y₂) (mk : Dw.La →ₗ[𝓞 E] (Fin r → E)),
    IsMark d.l₂ L mk → A.Marked mk → evR d.Xo₂ d.c₂ d.cδ y₂ = cv mk
def DatEq (d : DeltaDat Xo c n) (ψ : (LaI Xo c d ≃ₗ[𝓞 E] LaI Xo c d) →* c.Fˣ)
    (w : (Fin n → LevQ Dw d.l₂) → c.F) : Prop :=
  ∀ (s : Sim Dw), s.InGam l d.l₂ → ∀ (kI : LaI Xo c d ≃ₗ[𝓞 E] LaI Xo c d) (σq : LevQ Dw d.l₂ ≃ LevQ Dw d.l₂),
    (∀ a : Dw.La, (Submodule.Quotient.mk (s.f d.l₂.M a) : LaI Xo c d) = kI (Submodule.Quotient.mk a)) →
    (∀ a : Dw.La, σq (Submodule.Quotient.mk a) = Submodule.Quotient.mk (s.f d.l₂.M a)) →
    ∀ q, w (fun b => σq.symm (q b)) = (((ψ kI)⁻¹ : c.Fˣ) : c.F) * w q
def LatsOK (M : ℕ) {Cl : Type} (La : Cl → GenLat E n) (Nc : Cl → ℕ) : Prop :=
  ∀ k, (La k).Unimod ∧ (La k).TrivAt M ∧ (La k).LevOK (Nc k) M
end
end GlobalTheory.ClsVal


