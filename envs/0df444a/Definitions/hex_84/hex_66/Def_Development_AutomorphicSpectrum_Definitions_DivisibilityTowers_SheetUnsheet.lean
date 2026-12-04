-- Prove2me | Definitions.hex_84.hex_66.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_SheetUnsheet
-- name    : Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_SheetUnsheet
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T10:26:00.47686+00:00
-- url     : https://prove2.me/theorems/84669095-144d-5b1d-b3e5-ce37c4b7fc1c
-- title:
--   Sheet Unsheet
-- statement:
--   Definitions and structural lemmas for Sheet Unsheet, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/DivisibilityTowers/SheetUnsheet.lean

import Mathlib
import Definitions.hex_31.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsClosedImmersionGenericPoint
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts
namespace GlobalTheory.CompanionTheory.Ar.BaseZ
variable {k : Type} [CommRing k] {X : Scheme.{0}}
def sheet {p : X ⟶ Sp k} {σ : k →+* ℂ} (t : X ⟶ Sp ℤ) (τ : ℤ →+* ℂ) (y : CxPts p σ) : CxPts t τ :=
  ⟨y.1, specZIsTerminal.hom_ext _ _⟩
def emb (p : X ⟶ Sp k) {t : X ⟶ Sp ℤ} {τ : ℤ →+* ℂ} (y : CxPts t τ) : k →+* ℂ :=
  (Spec.preimage (y.1 ≫ p)).hom
def unsheet (p : X ⟶ Sp k) {t : X ⟶ Sp ℤ} {τ : ℤ →+* ℂ} (y : CxPts t τ) : CxPts p (emb p y) :=
  ⟨y.1, (Spec.map_preimage (y.1 ≫ p)).symm⟩
def WOver {p : X ⟶ Sp k} {t : X ⟶ Sp ℤ} {τ : ℤ →+* ℂ} {B : LB X} (φ : ∀ σ : k →+* ℂ, Weight p σ B)
    (ψ : Weight t τ B) : Prop :=
  ∀ (σ : k →+* ℂ) (i : B.ι) (y : CxPts p σ), y ∈ ptsIn p σ (B.U i) → ψ.φ i (sheet t τ y) = (φ σ).φ i y
def wZ {p : X ⟶ Sp k} (L : HermLB p) (t : X ⟶ Sp ℤ) (τ : ℤ →+* ℂ) : Weight t τ L.B where
  isLB := L.isLB
  φ i y := (L.φ (emb p y)).φ i (unsheet p y)
  trans i j y hi hj := (L.φ (emb p y)).trans i j (unsheet p y) hi hj
def toZ {p : X ⟶ Sp k} (L : HermLB p) (t : X ⟶ Sp ℤ) (hc : ∀ τ, (wZ L t τ).IsCInf) : HermLB t where
  B := L.B
  isLB := L.isLB
  φ τ := wZ L t τ
  cInf := hc
  conj _ _ i y y' h hy := L.conj _ _ i (unsheet p y) (unsheet p y') h hy
end GlobalTheory.CompanionTheory.Ar.BaseZ


