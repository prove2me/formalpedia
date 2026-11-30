-- Prove2me | Definitions.hex_43.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_CmHostBarHalfIntegerGenerator
-- name    : Development_AbelianVarietyTheory_Definitions_CMLattices_CmHostBarHalfIntegerGenerator
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T11:02:04.169969+00:00
-- url     : https://prove2.me/theorems/43f40fc3-90c3-458c-b8ef-308a6ba791bc
-- title:
--   Cm Host Bar Half Integer Generator
-- statement:
--   Definitions and structural lemmas for Cm Host Bar Half Integer Generator, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/CMLattices/CmHostBarHalfIntegerGenerator.lean

import Mathlib
import Definitions.hex_24.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsDiffOf
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Theorems.hex_63.hex_ca.Thm_GlobalTheory_HasUnitLeadingExpansion_one
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul


set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
noncomputable section
namespace GlobalTheory.CM.Test
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {D : Datum H} {ε : ℤˣ} {h : D.La → D.La → OK H}
variable {K : Type} [Field K] [NumberField K]
def objOfPure {ρ : 𝓞 K} (σ₁ : K →+* ℂ) (hs : Splits E K) (hρ : ρ ^ 2 = -(H.d : 𝓞 K)) (A : Bool → PAT H (Sp (𝓞 K)))
    (h₁ : HasType H (A true).t.act ρ 1 0) (h₂ : HasType H (A false).t.act ρ 0 1) : CMObj H K ρ σ₁ 1 0 where
  split := hs
  ρ_sq := hρ
  A := A
  B := A true
  typeP := h₁
  typeM := h₂
  typeB := h₁
  hh _ := 1
  φ j := match j with
    | .inl _ => 𝟙 _
    | .inr i => i.elim0
  lin j := match j with
    | .inl _ => Serre.IsLinearHom.id _
    | .inr i => i.elim0
  onto y := ⟨fun j => match j with
    | .inl _ => y
    | .inr i => i.elim0, by
      show y = (y ≫ 𝟙 _) * 1
      simp⟩
  weil j := match j with
    | .inl _ => fun n x y c _ _ _ => by rw [OAct.one]; rfl
    | .inr i => i.elim0
end GlobalTheory.CM.Test
end


