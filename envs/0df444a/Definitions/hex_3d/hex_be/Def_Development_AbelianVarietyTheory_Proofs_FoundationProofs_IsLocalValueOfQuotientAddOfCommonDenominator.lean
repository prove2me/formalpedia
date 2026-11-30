-- Prove2me | Definitions.hex_3d.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLocalValueOfQuotientAddOfCommonDenominator
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLocalValueOfQuotientAddOfCommonDenominator
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T17:08:28.093233+00:00
-- url     : https://prove2.me/theorems/3dbe4337-08f7-5c34-86cf-231b8d7e0b1c
-- title:
--   Is Local Value Of Quotient Add Of Common Denominator
-- statement:
--   Definitions and structural lemmas for Is Local Value Of Quotient Add Of Common Denominator, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsLocalValueOfQuotientAddOfCommonDenominator.lean

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_7b.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvOfFintype
import Definitions.hex_95.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalSeriesAndDerivUniqueOfCoefficients
import Definitions.hex_93.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegralBasisOfIntegralAlgebraicElements
import Definitions.hex_cf.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalSeriesCongIffCoeffAndIsUnitStatement
import Definitions.hex_55.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPrimitiveExpansionQuotientLevelOneStatement
import Definitions.hex_24.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemTranslationInvariantSubfieldIffExponentsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
namespace GlobalTheory.IoEx
section Val
variable {Ω : Type} [Field Ω] {p : ℕ} [Fact p.Prime] {Ωl : Type} [Field Ωl] [Algebra (O0 p) Ωl]
def IsVal (j : Ω →+* Ωl) (n : ℕ) (ψ : O0 p →+* Ωl) (φ : HahnSeries ℚ Ω) (x : Ωl) : Prop :=
  ∃ x', Ev ψ (fun r : ℤ => j (φ.coeff ((r : ℚ) / (p : ℚ) ^ n))) x x'
def Supp (p n : ℕ) (φ : HahnSeries ℚ Ω) : Prop := ∀ r : ℚ, φ.coeff r ≠ 0 → (r * ((p ^ n : ℕ) : ℚ)).den = 1
variable {j : Ω →+* Ωl} {n : ℕ} {ψ : O0 p →+* Ωl} {T : GlobalTheory.K5.Tower p Ωl}
end Val
section Glob
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
def RS (A : ValuationSubring Ω) (S : Finset Ω) : Subring Ω :=
  A.toSubring ⊓ (IntermediateField.adjoin ℚ (S : Set Ω)).toSubalgebra.toSubring
def Good (X : GlobalTheory.KZ.Tower Ω ε) (A : ValuationSubring Ω) (p n : ℕ) (y a b : X.K) (κ : Ω) (S : Finset Ω) : Prop :=
  κ ≠ 0 ∧ a ∈ KT X (p ^ n) ∧ b ∈ KT X (p ^ n) ∧ y * b = algebraMap Ω X.K κ * a ∧
    ∀ r, (X.exp a).coeff r ∈ RS A S ∧ (X.exp b).coeff r ∈ RS A S
def IsQ (X : GlobalTheory.KZ.Tower Ω ε) (A : ValuationSubring Ω) {p : ℕ} [Fact p.Prime] {Ωl : Type} [Field Ωl]
    [Algebra (O0 p) Ωl] (j : Ω →+* Ωl) (n : ℕ) (ψ : O0 p →+* Ωl) (y : X.K) (v : Ωl) : Prop :=
  ∃ (a b : X.K) (κ : Ω) (S : Finset Ω) (xa xb : Ωl), Good X A p n y a b κ S ∧ IsVal j n ψ (X.exp a) xa ∧
    IsVal j n ψ (X.exp b) xb ∧ xb ≠ 0 ∧ v = j κ * xa / xb
variable [IsAlgClosure ℚ Ω] {X : GlobalTheory.KZ.Tower Ω ε} {A : ValuationSubring Ω} {p : ℕ} [Fact p.Prime]
  {Ωl : Type} [Field Ωl] [Algebra (O0 p) Ωl] {j : Ω →+* Ωl} {n : ℕ} {ψ : O0 p →+* Ωl} {T : GlobalTheory.K5.Tower p Ωl}
end Glob
end GlobalTheory.IoEx


