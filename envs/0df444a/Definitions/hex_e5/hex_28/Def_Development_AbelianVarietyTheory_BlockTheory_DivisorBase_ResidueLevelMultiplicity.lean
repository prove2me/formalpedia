-- Prove2me | Definitions.hex_e5.hex_28.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ResidueLevelMultiplicity
-- name    : Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ResidueLevelMultiplicity
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T03:55:19.286101+00:00
-- url     : https://prove2.me/theorems/e5281a8c-ea94-5d4f-90da-30630041863c
-- title:
--   Residue Level Multiplicity
-- statement:
--   Definitions and structural lemmas for Residue Level Multiplicity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/ResidueLevelMultiplicity.lean

import Mathlib
import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
import Definitions.hex_97.hex_96.Def_Formalism_LocalToGlobal_Divisibility_GoodPartHermitianSpec
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.ResidueLevelMultiplicity
open Formalism.L2.DIV GlobalTheory.FinGL NumberField
variable {E : Type} [Field E] [NumberField E]
abbrev resField (PP : Pl E) : Field (kP PP) :=
  haveI := PP.isMaximal
  Ideal.Quotient.field PP.asIdeal
theorem finite_res (PP : Pl E) : Finite (kP PP) :=
  Ideal.finiteQuotientOfFreeOfNeBot PP.asIdeal PP.ne_bot
theorem finite_boundedLevelClassGroupFamily (Pg : Finset (Pl E)) (r : ℕ) : Finite (G0 Pg r) := by
  haveI := fun PP : Pl E => finite_res PP
  infer_instance
def IsParCuspChar (F : Type) [Field F] (r : ℕ) (θ : GL (Fin r) F → ℂ) : Prop :=
  ∃ (b : Fin r → ℕ) (d : ℕ) (σ : Representation ℂ (blockTri (κ := F) b) (Fin d → ℂ)),
    IsCuspDatum b σ ∧ ∀ g, θ g = LinearMap.trace ℂ _ (parInd b σ g)
def IsProdParCusp {K : Type} [Field K] (s : K →+* ℂ) (Pg : Finset (Pl E)) (r : ℕ) (χ : G0 Pg r → K) : Prop :=
  ∃ θ : ∀ PP : ↥Pg, GL (Fin r) (kP PP.1) → ℂ,
    (∀ PP : ↥Pg, @IsParCuspChar (kP PP.1) (resField PP.1) r (θ PP)) ∧
      ∀ g : G0 Pg r, s (χ g) = ∏ PP : ↥Pg, θ PP (g PP)
def lvlMult {K : Type} [Field K] {Pg : Finset (Pl E)} {r : ℕ} (P : LevelP Pg r K) (χ : G0 Pg r → K) : K :=
  haveI := finite_boundedLevelClassGroupFamily Pg r
  haveI : Fintype P.H := Fintype.ofFinite P.H
  (Nat.card P.H : K)⁻¹ * ∑ h : P.H, χ (h : G0 Pg r) * (((P.chi h)⁻¹ : Kˣ) : K)
def nbar (Pg : Finset (Pl E)) (k : ℕ) : ℕ := ∏ PP ∈ Pg, Nat.card (kP PP) ^ k
def MultNear {K : Type} [Field K] {Pg : Finset (Pl E)} {r : ℕ} (P : LevelP Pg r K) (χ : G0 Pg r → K)
    (N : ℕ) (δ : ℝ) : Prop :=
  ∃ n : ℕ, lvlMult P χ = (n : K) ∧ |(n : ℝ) - (N : ℝ)| ≤ δ * (N : ℝ)
def MultPsharp : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] (K : Type) [Field K] [CharZero K] (s : K →+* ℂ)
    (Pg : Finset (Pl E)) (f g r ρ k : ℕ) (ψ : ∀ PP : Pl E, AddChar (kP PP) K),
    1 ≤ k → r = k + 2 * ρ + 1 → Pg.card = 2 * f → 0 < g → 4 * f * r ≤ g →
    (∀ PP ∈ Pg, g ≤ Nat.card (kP PP)) → IsGenericPsi Pg ψ →
    ∀ χ : G0 Pg r → K, IsProdParCusp s Pg r χ →
      MultNear (PsharpSym Pg r ρ k ψ) χ (nbar Pg k) (8 * (f : ℝ) * r / g) ∧
      MultNear (Psharp Pg r k ψ) χ (nbar Pg k) (8 * (f : ℝ) * r / g)
end GlobalTheory.IndefiniteRowSideFullHecke.ResidueLevelMultiplicity


