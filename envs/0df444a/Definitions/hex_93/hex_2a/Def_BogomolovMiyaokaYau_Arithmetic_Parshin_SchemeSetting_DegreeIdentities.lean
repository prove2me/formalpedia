-- Prove2me | Definitions.hex_93.hex_2a.Def_BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_DegreeIdentities
-- name    : BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_DegreeIdentities
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:59:21.837703+00:00
-- url     : https://prove2.me/theorems/932a4941-31d5-5cb4-a2b9-e7b0448af870
-- title:
--   Identities for degrees and frames
-- statement:
--   Asserts facts about frames and wedge quantities for models: frames exist, wedge indices and norms are finite and nonzero, and further relations among them.
-- source:
--   alpo.ge/statements_only, BogomolovMiyaokaYau.lean:201

import Mathlib
import Definitions.hex_92.hex_32.Def_BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_ForModels
import Definitions.hex_ef.hex_b4.Def_BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_IsFrame
import Definitions.hex_19.hex_ee.Def_BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_detDegree

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BogomolovMiyaokaYau
noncomputable section
namespace Arithmetic.Parshin.SchemeSetting
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential MeasureTheory SmoothCurve
open scoped ENNReal NNReal TensorProduct

def DegreeIdentities : Prop := ForModels fun {E} _ _ C _ f i m =>
  (∀ t, Transcendental E t → ∃ (n : ℕ) (ξ : Fin n → GlobalSections C f i m) (s : Fin n → C.field), IsFrame C f i m ξ s t) ∧
  ∀ (n : ℕ) (ξ : Fin n → GlobalSections C f i m) s t (a : ℝ≥0), IsFrame C f i m ξ s t → 0 < a →
    wedgeIndex (𝓞 E) ξ ≠ 0 ∧ wedgeIndex (𝓞 E) ξ = Nat.card (GlobalSections C f i m ⧸ Submodule.span (𝓞 E) (.range ξ)) ∧
    (∀ σ, 0 < wedgeNorm C a σ m s t ∧ wedgeNorm C a σ m s t < ⊤ ∧
      ∀ c ≠ 0, 0 < integral C a σ m s t c ∧ integral C a σ m s t c < ⊤) ∧
    (∀ σ (c : Fin n → E), integral C a σ m s t (fun j => σ (c j)) = a * C.mass σ m (∑ j, c j • s j) t) ∧
    ∀ (ξ' : Fin n → GlobalSections C f i m) s' t', IsFrame C f i m ξ' s' t' →
      detDegree C 1 ξ' s' t' = detDegree C a ξ s t + finrank ℚ E * (n * m / 2 * Real.log a)


