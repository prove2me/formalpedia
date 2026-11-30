-- Prove2me | Definitions.hex_ea.hex_2c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CoefficientSpans_FiniteCoeffSpan
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CoefficientSpans_FiniteCoeffSpan
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T22:01:40.912545+00:00
-- url     : https://prove2.me/theorems/ea2c1c20-9571-5cac-9be1-d13f12d08f8f
-- title:
--   Finite Coeff Span
-- statement:
--   Definitions and structural lemmas for Finite Coeff Span, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/CoefficientSpans/FiniteCoeffSpan.lean

import Definitions.hex_a3.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsSpanFormsNeBot_6dc011777b75f87a
import Definitions.hex_f2.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_InfEmbGrpEq
import Definitions.hex_ba.hex_24.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_FormsFiniteness_FormsFiniteAlt
import Theorems.hex_86.hex_7e.Thm_GroundTheory_Automorphic_AutomorphicForm_IsSmoothKZ_uAction
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
namespace UpperTheory.V.Af.CoefficientSpans
def CharFinite : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (L : Subgroup (AdelicGLn.FiniteAdelicGL K n)),
    IsOpen (L : Set (AdelicGLn.FiniteAdelicGL K n)) →
  ∀ (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (ρ : Representation ℂ (archCompact K n) W)
    (χ : UEnv K n → ℂ),
    FiniteDimensional ℂ (Submodule.span ℂ {φ : archSmooth K n | IsAutomorphicForm φ.1 ∧
      (∀ k ∈ L, ∀ g, φ.1 (g * finEmb K n k) = φ.1 g) ∧
      (∀ g, (fun k : archCompact K n => φ.1 (g * infEmb K n k)) ∈ GlobalTheory.Published.AutFin.coeffSpan ρ) ∧
      ∀ z ∈ (isExpLieAlgebra K n).centerU, uAction z φ = χ z • φ})
def AutTo : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (φ : Sm E a),
    IsAutForm φ → IsAutomorphicForm (K := E) (n := a) φ.1
def CptTo : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ), ∃ e : archCompact E a ≃* Kinf E a,
    ∀ (φ : Sm E a) (k : archCompact E a) (g : GA E a), (cptRep E a (e k) φ).1 g = φ.1 (g * infEmb E a k)
def CentreTo : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ), ∀ z ∈ (isExpLieAlgebra E a).centerU,
    ∃ z' ∈ Algebra.adjoin ℂ {x : Module.End ℂ (Sm E a) | ∃ τ u, x = cap τ u},
      ∀ (φ : Sm E a) (h : φ.1 ∈ archSmooth E a), (uAction z ⟨φ.1, h⟩).1 = (z' φ).1
end UpperTheory.V.Af.CoefficientSpans


