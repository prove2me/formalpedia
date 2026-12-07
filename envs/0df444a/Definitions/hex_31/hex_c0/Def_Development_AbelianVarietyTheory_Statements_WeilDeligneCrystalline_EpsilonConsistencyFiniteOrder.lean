-- Prove2me | Definitions.hex_31.hex_c0.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_EpsilonConsistencyFiniteOrder
-- name    : Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_EpsilonConsistencyFiniteOrder
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:10:04.256621+00:00
-- url     : https://prove2.me/theorems/31c0a9e8-9bff-50a6-979e-99d2512d147d
-- title:
--   Epsilon Consistency Finite Order
-- statement:
--   Definitions and structural lemmas for Epsilon Consistency Finite Order, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/WeilDeligneCrystalline/EpsilonConsistencyFiniteOrder.lean

import Mathlib
import Definitions.hex_5b.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsLocExtFinrankEq
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace GlobalTheory.DelEps
def EpsilonConsistency : Prop :=
  ∀ (Ω : Type) [Field Ω] (A : ValuationSubring Ω) (K : Type) [Field K] [NumberField K] [Algebra K Ω] [IsAlgClosure K Ω]
    (v : HeightOneSpectrum (𝓞 K)) (h : IsPlaceOver A v) (ψ : AddChar (v.adicCompletion K) Circle), Continuous ψ → ψ ≠ 1 →
    ∀ l : List (BTerm h ψ), (∀ σ : Weil h, (l.map fun t => (t.n : ℂ) * (trW t.indChi σ - trW t.indOne σ)).sum = 0) →
      val l = 1
def EpsilonConsistencyFiniteOrder : Prop :=
  ∀ (Ω : Type) [Field Ω] (A : ValuationSubring Ω) (K : Type) [Field K] [NumberField K] [Algebra K Ω] [IsAlgClosure K Ω]
    (v : HeightOneSpectrum (𝓞 K)) (h : IsPlaceOver A v) (ψ : AddChar (v.adicCompletion K) Circle), Continuous ψ → ψ ≠ 1 →
    ∀ l : List (BTerm h ψ), (∀ t ∈ l, ∃ N : ℕ, 0 < N ∧ t.χ ^ N = 1) →
      (∀ σ : Weil h, (l.map fun t => (t.n : ℂ) * (trW t.indChi σ - trW t.indOne σ)).sum = 0) → val l = 1
end GlobalTheory.DelEps
end


