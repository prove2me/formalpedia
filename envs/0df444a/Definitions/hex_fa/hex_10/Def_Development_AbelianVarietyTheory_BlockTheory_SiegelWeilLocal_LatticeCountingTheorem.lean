-- Prove2me | Definitions.hex_fa.hex_10.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_LatticeCountingTheorem
-- name    : Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_LatticeCountingTheorem
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T03:57:44.36506+00:00
-- url     : https://prove2.me/theorems/fa1067d3-4066-45a7-858f-0e028711b858
-- title:
--   Lattice Counting Theorem
-- statement:
--   Definitions and structural lemmas for Lattice Counting Theorem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/SiegelWeilLocal/LatticeCountingTheorem.lean

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.LatticeCountingTheorem
open NumberField Formalism.MainNotions.S
def CountingTheorem : Prop :=
  ∀ Cg : ℝ, ∃ n₀ : ℕ, ∀ (B : RowsAut) (d : InfinitePlace B.I.F → ℝ) (p q : ℕ) (b : ℝ),
    GlobalTheory.Count.CountHyp B Cg n₀ d p q b →
      FiniteDimensional ℂ (B.I.eHom B.σs B.μf B.fund B.R B.Re) ∧
        |(B.D : ℝ) - GlobalTheory.Count.mainTerm B d| ≤
          Real.exp (-(1 / 16 * (B.I.n : ℝ) * (B.I.f : ℝ) * Real.log (B.I.n : ℝ))) *
            GlobalTheory.Count.mainTerm B d
example (B : RowsAut) (Cg : ℝ) (n₀ : ℕ) (d : InfinitePlace B.I.F → ℝ) (p q : ℕ) (b : ℝ)
    (h : GlobalTheory.Count.CountHyp B Cg n₀ d p q b) : 0 ≤ Cg := by
  obtain ⟨-, -, -, -, -, -, hb, -, -, hg, hgb, -⟩ := h
  by_contra hC
  have hC' : Cg < 0 := not_le.mp hC
  have h1 : b ^ Cg < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith) hC'
  have h2 : (1 : ℝ) ≤ (B.g : ℝ) := by exact_mod_cast hg
  linarith
end GlobalTheory.IndefiniteRowSideFullHecke.LatticeCountingTheorem


