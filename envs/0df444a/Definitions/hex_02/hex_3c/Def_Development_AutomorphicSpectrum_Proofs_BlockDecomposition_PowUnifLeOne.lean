-- Prove2me | Definitions.hex_02.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowUnifLeOne
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowUnifLeOne
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T06:27:16.414307+00:00
-- url     : https://prove2.me/theorems/023cf926-8e4b-5f5c-8535-002ebcfb175c
-- title:
--   Pow Unif Le One
-- statement:
--   Definitions and structural lemmas for Pow Unif Le One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PowUnifLeOne.lean

import Mathlib
import Definitions.hex_cb.hex_25.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_ElementaryCosets_JPred
import Definitions.hex_22.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonomialOfConjTorus
import Theorems.hex_cd.hex_81.Thm_GlobalTheory_CompanionTheory_LbElem_ConjMonomial_stdBlocks_ones

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL ValuativeRel PositivityTheory.Lbc
open GlobalTheory.CompanionTheory.LbElem.ConjMonomial (stdBlocks_ones)
namespace GlobalTheory.CompanionTheory.LbElem.IwahoriLDU
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
def Uni {N : ℕ} (R : Fin N → Fin N → Prop) (m : ℕ) (A : Matrix (Fin N) (Fin N) k) : Prop :=
  (∀ i j, R i j → A i j = 0) ∧ (∀ i, A i i = 1) ∧
    ∀ i j, i ≠ j → valuation k (A i j) ≤ uniformizer k ^ m
def Red {N : ℕ} (K : Fin N → Subgroup kˣ) (m r : ℕ) (H : Matrix (Fin N) (Fin N) k) : Prop :=
  (∀ i, ∃ x ∈ K i, H i i = x) ∧ (∀ i j, i ≠ j → valuation k (H i j) ≤ uniformizer k ^ m) ∧
    ∀ i j : Fin N, i ≠ j → ((i : ℕ) < r ∨ (j : ℕ) < r) → H i j = 0
end GlobalTheory.CompanionTheory.LbElem.IwahoriLDU
end


