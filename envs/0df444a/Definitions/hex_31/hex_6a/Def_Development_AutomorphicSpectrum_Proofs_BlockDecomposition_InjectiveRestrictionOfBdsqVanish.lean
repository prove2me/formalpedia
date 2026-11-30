-- Prove2me | Definitions.hex_31.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveRestrictionOfBdsqVanish
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveRestrictionOfBdsqVanish
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T18:08:17.718848+00:00
-- url     : https://prove2.me/theorems/316a5524-dcc7-51d8-bee8-8fbfcf6dd0f6
-- title:
--   Injective Restriction Of Bdsq Vanish
-- statement:
--   Definitions and structural lemmas for Injective Restriction Of Bdsq Vanish, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InjectiveRestrictionOfBdsqVanish.lean

import Mathlib
import Definitions.hex_b9.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_InjectiveDecompositionAction
import Definitions.hex_98.hex_2b.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_WtProj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
namespace GlobalTheory.CompanionTheory.InjRL
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
def wP {n : ℕ} (l : Lt n) : ℕ := n - ((l.2.1.2 : ℕ) - (l.2.1.1 : ℕ))
def potL {n : ℕ} (B : Finset (Lt n)) : ℕ := ∑ l ∈ B, wP l
def pPart {n : ℕ} (A : Finset (Lt n)) : Finset (Lt n) := A.filter fun l => l.1 = true
section Alg
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
abbrev TriL (S : Lt n → Prop) (l m k : Lt n) : Prop :=
  S l ∧ S m ∧ l.2.1.2 = m.2.1.1 ∧ k.1 = xor l.1 m.1 ∧ k.2.1.1 = l.2.1.1 ∧ k.2.1.2 = m.2.1.2
def alL (l : Lt n) (c : Fin n) : ℝ := (if l.2.1.1 = c then 1 else 0) - (if l.2.1.2 = c then 1 else 0)
end Alg
end GlobalTheory.CompanionTheory.InjRL


