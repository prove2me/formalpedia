-- Prove2me | Definitions.hex_01.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_OffRange
-- name    : Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_OffRange
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T06:10:09.007758+00:00
-- url     : https://prove2.me/theorems/01ca12e7-0254-4f1b-b79b-83ff6e504fe0
-- title:
--   Off Range
-- statement:
--   Definitions and structural lemmas for Off Range, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/OffRange.lean

import Mathlib
import Definitions.hex_ea.hex_48.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_HeckeSplitOne
import Definitions.hex_be.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmissibleIndexBoundAllPowers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.IntegralHeckeForms
open scoped TensorProduct
namespace GlobalTheory.SupLaw
variable (D : D7)
def SupG : Prop := ∀ i, D.ntw.NonzeroIndexPlace i → ∀ j ∈ Finset.Icc 1 D.R.m, ∀ b g, ∀ f ∈ D.nexp.Bsup i j b,
  D.nexp.actG i j b g f ∈ D.nexp.Bsup i j b
def SupFull : Prop := ∀ i, D.ntw.NonzeroIndexPlace i → ∀ j ∈ Finset.Icc 1 D.R.m, ∀ b, (D.nexp.Bsup i j b).FG ∧
  Submodule.span (FractionRing (D.ntw.O i)) (D.nexp.Bsup i j b : Set (D.nexp.Fm i j b)) = ⊤
def SupHk : Prop := ∀ i, D.ntw.NonzeroIndexPlace i → ∀ j ∈ Finset.Icc 1 D.R.m, ∀ b k P, HkIdx i k P → ∀ f ∈ D.nexp.Bsup i j b,
  D.nexp.hkF i j b k P f ∈ D.nexp.Bsup i j b
def UnivSup (E : XD D) : Prop := ∀ i, D.ntw.NonzeroIndexPlace i → ∀ j ∈ Finset.Icc 1 D.R.m, ∀ b, ∀ a ∈ E.Dat0 i j b, ∃ c : ℕ, ∀ Q M,
  (∀ P ∈ Q, Formalism.BasicNotions.IsSplitPl D.host P) → ClsQ (D := D) Q → Disjoint Q (D.ntw.S0 i) → Disjoint Q (D.nexp.lev i j b a) →
  ∃ Xi : DelQM D.host (D.ntw.l i) Q M →₀ D.nexp.Fm i j b,
    D.nexp.thU i j b Q M a = Xi.sum (fun δ f => f ⊗ₜ[D.ntw.O i] AddMonoidAlgebra.single δ (1 : D.ntw.O i)) ∧
    ∀ δ, Xi δ ∈ Fm0 D.nexp i j b ∧ ((D.ntw.l i : D.ntw.O i) ^ c) • Xi δ ∈ D.nexp.Bsup i j b
def HkComm : Prop := ∀ i, D.ntw.NonzeroIndexPlace i → ∀ j ∈ Finset.Icc 1 D.R.m, ∀ b k P k' P', HkIdx i k P → HkIdx i k' P' →
  Commute (D.nexp.hkF i j b k P) (D.nexp.hkF i j b k' P')
def OffRange : Prop := ∀ i, D.ntw.NonzeroIndexPlace i → (∀ j, j ∉ Finset.Icc 1 D.R.m → ∀ b, Subsingleton (D.nexp.Fm i j b)) ∧
  ∀ s P, D.ntw.hEig i s 0 P = 1
def HkSS : Prop := ∀ i, D.ntw.NonzeroIndexPlace i → ∀ j ∈ Finset.Icc 1 D.R.m, ∀ b,
  V0 D.nexp i j b ≤ ⨆ ev, (Eigsp D.nexp i j b ev ⊓ V0 D.nexp i j b)
end GlobalTheory.SupLaw


