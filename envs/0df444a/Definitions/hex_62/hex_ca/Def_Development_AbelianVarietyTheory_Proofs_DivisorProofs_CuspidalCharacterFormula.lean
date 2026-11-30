-- Prove2me | Definitions.hex_62.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalCharacterFormula
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalCharacterFormula
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T08:52:44.79014+00:00
-- url     : https://prove2.me/theorems/62ca57f0-51b4-4250-bea9-22ca163aee29
-- title:
--   Cuspidal Character Formula
-- statement:
--   Definitions and structural lemmas for Cuspidal Character Formula, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspidalCharacterFormula.lean

import Mathlib
import Definitions.hex_21.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusOrbitDegreeOverPrimeFieldFbar
import Definitions.hex_ec.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_ExistsTeichmullerMapAlgebraicClosureFiniteField
import Theorems.hex_9e.hex_60.Thm_GlobalTheory_GoodCharsCompare_card_rootsBar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.GoodCharsCompare
open Polynomial Formalism.CyclotomicNorms Formalism.L2.DIV GlobalTheory.FinGL GlobalTheory.IndefiniteRowSideFullHecke.CuspValueComparison GlobalTheory.IndefiniteRowSideFullHecke.TameCharacterTorusValues
variable {g : ℕ} [Fact g.Prime]
def Tr (β : Fbar g ≃* Fbar g) (f f' : (ZMod g)[X]) : Prop :=
  f'.Monic ∧ rootsBar f' = (rootsBar f).map β
theorem Tr.natDegree {β : Fbar g ≃* Fbar g} {f f' : (ZMod g)[X]} (h1 : Tr β f f') : f'.natDegree = f.natDegree := by
  rw [← card_rootsBar, h1.2, Multiset.card_map, card_rootsBar]
def Ext (ι : (Fbar g)ˣ →* ℂˣ) (ω : Fbar g →*₀ ℂ) : Prop := ∀ u : (Fbar g)ˣ, ((ι u : ℂˣ) : ℂ) = ω u
def CuspidalCharacterFormula : Prop :=
  ∀ (g : ℕ) [Fact g.Prime] (ω : Fbar g →*₀ ℂ), Function.Injective ω → ∀ (r : ℕ) (b : Fin r → ℕ) (n : ℕ)
    (σ : Representation ℂ (blockTri (κ := ZMod g) b) (Fin n → ℂ)), IsCuspDatum b σ →
    ∃ x : ℕ → Fbar g, (∀ c ∈ Finset.univ.image b, x c ≠ 0 ∧
        (minpoly (ZMod g) (x c)).natDegree = Fintype.card {a : Fin r // b a = c}) ∧
      ∀ p, σ.character p = ∏ c ∈ Finset.univ.image b, cuspVal ω (x c) (blkMat b c p)
end GlobalTheory.GoodCharsCompare


