-- Prove2me | solution 1 for GlobalTheory.IwaInt.exists_kappa_beta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:55:59.542758+00:00
-- url     : https://prove2.me/submissions/d4051809-4414-4f13-96a7-b18f404988b8

import Mathlib
import Definitions.hex_64.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InstSecondCountableSub
import Definitions.hex_31.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralEquivariantLeftInvariant
import Theorems.hex_c5.hex_28.Thm_Formalism_REAL_isClosedEmbeddingMatrix


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GlobalTheory.Dec GlobalTheory.IwaInt
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.IwaInt
open Formalism.REAL
variable {n : ℕ}
namespace GlobalTheory.IwaInt
theorem _root_.solution (hI : IwasawaKC) (ε : Fin n → Bool) :
    ∃ (κ : GC ε → KG ε) (β : GC ε → BC ε), Continuous κ ∧ Continuous β ∧
      (∀ x, x = iK ε (κ x) * jB ε (β x)) ∧
      ∀ (x : GC ε) (k b : Matrix (Fin n) (Fin n) ℂ), k ∈ Kset ε → b ∈ KC ε → IsLo b → (∀ l, 0 < b l l) →
        x.1.1 = k * b → toMK (κ x) = k ∧ (β x).1.1 = b := by
  obtain ⟨κ₀, β₀, h1, hκ, hβ, h2⟩ := hI n ε
  have hKC : ∀ x : GC ε, x.1.1 ∈ KC ε := fun x => ⟨x.1.isUnit, x.2⟩
  have hval : Continuous (fun g : GC ε => g.1.1) := Units.continuous_val.comp continuous_subtype_val
  have hk : ∀ x : GC ε, ∃ k : KG ε, toMK k = κ₀ x.1.1 := fun x => by
    have := (h1 _ (hKC x)).1
    rw [← range_toMK] at this
    exact this
  choose κ hκ' using hk
  have hb : ∀ x : GC ε, ∃ b : BC ε, b.1.1 = β₀ x.1.1 := fun x => by
    obtain ⟨-, a, b, c, -⟩ := h1 _ (hKC x)
    exact ⟨⟨a.1.unit, a.2, b, c⟩, rfl⟩
  choose β hβ' using hb
  have hemb : Topology.IsEmbedding (fun k : KG ε => toMK k) :=
    (isClosedEmbeddingMatrix n ε).1.isEmbedding.comp Topology.IsEmbedding.subtypeVal
  have hembB : Topology.IsEmbedding (fun g : BC ε => g.1.1) :=
    isEmbedding_val.comp Topology.IsEmbedding.subtypeVal
  refine ⟨κ, β, ?_, ?_, fun x => ?_, fun x k b hk hb hlo hpos hx => ?_⟩
  · rw [hemb.continuous_iff]
    have : (fun k : KG ε => toMK k) ∘ κ = κ₀ ∘ fun g : GC ε => g.1.1 := funext hκ'
    rw [this]
    exact hκ.comp_continuous hval hKC
  · rw [hembB.continuous_iff]
    have : (fun g : BC ε => g.1.1) ∘ β = β₀ ∘ fun g : GC ε => g.1.1 := funext hβ'
    rw [this]
    exact hβ.comp_continuous hval hKC
  · apply Subtype.ext
    apply Units.ext
    show x.1.1 = toMK (κ x) * (β x).1.1
    rw [hκ', hβ']
    exact (h1 _ (hKC x)).2.2.2.2
  · rw [hκ', hβ', hx]
    exact h2 k hk b hb hlo hpos
end GlobalTheory.IwaInt
