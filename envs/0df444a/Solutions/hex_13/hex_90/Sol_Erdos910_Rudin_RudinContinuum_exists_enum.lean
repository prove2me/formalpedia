-- Prove2me | solution 1 for Erdos910.Rudin.RudinContinuum.exists_enum
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:29:08.507248+00:00
-- url     : https://prove2.me/submissions/5dc2f2a9-8c61-4528-9e10-8600900a6c40

import Mathlib
import Definitions.hex_1d.hex_9a.Def_Rudin_Construction

section
open Set Metric Topology Cardinal Ordinal Order

namespace Erdos910.Rudin

section Card

variable {X : Type} [MetricSpace X] [TopologicalSpace.SeparableSpace X]

theorem mk_countable_sets_le (hX : #X ≤ 𝔠) : #{t : Set X // #t ≤ ℵ₀} ≤ 𝔠 := by
  refine (mk_bounded_set_le X ℵ₀).trans ?_
  calc max #X ℵ₀ ^ ℵ₀ ≤ 𝔠 ^ ℵ₀ :=
        power_le_power_right (max_le hX aleph0_le_continuum)
    _ = 𝔠 := continuum_power_aleph0

theorem mk_closed_sets_le (hX : #X ≤ 𝔠) : #{F : Set X // IsClosed F} ≤ 𝔠 := by
  refine le_trans ?_ (mk_countable_sets_le hX)
  refine mk_le_of_surjective (f := fun t => ⟨closure t.1, isClosed_closure⟩) ?_
  rintro ⟨F, hF⟩
  obtain ⟨t, htF, htc, hFt⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace F).exists_countable_dense_subset
  exact ⟨⟨t, le_aleph0_iff_set_countable.2 htc⟩,
    Subtype.ext (le_antisymm (closure_minimal htF hF) hFt)⟩

end Card

namespace RudinContinuum

variable {E : Type} [MetricSpace E] (R : RudinContinuum E)

theorem mk_tgt_le [TopologicalSpace.SeparableSpace E] (hE : #E ≤ 𝔠) : #R.Tgt ≤ 𝔠 := by
  have h1 : #{B // B ∈ R.frakB} ≤ 𝔠 :=
    le_trans (mk_le_of_injective (f := fun B : {B // B ∈ R.frakB} =>
      (⟨B.1, le_aleph0_iff_set_countable.2 B.2.1⟩ : {t : Set E // #t ≤ ℵ₀}))
      (by intro B B' h; simp only [Subtype.mk.injEq] at h; exact Subtype.ext h)) (mk_countable_sets_le hE)
  have h2 : #{S // S ∈ R.𝒮} ≤ 𝔠 :=
    le_trans (mk_le_of_injective (f := fun S : {S // S ∈ R.𝒮} =>
      (⟨S.1, (R.𝒮_sep S.1 S.2).1⟩ : {F : Set E // IsClosed F}))
      (by intro S S' h; simp only [Subtype.mk.injEq] at h; exact Subtype.ext h)) (mk_closed_sets_le hE)
  rw [mk_sum, Cardinal.lift_id, Cardinal.lift_id]
  exact add_le_of_le aleph0_le_continuum h1 h2

instance : Nonempty R.Tgt :=
  ⟨Sum.inl ⟨∅, countable_empty, empty_subset _, fun _ h => absurd h (notMem_empty _)⟩⟩

variable {R}

variable (R)

variable {R} (g : Ordinal.{0} → R.Tgt)

variable (R)

variable {R}

variable {g}

end RudinContinuum

end Erdos910.Rudin
end

open Set Metric Topology Cardinal Ordinal Order
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.RudinContinuum
variable {E : Type} [MetricSpace E] (R : RudinContinuum E)
theorem solution [TopologicalSpace.SeparableSpace E] (hE : #E ≤ 𝔠) (hCH : (ℵ₁ : Cardinal.{0}) = 𝔠) :
    ∃ g : Ordinal.{0} → R.Tgt, ∀ t, ∃ α < ω₁, g α = t := by
  have hle : lift.{1} #R.Tgt ≤ lift.{0} #(Iio ω₁) := by
    rw [Cardinal.lift_uzero, Cardinal.mk_Iio_ordinal, ← ord_aleph, card_ord, Cardinal.lift_le, hCH]
    exact R.mk_tgt_le hE
  obtain ⟨e⟩ := lift_mk_le'.1 hle
  classical
  refine ⟨fun α => if h : ∃ t, (e t : Ordinal) = α then Classical.choose h
    else Classical.arbitrary _, fun t => ⟨e t, (e t).2, ?_⟩⟩
  have h : ∃ t', (e t' : Ordinal) = e t := ⟨t, rfl⟩
  simp only [dif_pos h]
  exact e.injective (Subtype.ext (Classical.choose_spec h))
