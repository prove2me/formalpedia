-- Prove2me | solution 1 for Erdos910.Rudin.RudinContinuum.exists_good
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:33:17.202037+00:00
-- url     : https://prove2.me/submissions/a2c19a28-54ee-4694-952a-6ea9dfda9d40

import Mathlib
import Definitions.hex_42.hex_50.Def_Rudin_Interface
import Theorems.hex_ec.hex_7e.Thm_Erdos910_Rudin_IsIndecomposable_union_ne

section
open Set Metric Topology

namespace Erdos910.Rudin

variable {E : Type*} [MetricSpace E]

variable {K : Set E} {p q : E}

theorem composant_subset : composant K p ⊆ K := by
  rintro x ⟨C, ⟨-, -, hCK, -⟩, hx⟩
  exact hCK hx

theorem subset_composant {C : Set E} (hC : IsContinuum C) (hpC : p ∈ C) (hCK : C ⊆ K)
    (hne : C ≠ K) : C ⊆ composant K p :=
  fun _ hx => ⟨C, ⟨hC, hpC, hCK, hne⟩, hx⟩

theorem mem_composant_self (hK : K.Nontrivial) (hp : p ∈ K) : p ∈ composant K p := by
  refine subset_composant ⟨isCompact_singleton, isConnected_singleton⟩ rfl
    (singleton_subset_iff.2 hp) ?_ rfl
  rintro rfl
  exact hK.not_subsingleton subsingleton_singleton

theorem IsIndecomposable.composant_subset_of_inter (hK : IsIndecomposable K)
    (h : (composant K p ∩ composant K q).Nonempty) : composant K p ⊆ composant K q := by
  obtain ⟨x, ⟨A, ⟨hA, hpA, hAK, hAne⟩, hxA⟩, ⟨B, ⟨hB, hqB, hBK, hBne⟩, hxB⟩⟩ := h
  rintro y ⟨C, ⟨hC, hpC, hCK, hCne⟩, hyC⟩
  obtain ⟨hCA, hCAne⟩ := hK.union_ne hC hA hCne hAne ⟨p, hpC, hpA⟩
  obtain ⟨hCAB, hCABne⟩ := hK.union_ne hCA hB hCAne hBne ⟨x, Or.inr hxA, hxB⟩
  exact subset_composant hCAB (Or.inr hqB) (union_subset (union_subset hCK hAK) hBK) hCABne
    (Or.inl (Or.inl hyC))

/-- In an indecomposable continuum, two composants are equal or disjoint. -/
theorem IsIndecomposable.composant_eq_of_inter (hK : IsIndecomposable K)
    (h : (composant K p ∩ composant K q).Nonempty) : composant K p = composant K q :=
  (hK.composant_subset_of_inter h).antisymm
    (hK.composant_subset_of_inter (by rwa [inter_comm]))

end Erdos910.Rudin
end

section
open Set Metric Topology

namespace Erdos910.Rudin

variable {E : Type} [MetricSpace E]

section Comp

variable {K : Set E}

theorem mem_of_mem_composant {p q : E} (h : q ∈ composant K p) : p ∈ K := by
  obtain ⟨C, ⟨-, hpC, hCK, -⟩, -⟩ := h
  exact hCK hpC

theorem composant_eq_of_mem (hK : IsIndecomposable K) (hnt : K.Nontrivial) {p q : E}
    (h : q ∈ composant K p) : composant K q = composant K p :=
  hK.composant_eq_of_inter ⟨q, mem_composant_self hnt (composant_subset h), h⟩

theorem mem_composant_comm (hK : IsIndecomposable K) (hnt : K.Nontrivial) {p q : E}
    (h : q ∈ composant K p) : p ∈ composant K q := by
  rw [composant_eq_of_mem hK hnt h]
  exact mem_composant_self hnt (mem_of_mem_composant h)

end Comp

namespace RudinContinuum

variable (R : RudinContinuum E)

theorem Mono.refl (s : St E) : Mono s s := ⟨subset_rfl, subset_rfl, subset_rfl⟩

variable {R}

/-- If `a ∈ A`, `x ∉ Z` and `a` lies on the composant of `x`, then `a = x` (from H2). -/
theorem Inv.eq_of_mem_composant {s : St E} (hs : R.Inv s) {a x : E} (ha : a ∈ s.A)
    (hx : x ∉ s.Z) (hax : a ∈ composant R.I x) : a = x := by
  by_contra hne
  exact hx (hs.h2 a ha ⟨mem_composant_comm R.indec R.nontrivial hax, Ne.symm hne⟩)

end RudinContinuum

end Erdos910.Rudin
end

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
variable {E : Type} [MetricSpace E]
open Erdos910.Rudin.RudinContinuum
variable (R : RudinContinuum E)
variable {R}
theorem solution {s : St E} (hs : R.Inv s) (t : R.Tgt) :
    ∃ s', R.Inv s' ∧ Mono s s' ∧ R.Handled t s s' := by
  rcases t with ⟨B, hBc, hBI, hB1⟩ | ⟨S, hS⟩
  · -- Case 2
    set Bs := B \ s.Z with hBs
    set As := s.A \ B with hAs
    by_cases hne : Bs.Nonempty
    swap
    · exact ⟨s, hs, Mono.refl s, fun h => absurd h hne⟩
    have hBsI : Bs ⊆ R.I := sdiff_subset.trans hBI
    by_cases hi : ∀ W, (R.carrier W ∩ Bs).Nonempty → ∃ X S, R.IsStrip X W ∧
        IsSeparator R.I S ∧ Disjoint S As ∧ X ∈ R.G S ∧ ∀ U ∈ R.G S, (R.carrier U ∩ Bs).Nonempty
    · -- Case 2(i)
      have hcomp : ∀ p, ¬ ((composant R.I p ∩ As).Nonempty ∧
          (composant R.I p ∩ Bs).Nonempty) := by
        rintro p ⟨⟨a, hap, haA, haB⟩, ⟨b, hbp, hbB, hbZ⟩⟩
        have hab : a ∈ composant R.I b := by
          rw [composant_eq_of_mem R.indec R.nontrivial hbp]; exact hap
        exact haB (hs.eq_of_mem_composant haA hbZ hab ▸ hbB)
      obtain ⟨T, hT, hTA, hTS⟩ := R.lemma3 As Bs (sdiff_subset.trans hs.sub) hBsI
        (disjoint_left.2 fun x hxA hxB => hxA.2 hxB.1) hcomp
        ((hs.h3.mono sdiff_subset).union (hBc.mono sdiff_subset))
        (by obtain ⟨b, hb⟩ := hne; exact ⟨b, hb, fun h => hb.2 (hs.bad h)⟩) hi
      refine ⟨⟨s.A ∪ Bs, s.Z ∪ (⋃ p ∈ Bs, composant R.I p \ {p}) ∪ (T \ Bs),
        s.𝒦 ∪ ((fun p => composant R.I p) '' Bs) ∪ {T}⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
        ⟨subset_union_left, subset_union_left.trans subset_union_left,
          subset_union_left.trans subset_union_left⟩,
        fun _ => Or.inl ⟨T, hT, fun x hx => Or.inr ⟨hx.1, fun h => hx.2 h.1⟩⟩⟩
      · exact union_subset hs.sub hBsI
      · rw [disjoint_left]
        rintro y (hyA | hyB) hyZ
        · rcases hyZ with (hyZ | hyU) | hyT
          · exact disjoint_left.1 hs.h1 hyA hyZ
          · obtain ⟨p, hp, hyp, hyne⟩ := mem_iUnion₂.1 hyU
            exact hyne (hs.eq_of_mem_composant hyA hp.2 hyp)
          · by_cases hyBB : y ∈ B
            · exact hyT.2 ⟨hyBB, disjoint_left.1 hs.h1 hyA⟩
            · exact disjoint_left.1 hTA hyT.1 ⟨hyA, hyBB⟩
        · rcases hyZ with (hyZ | hyU) | hyT
          · exact hyB.2 hyZ
          · obtain ⟨p, hp, hyp, hyne⟩ := mem_iUnion₂.1 hyU
            exact hyne (hB1 p hp.1 y hyB.1 hyp)
          · exact hyT.2 hyB
      · rintro p (hpA | hpB)
        · exact (hs.h2 p hpA).trans (subset_union_left.trans subset_union_left)
        · exact fun x hx => Or.inl (Or.inr (mem_iUnion₂.2 ⟨p, hpB, hx⟩))
      · exact hs.h3.union (hBc.mono sdiff_subset)
      · exact (hs.h4c.union ((hBc.mono sdiff_subset).image _)).union (countable_singleton _)
      · rintro x ((hxZ | hxU) | hxT)
        · obtain ⟨K, hK, hxK⟩ := hs.h4 hxZ
          exact ⟨K, Or.inl (Or.inl hK), hxK⟩
        · obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 hxU
          exact ⟨_, Or.inl (Or.inr ⟨p, hp, rfl⟩), hxp.1⟩
        · exact ⟨T, Or.inr rfl, hxT.1⟩
      · exact hs.bad.trans (subset_union_left.trans subset_union_left)
      · rintro S' hS' K ((hK | ⟨p, hp, rfl⟩) | rfl)
        · rcases hs.h5 S' hS' K hK with h | h
          · exact Or.inl (h.mono (inter_subset_inter_right _ subset_union_left))
          · exact Or.inr h
        · exact Or.inr (Or.inl ⟨p, hBsI hp, rfl⟩)
        · by_cases hSA : (S' ∩ (s.A ∪ Bs)).Nonempty
          · exact Or.inl hSA
          · refine Or.inr (Or.inr (hTS S' (R.𝒮_sep S' hS') ?_))
            rw [disjoint_left]
            exact fun x hxS hxB => hSA ⟨x, hxS, Or.inr hxB⟩
    · -- Case 2(ii)
      push Not at hi
      obtain ⟨W, hWB, hWno⟩ := hi
      have hhyp : ∀ X S, R.IsStrip X W → IsSeparator R.I S → Disjoint S As → X ∈ R.G S →
          ∃ U ∈ R.G S, Disjoint (R.carrier U) Bs := by
        intro X S hX hS hSA hXG
        obtain ⟨U, hU, hUB⟩ := hWno X S hX hS hSA hXG
        exact ⟨U, hU, disjoint_iff_inter_eq_empty.2 hUB⟩
      refine ⟨⟨s.A, s.Z ∪ ((R.carrier W ∩ closure Bs) \ s.A), s.𝒦 ∪ {R.carrier W ∩ closure Bs}⟩,
        ⟨hs.sub, ?_, fun p hp => (hs.h2 p hp).trans subset_union_left, hs.h3,
          hs.h4c.union (countable_singleton _), ?_, hs.bad.trans subset_union_left, ?_⟩,
        ⟨subset_rfl, subset_union_left, subset_union_left⟩,
        fun _ => Or.inr ⟨W, hWB, subset_union_right⟩⟩
      · rw [disjoint_union_right]
        exact ⟨hs.h1, disjoint_sdiff_right⟩
      · rintro x (hxZ | hxW)
        · obtain ⟨K, hK, hxK⟩ := hs.h4 hxZ
          exact ⟨K, Or.inl hK, hxK⟩
        · exact ⟨_, Or.inr rfl, hxW.1⟩
      · rintro S' hS' K (hK | rfl)
        · exact hs.h5 S' hS' K hK
        · by_cases hSA : (S' ∩ s.A).Nonempty
          · exact Or.inl hSA
          · refine Or.inr (Or.inr (R.lemma5 As Bs W hBsI hWB hhyp S' hS' ?_))
            rw [disjoint_left]
            exact fun x hxS hxA => hSA ⟨x, hxS, hxA.1⟩
  · -- Case 1
    by_cases hSA : (S ∩ s.A).Nonempty
    · exact ⟨s, hs, Mono.refl s, hSA⟩
    obtain ⟨x, hxS, hxK⟩ := R.lemma1 S (R.𝒮_sep S hS) s.𝒦 hs.h4c fun K hK =>
      (hs.h5 S hS K hK).resolve_left hSA
    have hxZ : x ∉ s.Z := fun h => by
      obtain ⟨K, hK, hxK'⟩ := hs.h4 h
      exact hxK K hK hxK'
    have hxI : x ∈ R.I := (R.𝒮_sep S hS).2.1 hxS
    refine ⟨⟨s.A ∪ {x}, s.Z ∪ (composant R.I x \ {x}), s.𝒦 ∪ {composant R.I x}⟩,
      ⟨union_subset hs.sub (singleton_subset_iff.2 hxI), ?_, ?_, hs.h3.union (countable_singleton _),
        hs.h4c.union (countable_singleton _), ?_, hs.bad.trans subset_union_left, ?_⟩,
      ⟨subset_union_left, subset_union_left, subset_union_left⟩,
      ⟨x, hxS, Or.inr rfl⟩⟩
    · rw [disjoint_left]
      rintro y (hyA | rfl) (hyZ | hyC)
      · exact disjoint_left.1 hs.h1 hyA hyZ
      · exact hyC.2 (hs.eq_of_mem_composant hyA hxZ hyC.1)
      · exact hxZ hyZ
      · exact hyC.2 rfl
    · rintro p (hpA | rfl)
      · exact (hs.h2 p hpA).trans subset_union_left
      · exact subset_union_right
    · rintro y (hyZ | hyC)
      · obtain ⟨K, hK, hyK⟩ := hs.h4 hyZ
        exact ⟨K, Or.inl hK, hyK⟩
      · exact ⟨_, Or.inr rfl, hyC.1⟩
    · rintro S' hS' K (hK | rfl)
      · rcases hs.h5 S' hS' K hK with h | h
        · exact Or.inl (h.mono (inter_subset_inter_right _ subset_union_left))
        · exact Or.inr h
      · exact Or.inr (Or.inl ⟨x, hxI, rfl⟩)
