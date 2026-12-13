-- Prove2me | solution 1 for Erdos910.Rudin.Plane.lemma1
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:47:20.368738+00:00
-- url     : https://prove2.me/submissions/e676da1a-62a7-4ed0-9791-e388284b7b05

import Mathlib
import Definitions.hex_fa.hex_7d.Def_Rudin_Continuum_Strips
import Definitions.hex_dc.hex_cb.Def_Rudin_Continuum_Subcontinua
import Theorems.hex_dd.hex_33.Thm_Erdos910_Rudin_Plane_inter_closure_eq
import Theorems.hex_e3.hex_74.Thm_Erdos910_Rudin_Plane_G_inter_nonempty
import Theorems.hex_25.hex_db.Thm_Erdos910_Rudin_Plane_exists_strip_disjoint_component
import Theorems.hex_e9.hex_20.Thm_Erdos910_Rudin_Plane_strip_mem_G
import Theorems.hex_ba.hex_5d.Thm_Erdos910_Rudin_Plane_G_nonempty
import Theorems.hex_bf.hex_16.Thm_Erdos910_Rudin_Plane_composant_inter_section

section
open Set Metric Topology

namespace Erdos910.Rudin

variable {E : Type} [MetricSpace E]

namespace Chain

variable (Γ : Chain E)

theorem isCompact_link {i : ℕ} (hi : i < Γ.len) : IsCompact (Γ.link i) := by
  obtain ⟨f, hf, -, hrange⟩ := Γ.isTwoCell i hi
  rw [← hrange]
  exact isCompact_range hf

theorem isCompact_star : IsCompact Γ.star :=
  (finite_lt_nat Γ.len).isCompact_biUnion fun _ hi => Γ.isCompact_link hi

variable {Γ}

end Chain

namespace RudinSeq

variable (Q : RudinSeq E)

theorem I_subset_star (n : ℕ) : Q.I ⊆ (Q.Γ n).star := iInter_subset _ n

theorem isCompact_I : IsCompact Q.I :=
  (Q.Γ 0).isCompact_star.of_isClosed_subset
    (isClosed_iInter fun n => (Q.Γ n).isCompact_star.isClosed) (Q.I_subset_star 0)

end RudinSeq

end Erdos910.Rudin
end

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
open Erdos910.Rudin.RudinSeq.Section(IsStrip)
theorem solution {S : Set E} (hS : IsSeparator Q.I S) {𝒦 : Set (Set E)} (h𝒦 : 𝒦.Countable)
    (hK : ∀ K ∈ 𝒦, (∃ p ∈ Q.I, K = composant Q.I p) ∨ Q.ShrinksAway S K) :
    ∃ x ∈ S, ∀ K ∈ 𝒦, x ∉ K := by
  obtain ⟨W, hW⟩ := G_nonempty hS
  -- the components of `W` shrink away from `S`
  have hcomp : ∀ x ∈ W.carrier, Q.ShrinksAway S (connectedComponentIn W.carrier x) := by
    intro x hx U hU
    obtain ⟨V, hVU, hVd⟩ := exists_strip_disjoint_component U W hx
    refine ⟨V, strip_mem_G hU hVU, hVU.1, ?_⟩
    rw [inter_assoc, hVd.inter_eq, inter_empty]
  -- a composant meets `W` in countably many such components
  have hC : ∀ K : Set E, ∃ 𝒞 : Set (Set E), 𝒞.Countable ∧ (∀ J ∈ 𝒞, Q.ShrinksAway S J) ∧
      ((∃ p ∈ Q.I, K = composant Q.I p) → K ∩ W.carrier ⊆ ⋃₀ 𝒞) := by
    intro K
    by_cases h : ∃ p ∈ Q.I, K = composant Q.I p
    · obtain ⟨p, -, rfl⟩ := h
      obtain ⟨𝒞, hc, hJ, hsub⟩ := composant_inter_section p W
      refine ⟨𝒞, hc, fun J hJ𝒞 => ?_, fun _ => hsub⟩
      obtain ⟨x, hx, rfl⟩ := hJ J hJ𝒞
      exact hcomp x hx
    · exact ⟨∅, countable_empty, fun J hJ => absurd hJ (notMem_empty J), fun h' => absurd h' h⟩
  choose C hCc hCs hCcov using hC
  -- the new collection, all of whose members shrink away from `S`
  set 𝒦' : Set (Set E) := insert ∅ ({K ∈ 𝒦 | Q.ShrinksAway S K} ∪ ⋃ K ∈ 𝒦, C K) with h𝒦'
  have h𝒦'c : 𝒦'.Countable :=
    ((h𝒦.mono (sep_subset _ _)).union (h𝒦.biUnion fun K _ => hCc K)).insert ∅
  have h𝒦's : ∀ K ∈ 𝒦', Q.ShrinksAway S K := by
    rintro K (rfl | ⟨-, h⟩ | hK')
    · intro U hU; exact ⟨U, hU, subset_rfl, by rw [inter_empty]⟩
    · exact h
    · obtain ⟨K₀, -, hK₀⟩ := mem_iUnion₂.1 hK'; exact hCs K₀ K hK₀
  obtain ⟨f, hf⟩ := h𝒦'c.exists_eq_range ⟨∅, mem_insert _ _⟩
  have hfs : ∀ n, Q.ShrinksAway S (f n) := fun n => h𝒦's _ (hf ▸ mem_range_self n)
  -- the nested sequence of sections
  have : Nonempty (Section Q) := ⟨W⟩
  choose! next hnextG hnextsub hnextS using
    fun n (U : Section Q) (hU : U ∈ Q.G S) => hfs n U hU
  let u : ℕ → Section Q := fun n => Nat.rec W (fun n U => next n U) n
  have husucc : ∀ n, u (n + 1) = next n (u n) := fun n => rfl
  have huG : ∀ n, u n ∈ Q.G S := by
    intro n
    induction n with
    | zero => exact hW
    | succ n ih => rw [husucc]; exact hnextG n _ ih
  set t : ℕ → Set E := fun n => S ∩ closure (u n).carrier with ht
  have hne : (⋂ n, t n).Nonempty := by
    refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t (fun n => ?_)
      (fun n => ?_) ?_ (fun n => hS.1.inter isClosed_closure)
    · exact inter_subset_inter_right _
        (closure_mono (by rw [husucc]; exact hnextsub n _ (huG n)))
    · obtain ⟨x, hx⟩ := G_inter_nonempty (huG n)
      exact ⟨x, hx.1, subset_closure hx.2⟩
    · exact Q.isCompact_I.of_isClosed_subset (hS.1.inter isClosed_closure)
        (inter_subset_left.trans hS.2.1)
  obtain ⟨x, hx⟩ := hne
  have hxt : ∀ n, x ∈ S ∩ (u n).carrier := fun n => by
    rw [← inter_closure_eq (huG n)]; exact mem_iInter.1 hx n
  have hxf : ∀ n, x ∉ f n := by
    intro n hxn
    have h := hnextS n (u n) (huG n)
    rw [← husucc] at h
    have hm : x ∈ S ∩ (u (n + 1)).carrier ∩ f n := ⟨hxt (n + 1), hxn⟩
    rw [h] at hm
    exact hm
  refine ⟨x, (hxt 0).1, fun K hK𝒦 hxK => ?_⟩
  rcases hK K hK𝒦 with hc | hs
  · obtain ⟨J, hJ, hxJ⟩ := hCcov K hc ⟨hxK, (hxt 0).2⟩
    have : J ∈ 𝒦' := Or.inr (Or.inr (mem_iUnion₂.2 ⟨K, hK𝒦, hJ⟩))
    rw [hf] at this
    obtain ⟨n, rfl⟩ := this
    exact hxf n hxJ
  · have : K ∈ 𝒦' := Or.inr (Or.inl ⟨hK𝒦, hs⟩)
    rw [hf] at this
    obtain ⟨n, rfl⟩ := this
    exact hxf n hxK
