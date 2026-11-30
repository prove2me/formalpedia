-- Prove2me | solution 1 for MajorityDepthThree.Exact.Cover.case_S1_triangle
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T21:19:34.6215+00:00
-- url     : https://prove2.me/submissions/5674738b-17bd-44be-90a6-fe4daa2a7b3a

import Definitions.hex_1b.hex_7b.Def_MajorityDepthThree_Exact_CoverInduction
import Theorems.hex_2e.hex_39.Thm_MajorityDepthThree_Exact_Cover_restriction_cover_bound
import Theorems.hex_a8.hex_36.Thm_MajorityDepthThree_Exact_Cover_compatible_of_hits
import Theorems.hex_bb.hex_a7.Thm_MajorityDepthThree_Exact_Cover_iso_bound
import Theorems.hex_4f.hex_9b.Thm_MajorityDepthThree_Exact_Cover_unit_bound
import Theorems.hex_d1.hex_75.Thm_MajorityDepthThree_Exact_Cover_constants

set_option autoImplicit false

namespace MajorityDepthThree.Exact.TRIAux
open MajorityDepthThree.Exact

variable {α : Type} [DecidableEq α]

theorem tri_mem_trans {V : Finset α} {F : CNF α} {S : Finset α} :
    S ∈ transversals V F ↔ S ⊆ V ∧ ∀ c ∈ F, c.Holds S := by
  unfold transversals; simp only [Finset.mem_filter, Finset.mem_powerset]

theorem tri_mem_restrict {V : Finset α} {F : CNF α} {ρ : Restriction V} {C : Clause α} :
    C ∈ restrictCNF F ρ ↔ (∃ c ∈ F, (Disjoint c.1 ρ.pos ∧ Disjoint c.2 ρ.neg) ∧
      (c.1 \ ρ.support, c.2 \ ρ.support) = C) ∨ C ∈ ρ.extra := by
  unfold restrictCNF; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, and_assoc]

def triR (V P N : Finset α) (hP : P ⊆ V) (hN : N ⊆ V) (hd : Disjoint P N) : Restriction V where
  pos := P
  neg := N
  pos_sub := hP
  neg_sub := hN
  disjoint := hd
  extra := ∅
  extra_valid := by intro c hc; simp at hc

theorem tri_restrict_props {V : Finset α} {F : CNF α} (hv : ValidCNF V F) (hm : Monotone F)
    (hw : Width 3 F) (ρ : Restriction V) (hext : ρ.extra = ∅) :
    ValidCNF (V \ ρ.support) (restrictCNF F ρ) ∧ Monotone (restrictCNF F ρ) ∧
      Width 3 (restrictCNF F ρ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro C hC
    rcases tri_mem_restrict.1 hC with ⟨c, hc, _, rfl⟩ | hx
    · obtain ⟨h1, h2, h3⟩ := hv c hc
      refine ⟨Finset.sdiff_subset_sdiff h1 le_rfl, Finset.sdiff_subset_sdiff h2 le_rfl, ?_⟩
      exact Finset.disjoint_of_subset_left Finset.sdiff_subset
        (Finset.disjoint_of_subset_right Finset.sdiff_subset h3)
    · rw [hext] at hx; simp at hx
  · intro C hC
    rcases tri_mem_restrict.1 hC with ⟨c, hc, _, rfl⟩ | hx
    · simp [hm c hc]
    · rw [hext] at hx; simp at hx
  · intro C hC
    rcases tri_mem_restrict.1 hC with ⟨c, hc, _, rfl⟩ | hx
    · have := hw c hc
      unfold Clause.width at this ⊢
      have := Finset.card_le_card (Finset.sdiff_subset (s := c.1) (t := ρ.support))
      have := Finset.card_le_card (Finset.sdiff_subset (s := c.2) (t := ρ.support))
      simp only at *
      omega
    · rw [hext] at hx; simp at hx

theorem tri_support_sub {V : Finset α} (ρ : Restriction V) : ρ.support ⊆ V := by
  unfold Restriction.support
  exact Finset.union_subset ρ.pos_sub ρ.neg_sub

theorem tri_core {V : Finset α} {F : CNF α} (hv : ValidCNF V F) (hm : Monotone F)
    (hw : Width 3 F) (hIH : CoverIH α V.card) (ρ : Restriction V)
    (hne : ρ.support.Nonempty) (hext : ρ.extra = ∅) (I : Finset α) (hI : I ⊆ V \ ρ.support)
    (hiso : ∀ C ∈ restrictCNF F ρ, Disjoint C.1 I) (k : ℕ)
    (hk : k ≤ twoClauseCount (restrictCNF F ρ) ∨
      ∃ z, (({z} : Finset α), (∅ : Finset α)) ∈ restrictCNF F ρ) :
    coverValue (transversals (V \ ρ.support) (restrictCNF F ρ)) r q ≤
      isoFactor ^ I.card * coverBudget k * p ^ (V \ ρ.support).card := by
  obtain ⟨hq2, hpq, hrq, hrp, hq0, hp0, hr0, hqlo, hqhi, hplo, hphi, hc0, hc1, hc2, hc3, hc3lo,
    h32, h21, h10, hbeta, hb0, hb1, hbud, hanti, hB0, hB1, hB2, hB3⟩ := Cover.constants
  obtain ⟨hv', hm', hw'⟩ := tri_restrict_props hv hm hw ρ hext
  set G := restrictCNF F ρ with hG
  set W := V \ ρ.support with hW
  have hWlt : W.card < V.card := by
    have hsub : W ⊂ V := by
      refine ⟨Finset.sdiff_subset, ?_⟩
      intro h
      obtain ⟨x, hx⟩ := hne
      have := h (tri_support_sub ρ hx)
      exact (Finset.mem_sdiff.1 this).2 hx
    exact Finset.card_lt_card hsub
  have hWI : (W \ I).card < V.card :=
    lt_of_le_of_lt (Finset.card_le_card Finset.sdiff_subset) hWlt
  have hvI : ValidCNF (W \ I) G := by
    intro C hC
    obtain ⟨h1, h2, h3⟩ := hv' C hC
    refine ⟨?_, ?_, h3⟩
    · intro x hx
      exact Finset.mem_sdiff.2 ⟨h1 hx, fun hxI => Finset.disjoint_left.1 (hiso C hC) hx hxI⟩
    · rw [hm' C hC]; exact Finset.empty_subset _
  have hpW : 0 ≤ p ^ (W \ I).card := pow_nonneg hp0.le _
  have hb : coverValue (transversals (W \ I) G) r q ≤ coverBudget k * p ^ (W \ I).card := by
    rcases hk with hk | ⟨z, hz⟩
    · have h := hIH (W \ I) G hWI hvI hm' hw'
      exact h.trans (mul_le_mul_of_nonneg_right (hanti _ _ hk) hpW)
    · set H := G.filter (fun c => Disjoint c.1 {z}) with hH
      have hzW : z ∈ W \ I := (hvI _ hz).1 (Finset.mem_singleton_self z)
      have hvH : ValidCNF ((W \ I) \ {z}) H := by
        intro C hC
        rw [hH, Finset.mem_filter] at hC
        obtain ⟨h1, h2, h3⟩ := hvI C hC.1
        refine ⟨?_, ?_, h3⟩
        · intro x hx
          exact Finset.mem_sdiff.2 ⟨h1 hx, fun hxz => Finset.disjoint_left.1 hC.2 hx hxz⟩
        · rw [hm' C hC.1]; exact Finset.empty_subset _
      have hmH : Monotone H := fun C hC => hm' C (Finset.mem_filter.1 hC).1
      have hwH : Width 3 H := fun C hC => hw' C (Finset.mem_filter.1 hC).1
      have hcardH : ((W \ I) \ {z}).card < V.card :=
        lt_of_le_of_lt (Finset.card_le_card Finset.sdiff_subset) hWI
      have h1 := hIH ((W \ I) \ {z}) H hcardH hvH hmH hwH
      have h2 := Cover.unit_bound (W \ I) {z} G hvI hm'
        (by intro x hx; rw [Finset.mem_singleton] at hx; subst hx; exact hz) _ h1
      refine h2.trans ?_
      have := hbud (twoClauseCount H)
      have := hbud k
      simp only [Finset.card_singleton, pow_one]
      nlinarith
  have := Cover.iso_bound W I G hv' hm' hI hiso (coverBudget k) (by linarith [(hbud k).1]) hb
  simpa [mul_assoc] using this

end MajorityDepthThree.Exact.TRIAux

namespace MajorityDepthThree.Exact.TRIAux
open MajorityDepthThree.Exact

variable {α : Type} [DecidableEq α]

structure TriHyp (V : Finset α) (F : CNF α) (a b c d e f : α) : Prop where
  hv : ValidCNF V F
  hm : Monotone F
  hw : Width 3 F
  hIH : CoverIH α V.card
  h3 : ∀ x ∈ F, x.1.card = 3
  hpair : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → (x.1 ∩ y.1).card ≤ 1
  hdeg : ∀ x : α, (F.filter (fun y => x ∈ y.1)).card ≤ 2
  hdist : [a, b, c, d, e, f].Nodup
  c1 : (({a, b, d} : Finset α), (∅ : Finset α)) ∈ F
  c2 : (({b, c, e} : Finset α), (∅ : Finset α)) ∈ F
  c3 : (({a, c, f} : Finset α), (∅ : Finset α)) ∈ F

theorem TriHyp.ne {V : Finset α} {F : CNF α} {a b c d e f : α}
    (H : TriHyp V F a b c d e f) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ a ≠ f ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ b ≠ f ∧
    c ≠ d ∧ c ≠ e ∧ c ≠ f ∧ d ≠ e ∧ d ≠ f ∧ e ≠ f := by
  have h := H.hdist
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
    or_false, not_or] at h
  tauto

theorem TriHyp.rot {V : Finset α} {F : CNF α} {a b c d e f : α}
    (H : TriHyp V F a b c d e f) : TriHyp V F b c a e f d where
  hv := H.hv
  hm := H.hm
  hw := H.hw
  hIH := H.hIH
  h3 := H.h3
  hpair := H.hpair
  hdeg := H.hdeg
  hdist := by
    obtain ⟨hab, hac, had, hae, haf, hbc, hbd, hbe, hbf, hcd, hce, hcf, hde, hdf, hef⟩ := H.ne
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true]
    exact ⟨⟨hbc, hab.symm, hbe, hbf, hbd⟩, ⟨hac.symm, hce, hcf, hcd⟩, ⟨hae, haf, had⟩,
      ⟨hef, hde.symm⟩, hdf.symm, not_false⟩
  c1 := H.c2
  c2 := by
    have : ({c, a, f} : Finset α) = {a, c, f} := Finset.insert_comm _ _ _
    rw [this]; exact H.c3
  c3 := by
    have : ({b, a, d} : Finset α) = {a, b, d} := Finset.insert_comm _ _ _
    rw [this]; exact H.c1

/-- `x` occurs in at least two clauses. -/
def triAct (F : CNF α) (x : α) : Prop := 2 ≤ (F.filter (fun y => x ∈ y.1)).card

noncomputable def triW (P : Prop) : ℝ := by classical exact if P then 1 else isoFactor
noncomputable def triI (P : Prop) : ℕ := by classical exact if P then 1 else 0

theorem triW_pos {P : Prop} (h : P) : triW P = 1 := by
  classical
  unfold triW; simp [h]
theorem triW_neg {P : Prop} (h : ¬ P) : triW P = isoFactor := by
  classical
  unfold triW; simp [h]
theorem triI_pos {P : Prop} (h : P) : triI P = 1 := by
  classical
  unfold triI; simp [h]
theorem triI_neg {P : Prop} (h : ¬ P) : triI P = 0 := by
  classical
  unfold triI; simp [h]

/-- three distinct clauses through a variable contradict the degree bound -/
theorem tri_deg3 {F : CNF α} (hdeg : ∀ x : α, (F.filter (fun y => x ∈ y.1)).card ≤ 2)
    (x : α) (A B C : Clause α) (hA : A ∈ F) (hB : B ∈ F) (hC : C ∈ F)
    (hxA : x ∈ A.1) (hxB : x ∈ B.1) (hxC : x ∈ C.1) (hAB : A ≠ B) (hAC : A ≠ C)
    (hBC : B ≠ C) : False := by
  have hsub : ({A, B, C} : Finset (Clause α)) ⊆ F.filter (fun y => x ∈ y.1) := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> simp_all
  have := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simp [hAB, hAC]),
    Finset.card_insert_of_notMem (by simp [hBC])] at this
  simp at this
  have := hdeg x
  omega

/-- if a variable has a known clause `D` and is inactive, every clause containing it is `D` -/
theorem tri_inactive {F : CNF α} (x : α) (D : Clause α) (hD : D ∈ F) (hxD : x ∈ D.1)
    (hx : ¬ triAct F x) (C : Clause α) (hC : C ∈ F) (hxC : x ∈ C.1) : C = D := by
  by_contra hne
  apply hx
  unfold triAct
  have hsub : ({C, D} : Finset (Clause α)) ⊆ F.filter (fun y => x ∈ y.1) := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> simp_all
  have := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simp [hne])] at this
  simpa using this

/-- an active variable has a second clause -/
theorem tri_active {F : CNF α} (x : α) (D : Clause α) (hx : triAct F x) :
    ∃ C ∈ F, x ∈ C.1 ∧ C ≠ D := by
  unfold triAct at hx
  by_contra hno
  push Not at hno
  have hsub : F.filter (fun y => x ∈ y.1) ⊆ {D} := by
    intro y hy
    rw [Finset.mem_filter] at hy
    rw [Finset.mem_singleton]
    exact hno y hy.1 hy.2
  have := Finset.card_le_card hsub
  simp at this
  omega

/-- clauses through `a` are the two displayed ones -/
theorem TriHyp.only_a {V : Finset α} {F : CNF α} {a b c d e f : α}
    (H : TriHyp V F a b c d e f) (C : Clause α) (hC : C ∈ F) (haC : a ∈ C.1) :
    C = (({a, b, d} : Finset α), (∅ : Finset α)) ∨ C = (({a, c, f} : Finset α), (∅ : Finset α)) := by
  obtain ⟨hab, hac, had, hae, haf, hbc, hbd, hbe, hbf, hcd, hce, hcf, hde, hdf, hef⟩ := H.ne
  by_contra hne
  push Not at hne
  refine tri_deg3 H.hdeg a C _ _ hC H.c1 H.c3 haC (by simp) (by simp) hne.1 hne.2 ?_
  intro h
  have : b ∈ ({a, c, f} : Finset α) := by
    have := congrArg (fun x : Clause α => x.1) h
    simp only at this
    rw [← this]; simp
  simp [hab.symm, hbc, hbf] at this

end MajorityDepthThree.Exact.TRIAux

namespace MajorityDepthThree.Exact.TRIAux
open MajorityDepthThree.Exact

variable {α : Type} [DecidableEq α]

theorem tri_clause_eq {F : CNF α} (hm : Monotone F) {C : Clause α} (hC : C ∈ F) :
    C = (C.1, (∅ : Finset α)) := by
  rw [← hm C hC]

theorem TriHyp.disp {V : Finset α} {F : CNF α} {a b c d e f : α}
    (H : TriHyp V F a b c d e f) (C : Clause α) (hC : C ∈ F)
    (h : a ∈ C.1 ∨ b ∈ C.1 ∨ c ∈ C.1) :
    C.1 = {a, b, d} ∨ C.1 = {b, c, e} ∨ C.1 = {a, c, f} := by
  rcases h with h | h | h
  · rcases H.only_a C hC h with h' | h' <;> rw [h'] <;> simp
  · rcases H.rot.only_a C hC h with h' | h' <;> rw [h']
    · simp
    · left; exact Finset.insert_comm _ _ _
  · rcases H.rot.rot.only_a C hC h with h' | h' <;> rw [h']
    · right; right; exact Finset.insert_comm _ _ _
    · right; left; exact Finset.insert_comm _ _ _

theorem TriHyp.free {V : Finset α} {F : CNF α} {a b c d e f : α}
    (H : TriHyp V F a b c d e f) (C : Clause α) (hC : C ∈ F)
    (h1 : C.1 ≠ {a, b, d}) (h2 : C.1 ≠ {b, c, e}) (h3 : C.1 ≠ {a, c, f}) :
    a ∉ C.1 ∧ b ∉ C.1 ∧ c ∉ C.1 := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
  · rcases H.disp C hC (by tauto) with h' | h' | h' <;> simp_all

theorem TriHyp.mem_V {V : Finset α} {F : CNF α} {a b c d e f : α}
    (H : TriHyp V F a b c d e f) :
    a ∈ V ∧ b ∈ V ∧ c ∈ V ∧ d ∈ V ∧ e ∈ V ∧ f ∈ V := by
  have h1 := (H.hv _ H.c1).1
  have h2 := (H.hv _ H.c2).1
  have h3 := (H.hv _ H.c3).1
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff] at h1 h2 h3
  tauto

theorem tri_compat {V : Finset α} {F : CNF α} {a b c d e f : α}
    (H : TriHyp V F a b c d e f) (ρ : Restriction V) (hext : ρ.extra = ∅)
    (S : Finset α) (hS : S ∈ transversals V F) (hpos : ρ.pos ⊆ S)
    (hneg : ∀ x ∈ ρ.neg, x ∈ S → x = a ∨ x = b ∨ x = c)
    (hD1 : ¬ Disjoint ({a, b, d} : Finset α) ρ.pos)
    (hD2 : ¬ Disjoint ({b, c, e} : Finset α) ρ.pos)
    (hD3 : ¬ Disjoint ({a, c, f} : Finset α) ρ.pos) :
    Compatible (transversals V F) ρ S := by
  apply Cover.compatible_of_hits V F H.hv H.hm ρ S hS hpos
  · intro C hC hdisj
    have habc : a ∉ C.1 ∧ b ∉ C.1 ∧ c ∉ C.1 := by
      refine H.free C hC ?_ ?_ ?_ <;> intro h <;> rw [h] at hdisj <;> contradiction
    have hHold := (tri_mem_trans.1 hS).2 C hC
    unfold Clause.Holds at hHold
    rw [H.hm C hC] at hHold
    rcases hHold with ⟨x, hx⟩ | ⟨x, hx⟩
    · rw [Finset.mem_inter] at hx
      refine ⟨x, hx.2, hx.1, ?_⟩
      unfold Restriction.support
      rw [Finset.mem_union, not_or]
      refine ⟨fun hp => Finset.disjoint_left.1 hdisj hx.2 hp, fun hn => ?_⟩
      rcases hneg x hn hx.1 with rfl | rfl | rfl
      · exact habc.1 hx.2
      · exact habc.2.1 hx.2
      · exact habc.2.2 hx.2
    · simp at hx
  · intro C hC; rw [hext] at hC; simp at hC

theorem tri_iso {V : Finset α} {F : CNF α} (hm : Monotone F) (ρ : Restriction V)
    (hext : ρ.extra = ∅) (x : α) (D : Finset α) (hD : (D, (∅ : Finset α)) ∈ F) (hxD : x ∈ D)
    (hx : ¬ triAct F x) (hDp : ¬ Disjoint D ρ.pos) :
    ∀ C ∈ restrictCNF F ρ, x ∉ C.1 := by
  intro C hC hxC
  rcases tri_mem_restrict.1 hC with ⟨c, hc, ⟨hd1, _⟩, rfl⟩ | hx'
  · simp only [Finset.mem_sdiff] at hxC
    have := tri_inactive x _ hD hxD hx c hc hxC.1
    rw [this] at hd1
    exact hDp hd1
  · rw [hext] at hx'; simp at hx'

theorem tri_w1 {V : Finset α} {F : CNF α} {a b c d e f : α}
    (H : TriHyp V F a b c d e f) (ρ : Restriction V) (hne : ρ.support.Nonempty)
    (hext : ρ.extra = ∅) (x : α) (hxV : x ∈ V \ ρ.support)
    (hiso : ¬ triAct F x → ∀ C ∈ restrictCNF F ρ, x ∉ C.1) (k : ℕ)
    (hk : k ≤ twoClauseCount (restrictCNF F ρ) ∨
      ∃ z, (({z} : Finset α), (∅ : Finset α)) ∈ restrictCNF F ρ) :
    coverValue (transversals (V \ ρ.support) (restrictCNF F ρ)) r q ≤
      triW (triAct F x) * coverBudget k * p ^ (V \ ρ.support).card := by
  by_cases hx : triAct F x
  · rw [triW_pos hx]
    have := tri_core H.hv H.hm H.hw H.hIH ρ hne hext ∅ (Finset.empty_subset _)
      (fun C _ => Finset.disjoint_empty_right _) k hk
    simpa using this
  · rw [triW_neg hx]
    have := tri_core H.hv H.hm H.hw H.hIH ρ hne hext {x}
      (Finset.singleton_subset_iff.2 hxV)
      (fun C hC => Finset.disjoint_singleton_right.2 (hiso hx C hC)) k hk
    simpa using this

theorem tri_w2 {V : Finset α} {F : CNF α} {a b c d e f : α}
    (H : TriHyp V F a b c d e f) (ρ : Restriction V) (hne : ρ.support.Nonempty)
    (hext : ρ.extra = ∅) (x y : α) (hxy : x ≠ y) (hxV : x ∈ V \ ρ.support)
    (hyV : y ∈ V \ ρ.support)
    (hisox : ¬ triAct F x → ∀ C ∈ restrictCNF F ρ, x ∉ C.1)
    (hisoy : ¬ triAct F y → ∀ C ∈ restrictCNF F ρ, y ∉ C.1) (k : ℕ)
    (hk : k ≤ twoClauseCount (restrictCNF F ρ) ∨
      ∃ z, (({z} : Finset α), (∅ : Finset α)) ∈ restrictCNF F ρ) :
    coverValue (transversals (V \ ρ.support) (restrictCNF F ρ)) r q ≤
      triW (triAct F x) * triW (triAct F y) * coverBudget k * p ^ (V \ ρ.support).card := by
  by_cases hx : triAct F x <;> by_cases hy : triAct F y
  · rw [triW_pos hx, triW_pos hy]
    have := tri_core H.hv H.hm H.hw H.hIH ρ hne hext ∅ (Finset.empty_subset _)
      (fun C _ => Finset.disjoint_empty_right _) k hk
    simpa using this
  · rw [triW_pos hx, triW_neg hy]
    have := tri_core H.hv H.hm H.hw H.hIH ρ hne hext {y}
      (Finset.singleton_subset_iff.2 hyV)
      (fun C hC => Finset.disjoint_singleton_right.2 (hisoy hy C hC)) k hk
    simpa using this
  · rw [triW_neg hx, triW_pos hy]
    have := tri_core H.hv H.hm H.hw H.hIH ρ hne hext {x}
      (Finset.singleton_subset_iff.2 hxV)
      (fun C hC => Finset.disjoint_singleton_right.2 (hisox hx C hC)) k hk
    simpa using this
  · rw [triW_neg hx, triW_neg hy]
    have := tri_core H.hv H.hm H.hw H.hIH ρ hne hext {x, y}
      (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption)
      (fun C hC => by
        rw [Finset.disjoint_left]
        intro z hz hz'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
        rcases hz' with rfl | rfl
        · exact hisox hx C hC hz
        · exact hisoy hy C hC hz) k hk
    rw [Finset.card_pair hxy] at this
    calc _ ≤ _ := this
      _ = _ := by ring

theorem tri_restrict_mem {V : Finset α} {F : CNF α} (hm : Monotone F) (ρ : Restriction V)
    (C : Clause α) (hC : C ∈ F) (hdisj : Disjoint C.1 ρ.pos) :
    (C.1 \ ρ.support, (∅ : Finset α)) ∈ restrictCNF F ρ := by
  rw [tri_mem_restrict]
  left
  refine ⟨C, hC, ⟨hdisj, by rw [hm C hC]; exact Finset.disjoint_empty_left _⟩, ?_⟩
  rw [hm C hC]; simp

theorem tri_expose1 {V : Finset α} {F : CNF α} (hm : Monotone F)
    (h3 : ∀ x ∈ F, x.1.card = 3) (ρ : Restriction V)
    (C : Clause α) (hC : C ∈ F) (hdisj : Disjoint C.1 ρ.pos) (x : α)
    (hsupp : C.1 ∩ ρ.support = {x}) :
    1 ≤ twoClauseCount (restrictCNF F ρ) := by
  have hmem := tri_restrict_mem hm ρ C hC hdisj
  have hcard : (C.1 \ ρ.support).card = 2 := by
    have := Finset.card_sdiff_add_card_inter C.1 ρ.support
    rw [hsupp, h3 C hC, Finset.card_singleton] at this
    omega
  unfold twoClauseCount
  apply Finset.card_pos.2
  refine ⟨_, Finset.mem_filter.2 ⟨hmem, ?_⟩⟩
  unfold Clause.width; simp [hcard]

theorem tri_expose2 {V : Finset α} {F : CNF α} (hm : Monotone F)
    (h3 : ∀ x ∈ F, x.1.card = 3)
    (hpair : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → (x.1 ∩ y.1).card ≤ 1) (ρ : Restriction V)
    (C C' : Clause α) (hC : C ∈ F) (hC' : C' ∈ F) (hne : C ≠ C')
    (hdisj : Disjoint C.1 ρ.pos) (hdisj' : Disjoint C'.1 ρ.pos) (x y : α)
    (hsupp : C.1 ∩ ρ.support = {x}) (hsupp' : C'.1 ∩ ρ.support = {y}) :
    2 ≤ twoClauseCount (restrictCNF F ρ) := by
  have hmem := tri_restrict_mem hm ρ C hC hdisj
  have hmem' := tri_restrict_mem hm ρ C' hC' hdisj'
  have hcard : (C.1 \ ρ.support).card = 2 := by
    have := Finset.card_sdiff_add_card_inter C.1 ρ.support
    rw [hsupp, h3 C hC, Finset.card_singleton] at this
    omega
  have hcard' : (C'.1 \ ρ.support).card = 2 := by
    have := Finset.card_sdiff_add_card_inter C'.1 ρ.support
    rw [hsupp', h3 C' hC', Finset.card_singleton] at this
    omega
  have hXne : (C.1 \ ρ.support, (∅ : Finset α)) ≠ (C'.1 \ ρ.support, (∅ : Finset α)) := by
    intro heq
    have heq1 : C.1 \ ρ.support = C'.1 \ ρ.support := congrArg Prod.fst heq
    have hsub : C.1 \ ρ.support ⊆ C.1 ∩ C'.1 := by
      intro z hz
      have hz' : z ∈ C'.1 \ ρ.support := heq1 ▸ hz
      exact Finset.mem_inter.2 ⟨(Finset.mem_sdiff.1 hz).1, (Finset.mem_sdiff.1 hz').1⟩
    have := Finset.card_le_card hsub
    have := hpair C hC C' hC' hne
    omega
  unfold twoClauseCount
  have hsub : ({(C.1 \ ρ.support, (∅ : Finset α)), (C'.1 \ ρ.support, (∅ : Finset α))} :
      Finset (Clause α)) ⊆ (restrictCNF F ρ).filter (fun c => c.width = 2) := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact Finset.mem_filter.2 ⟨hmem, by unfold Clause.width; simp [hcard]⟩
    · exact Finset.mem_filter.2 ⟨hmem', by unfold Clause.width; simp [hcard']⟩
  have := Finset.card_le_card hsub
  rwa [Finset.card_pair hXne] at this

theorem tri_unit {V : Finset α} {F : CNF α} (hm : Monotone F)
    (h3 : ∀ x ∈ F, x.1.card = 3) (ρ : Restriction V)
    (C : Clause α) (hC : C ∈ F) (hdisj : Disjoint C.1 ρ.pos) (x y : α) (hxy : x ≠ y)
    (hsupp : C.1 ∩ ρ.support = {x, y}) :
    ∃ z, (({z} : Finset α), (∅ : Finset α)) ∈ restrictCNF F ρ := by
  have hmem := tri_restrict_mem hm ρ C hC hdisj
  have hcard : (C.1 \ ρ.support).card = 1 := by
    have := Finset.card_sdiff_add_card_inter C.1 ρ.support
    rw [hsupp, h3 C hC, Finset.card_pair hxy] at this
    omega
  obtain ⟨z, hz⟩ := Finset.card_eq_one.1 hcard
  exact ⟨z, hz ▸ hmem⟩

end MajorityDepthThree.Exact.TRIAux

namespace MajorityDepthThree.Exact.TRIAux
open MajorityDepthThree.Exact

variable {α : Type} [DecidableEq α]

theorem tri_R1 {V : Finset α} {F : CNF α} {a b c d e f : α}
    (H : TriHyp V F a b c d e f) (hP : ({d, e, f} : Finset α) ⊆ V)
    (hN : ({a, b, c} : Finset α) ⊆ V) (hd : Disjoint ({d, e, f} : Finset α) {a, b, c}) :
    coverValue (transversals (V \ (triR V {d, e, f} {a, b, c} hP hN hd).support)
      (restrictCNF F (triR V {d, e, f} {a, b, c} hP hN hd))) r q ≤
      coverBudget 0 * p ^ (V \ (triR V {d, e, f} {a, b, c} hP hN hd).support).card := by
  have := tri_core H.hv H.hm H.hw H.hIH (triR V {d, e, f} {a, b, c} hP hN hd)
    ⟨d, by simp [Restriction.support, triR]⟩ rfl ∅ (Finset.empty_subset _)
    (fun C _ => Finset.disjoint_empty_right _) 0 (Or.inl (Nat.zero_le _))
  simpa using this

theorem tri_R2 {V : Finset α} {F : CNF α} {a b c d e f : α}
    (H : TriHyp V F a b c d e f) (hP : ({a, e} : Finset α) ⊆ V)
    (hN : ({b, c} : Finset α) ⊆ V) (hd : Disjoint ({a, e} : Finset α) {b, c}) :
    coverValue (transversals (V \ (triR V {a, e} {b, c} hP hN hd).support)
      (restrictCNF F (triR V {a, e} {b, c} hP hN hd))) r q ≤
      triW (triAct F d) * triW (triAct F f) * coverBudget 0 *
        p ^ (V \ (triR V {a, e} {b, c} hP hN hd).support).card := by
  obtain ⟨hab, hac, had, hae, haf, hbc, hbd, hbe, hbf, hcd, hce, hcf, hde, hdf, hef⟩ := H.ne
  obtain ⟨haV, hbV, hcV, hdV, heV, hfV⟩ := H.mem_V
  apply tri_w2 H _ ⟨a, by simp [Restriction.support, triR]⟩ rfl d f hdf
  · simp [Restriction.support, triR, hdV, had.symm, hde, hbd.symm, hcd.symm]
  · simp [Restriction.support, triR, hfV, haf.symm, hef.symm, hbf.symm, hcf.symm]
  · intro hx
    exact tri_iso H.hm _ rfl d {a, b, d} H.c1 (by simp) hx
      (Finset.not_disjoint_iff.2 ⟨a, by simp, by simp [triR]⟩)
  · intro hx
    exact tri_iso H.hm _ rfl f {a, c, f} H.c3 (by simp) hx
      (Finset.not_disjoint_iff.2 ⟨a, by simp, by simp [triR]⟩)
  · exact Or.inl (Nat.zero_le _)

theorem tri_R6 {V : Finset α} {F : CNF α} {a b c d e f : α}
    (H : TriHyp V F a b c d e f) (hP : ({a, b, e} : Finset α) ⊆ V)
    (hN : ({c, f} : Finset α) ⊆ V) (hd : Disjoint ({a, b, e} : Finset α) {c, f}) :
    coverValue (transversals (V \ (triR V {a, b, e} {c, f} hP hN hd).support)
      (restrictCNF F (triR V {a, b, e} {c, f} hP hN hd))) r q ≤
      triW (triAct F d) * coverBudget 0 *
        p ^ (V \ (triR V {a, b, e} {c, f} hP hN hd).support).card := by
  obtain ⟨hab, hac, had, hae, haf, hbc, hbd, hbe, hbf, hcd, hce, hcf, hde, hdf, hef⟩ := H.ne
  obtain ⟨haV, hbV, hcV, hdV, heV, hfV⟩ := H.mem_V
  apply tri_w1 H _ ⟨a, by simp [Restriction.support, triR]⟩ rfl d
  · simp [Restriction.support, triR, hdV, had.symm, hde, hbd.symm, hcd.symm, hdf]
  · intro hx
    exact tri_iso H.hm _ rfl d {a, b, d} H.c1 (by simp) hx
      (Finset.not_disjoint_iff.2 ⟨a, by simp, by simp [triR]⟩)
  · exact Or.inl (Nat.zero_le _)

theorem tri_R7 {V : Finset α} {F : CNF α} {a b c d e f : α}
    (H : TriHyp V F a b c d e f) (hP : ({a, b, f} : Finset α) ⊆ V)
    (hN : ({c, e} : Finset α) ⊆ V) (hd : Disjoint ({a, b, f} : Finset α) {c, e}) :
    coverValue (transversals (V \ (triR V {a, b, f} {c, e} hP hN hd).support)
      (restrictCNF F (triR V {a, b, f} {c, e} hP hN hd))) r q ≤
      triW (triAct F d) * coverBudget 0 *
        p ^ (V \ (triR V {a, b, f} {c, e} hP hN hd).support).card := by
  obtain ⟨hab, hac, had, hae, haf, hbc, hbd, hbe, hbf, hcd, hce, hcf, hde, hdf, hef⟩ := H.ne
  obtain ⟨haV, hbV, hcV, hdV, heV, hfV⟩ := H.mem_V
  apply tri_w1 H _ ⟨a, by simp [Restriction.support, triR]⟩ rfl d
  · simp [Restriction.support, triR, hdV, had.symm, hde, hbd.symm, hcd.symm, hdf]
  · intro hx
    exact tri_iso H.hm _ rfl d {a, b, d} H.c1 (by simp) hx
      (Finset.not_disjoint_iff.2 ⟨a, by simp, by simp [triR]⟩)
  · exact Or.inl (Nat.zero_le _)

/-- the second clause of an active `e` avoids `a, b, c` -/
theorem tri_other_e {V : Finset α} {F : CNF α} {a b c d e f : α}
    (H : TriHyp V F a b c d e f) (C : Clause α) (hC : C ∈ F) (heC : e ∈ C.1)
    (hne : C ≠ (({b, c, e} : Finset α), (∅ : Finset α))) :
    a ∉ C.1 ∧ b ∉ C.1 ∧ c ∉ C.1 := by
  obtain ⟨hab, hac, had, hae, haf, hbc, hbd, hbe, hbf, hcd, hce, hcf, hde, hdf, hef⟩ := H.ne
  apply H.free C hC
  · intro h; rw [h] at heC; simp [hae.symm, hbe.symm, hde.symm] at heC
  · intro h; apply hne; rw [tri_clause_eq H.hm hC, h]
  · intro h; rw [h] at heC; simp [hae.symm, hce.symm, hef] at heC

theorem tri_other_f {V : Finset α} {F : CNF α} {a b c d e f : α}
    (H : TriHyp V F a b c d e f) (C : Clause α) (hC : C ∈ F) (hfC : f ∈ C.1)
    (hne : C ≠ (({a, c, f} : Finset α), (∅ : Finset α))) :
    a ∉ C.1 ∧ b ∉ C.1 ∧ c ∉ C.1 := by
  obtain ⟨hab, hac, had, hae, haf, hbc, hbd, hbe, hbf, hcd, hce, hcf, hde, hdf, hef⟩ := H.ne
  apply H.free C hC
  · intro h; rw [h] at hfC; simp [haf.symm, hbf.symm, hdf.symm] at hfC
  · intro h; rw [h] at hfC; simp [hbf.symm, hcf.symm, hef.symm] at hfC
  · intro h; apply hne; rw [tri_clause_eq H.hm hC, h]

theorem tri_R5 {V : Finset α} {F : CNF α} {a b c d e f : α}
    (H : TriHyp V F a b c d e f) (hP : ({a, b} : Finset α) ⊆ V)
    (hN : ({c, e, f} : Finset α) ⊆ V) (hd : Disjoint ({a, b} : Finset α) {c, e, f}) :
    coverValue (transversals (V \ (triR V {a, b} {c, e, f} hP hN hd).support)
      (restrictCNF F (triR V {a, b} {c, e, f} hP hN hd))) r q ≤
      triW (triAct F d) * coverBudget (triI (triAct F e) + triI (triAct F f)) *
        p ^ (V \ (triR V {a, b} {c, e, f} hP hN hd).support).card := by
  obtain ⟨hab, hac, had, hae, haf, hbc, hbd, hbe, hbf, hcd, hce, hcf, hde, hdf, hef⟩ := H.ne
  obtain ⟨haV, hbV, hcV, hdV, heV, hfV⟩ := H.mem_V
  set ρ := triR V {a, b} {c, e, f} hP hN hd with hρ
  have hsupp : ρ.support = {a, b} ∪ {c, e, f} := rfl
  have hpos : ρ.pos = {a, b} := rfl
  apply tri_w1 H _ ⟨a, by simp [hsupp]⟩ rfl d
  · simp [hsupp, hdV, had.symm, hde, hbd.symm, hcd.symm, hdf]
  · intro hx
    exact tri_iso H.hm _ rfl d {a, b, d} H.c1 (by simp) hx
      (Finset.not_disjoint_iff.2 ⟨a, by simp, by simp [hpos]⟩)
  · by_cases he : triAct F e <;> by_cases hf : triAct F f
    · rw [triI_pos he, triI_pos hf]
      obtain ⟨Ce, hCe, heC, hneE⟩ := tri_active e (({b, c, e} : Finset α), (∅ : Finset α)) he
      obtain ⟨Cf, hCf, hfC, hneF⟩ := tri_active f (({a, c, f} : Finset α), (∅ : Finset α)) hf
      obtain ⟨haE, hbE, hcE⟩ := tri_other_e H Ce hCe heC hneE
      obtain ⟨haF, hbF, hcF⟩ := tri_other_f H Cf hCf hfC hneF
      have hdisjE : Disjoint Ce.1 ρ.pos := by
        rw [hpos, Finset.disjoint_right]; intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl <;> assumption
      by_cases hfe : f ∈ Ce.1
      · right
        refine tri_unit H.hm H.h3 ρ Ce hCe hdisjE e f hef ?_
        ext y
        simp only [hsupp, Finset.mem_inter, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨hy, (rfl | rfl) | (rfl | rfl | rfl)⟩ <;> simp_all
        · rintro (rfl | rfl) <;> simp_all
      · left
        have heF : e ∉ Cf.1 := by
          intro heF
          by_cases hEF : Ce = Cf
          · rw [hEF] at hfe; exact hfe hfC
          · refine tri_deg3 H.hdeg e _ Ce Cf H.c2 hCe hCf (by simp) heC heF
              (Ne.symm hneE) (Ne.symm hneF ∘ fun h => ?_) hEF
            exfalso; rw [← h] at hfC; simp [haf.symm, hbf.symm, hcf.symm, hef.symm] at hfC
        have hdisjF : Disjoint Cf.1 ρ.pos := by
          rw [hpos, Finset.disjoint_right]; intro y hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl <;> assumption
        refine tri_expose2 H.hm H.h3 H.hpair ρ Ce Cf hCe hCf
          (fun h => hfe (h ▸ hfC)) hdisjE hdisjF e f ?_ ?_
        · ext y
          simp only [hsupp, Finset.mem_inter, Finset.mem_union, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨hy, (rfl | rfl) | (rfl | rfl | rfl)⟩ <;> simp_all
          · rintro rfl; simp_all
        · ext y
          simp only [hsupp, Finset.mem_inter, Finset.mem_union, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨hy, (rfl | rfl) | (rfl | rfl | rfl)⟩ <;> simp_all
          · rintro rfl; simp_all
    · rw [triI_pos he, triI_neg hf]
      left
      obtain ⟨Ce, hCe, heC, hneE⟩ := tri_active e (({b, c, e} : Finset α), (∅ : Finset α)) he
      obtain ⟨haE, hbE, hcE⟩ := tri_other_e H Ce hCe heC hneE
      have hfe : f ∉ Ce.1 := by
        intro hfe
        have := tri_inactive f _ H.c3 (by simp) hf Ce hCe hfe
        rw [this] at heC; simp [hae.symm, hce.symm, hef] at heC
      have hdisjE : Disjoint Ce.1 ρ.pos := by
        rw [hpos, Finset.disjoint_right]; intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl <;> assumption
      refine tri_expose1 H.hm H.h3 ρ Ce hCe hdisjE e ?_
      ext y
      simp only [hsupp, Finset.mem_inter, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hy, (rfl | rfl) | (rfl | rfl | rfl)⟩ <;> simp_all
      · rintro rfl; simp_all
    · rw [triI_neg he, triI_pos hf]
      left
      obtain ⟨Cf, hCf, hfC, hneF⟩ := tri_active f (({a, c, f} : Finset α), (∅ : Finset α)) hf
      obtain ⟨haF, hbF, hcF⟩ := tri_other_f H Cf hCf hfC hneF
      have hef' : e ∉ Cf.1 := by
        intro hef'
        have := tri_inactive e _ H.c2 (by simp) he Cf hCf hef'
        rw [this] at hfC; simp [hbf.symm, hcf.symm, hef.symm] at hfC
      have hdisjF : Disjoint Cf.1 ρ.pos := by
        rw [hpos, Finset.disjoint_right]; intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl <;> assumption
      refine tri_expose1 H.hm H.h3 ρ Cf hCf hdisjF f ?_
      ext y
      simp only [hsupp, Finset.mem_inter, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hy, (rfl | rfl) | (rfl | rfl | rfl)⟩ <;> simp_all
      · rintro rfl; simp_all
    · rw [triI_neg he, triI_neg hf]
      exact Or.inl (Nat.zero_le _)

end MajorityDepthThree.Exact.TRIAux

namespace MajorityDepthThree.Exact.TRIAux
open MajorityDepthThree.Exact

theorem tri_num (Ad Ae Af : Prop) :
    (2 ^ 3 : ℝ)⁻¹ * q ^ 3 +
      (triW Ad * triW Af * (2 ^ 2)⁻¹ * q ^ 2 +
        (triW Ae * triW Ad * (2 ^ 2)⁻¹ * q ^ 2 +
          (triW Af * triW Ae * (2 ^ 2)⁻¹ * q ^ 2 +
            (triW Ad * coverBudget (triI Ae + triI Af) * (2 ^ 2)⁻¹ * q ^ 3 +
              ((1 - q) * triW Ad * (2 ^ 3)⁻¹ * q ^ 2 +
                ((1 - q) * triW Ad * (2 ^ 3)⁻¹ * q ^ 2 +
                  (triW Ae * coverBudget (triI Af + triI Ad) * (2 ^ 2)⁻¹ * q ^ 3 +
                    ((1 - q) * triW Ae * (2 ^ 3)⁻¹ * q ^ 2 +
                      ((1 - q) * triW Ae * (2 ^ 3)⁻¹ * q ^ 2 +
                        (triW Af * coverBudget (triI Ad + triI Ae) * (2 ^ 2)⁻¹ * q ^ 3 +
                          ((1 - q) * triW Af * (2 ^ 3)⁻¹ * q ^ 2 +
                            (1 - q) * triW Af * (2 ^ 3)⁻¹ * q ^ 2))))))))))) ≤ 1 := by
  obtain ⟨hq2, hpq, hrq, hrp, hq0, hp0, hr0, hqlo, hqhi, hplo, hphi, hc0, hc1, hc2, hc3, hc3lo,
    h32, h21, h10, hbeta, hb0, hb1, hbud, hanti, hB0, hB1, hB2, hB3⟩ := Cover.constants
  have hc1' : c₁ = (6 + 3 * q) / 10 := by
    rw [hc1, div_eq_div_iff (by linarith) (by norm_num)]; nlinarith
  have hc2' : c₂ = (42 + 36 * q) / 100 := by rw [hc2, hc1']; nlinarith
  have hq3 : q ^ 3 = 2 / 3 * q := by rw [pow_succ, hq2]
  have hq4 : q ^ 4 = 4 / 9 := by rw [show q ^ 4 = (q ^ 2) ^ 2 by ring, hq2]; norm_num
  have hq5 : q ^ 5 = 4 / 9 * q := by rw [pow_succ, hq4]
  have hq6 : q ^ 6 = 8 / 27 := by rw [show q ^ 6 = (q ^ 2) ^ 3 by ring, hq2]; norm_num
  have hq7 : q ^ 7 = 8 / 27 * q := by rw [pow_succ, hq6]
  have hq8 : q ^ 8 = 16 / 81 := by rw [show q ^ 8 = (q ^ 2) ^ 4 by ring, hq2]; norm_num
  by_cases hAd : Ad <;> by_cases hAe : Ae <;> by_cases hAf : Af <;>
    simp only [triW_pos, triW_neg, triI_pos, triI_neg, hAd, hAe, hAf, not_false_eq_true,
      hbeta, Nat.reduceAdd, hB0, hB1, hB2, hc2', hc1', add_zero, zero_add] <;>
    ring_nf <;> simp only [hq2, hq3, hq4, hq5, hq6, hq7, hq8] <;>  ring_nf <;> linarith

end MajorityDepthThree.Exact.TRIAux

namespace MajorityDepthThree.Exact.TRIAux
open MajorityDepthThree.Exact

variable {α : Type} [DecidableEq α]

set_option maxHeartbeats 1000000 in
theorem tri_covnum (S : Finset α) (a b c d e f : α)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (haf : a ≠ f) (hbc : b ≠ c)
    (hbd : b ≠ d) (hbe : b ≠ e) (hbf : b ≠ f) (hcd : c ≠ d) (hce : c ≠ e) (hcf : c ≠ f)
    (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f)
    (ht1 : a ∈ S ∨ b ∈ S ∨ d ∈ S) (ht2 : b ∈ S ∨ c ∈ S ∨ e ∈ S) (ht3 : a ∈ S ∨ c ∈ S ∨ f ∈ S) :
    1 ≤
    (if {d, e, f} ⊆ S ∧ ∀ x ∈ ({a, b, c} : Finset α), x ∈ S → x = a ∨ x = b ∨ x = c then 1 * q ^ (S ∩ {a, b, c}).card else 0) +
      ((if {a, e} ⊆ S ∧ ∀ x ∈ ({b, c} : Finset α), x ∈ S → x = a ∨ x = b ∨ x = c then 1 * q ^ (S ∩ {b, c}).card else 0) +
        ((if {b, f} ⊆ S ∧ ∀ x ∈ ({c, a} : Finset α), x ∈ S → x = a ∨ x = b ∨ x = c then 1 * q ^ (S ∩ {c, a}).card else 0) +
          ((if {c, d} ⊆ S ∧ ∀ x ∈ ({a, b} : Finset α), x ∈ S → x = a ∨ x = b ∨ x = c then 1 * q ^ (S ∩ {a, b}).card else 0) +
            ((if {a, b} ⊆ S ∧ ∀ x ∈ ({c, e, f} : Finset α), x ∈ S → x = a ∨ x = b ∨ x = c then 1 * q ^ (S ∩ {c, e, f}).card else 0) +
              ((if {a, b, e} ⊆ S ∧ ∀ x ∈ ({c, f} : Finset α), x ∈ S → x = a ∨ x = b ∨ x = c then (1 - q) * q ^ (S ∩ {c, f}).card else 0) +
                ((if {a, b, f} ⊆ S ∧ ∀ x ∈ ({c, e} : Finset α), x ∈ S → x = a ∨ x = b ∨ x = c then (1 - q) * q ^ (S ∩ {c, e}).card
                  else 0) +
                  ((if {b, c} ⊆ S ∧ ∀ x ∈ ({a, f, d} : Finset α), x ∈ S → x = a ∨ x = b ∨ x = c then 1 * q ^ (S ∩ {a, f, d}).card
                    else 0) +
                    ((if {b, c, f} ⊆ S ∧ ∀ x ∈ ({a, d} : Finset α), x ∈ S → x = a ∨ x = b ∨ x = c then (1 - q) * q ^ (S ∩ {a, d}).card
                      else 0) +
                      ((if {b, c, d} ⊆ S ∧ ∀ x ∈ ({a, f} : Finset α), x ∈ S → x = a ∨ x = b ∨ x = c then (1 - q) * q ^ (S ∩ {a, f}).card
                        else 0) +
                        ((if {c, a} ⊆ S ∧ ∀ x ∈ ({b, d, e} : Finset α), x ∈ S → x = a ∨ x = b ∨ x = c then
                            1 * q ^ (S ∩ {b, d, e}).card
                          else 0) +
                          ((if {c, a, d} ⊆ S ∧ ∀ x ∈ ({b, e} : Finset α), x ∈ S → x = a ∨ x = b ∨ x = c then
                              (1 - q) * q ^ (S ∩ {b, e}).card
                            else 0) +
                            ((if {c, a, e} ⊆ S ∧ ∀ x ∈ ({b, d} : Finset α), x ∈ S → x = a ∨ x = b ∨ x = c then
                                (1 - q) * q ^ (S ∩ {b, d}).card
                              else 0) +
                              0)))))))))))) := by
  obtain ⟨hq2, -, -, -, hq0, -, -, hqlo, hqhi, -⟩ := Cover.constants
  have hq3 : q ^ 3 = 2 / 3 * q := by rw [pow_succ, hq2]
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> by_cases hc : c ∈ S <;>
    by_cases hd : d ∈ S <;> by_cases he : e ∈ S <;> by_cases hf : f ∈ S <;>
    simp only [ha, hb, hc, hd, he, hf, or_false, false_or, or_self] at ht1 ht2 ht3 <;>
    simp [ha, hb, hc, hd, he, hf, hab, hac, had, hae, haf, hbc, hbd, hbe, hbf, hcd, hce, hcf,
      hde, hdf, hef, hab.symm, hac.symm, had.symm, hae.symm, haf.symm, hbc.symm, hbd.symm,
      hbe.symm, hbf.symm, hcd.symm, hce.symm, hcf.symm, hde.symm, hdf.symm, hef.symm,
      Finset.insert_subset_iff, Finset.inter_insert_of_mem, Finset.inter_insert_of_notMem,
      Finset.inter_singleton_of_mem, Finset.inter_singleton_of_notMem, Finset.card_insert_eq_ite] <;>
    (try ring_nf) <;> (try simp only [hq2, hq3]) <;> (try ring_nf) <;> nlinarith

end MajorityDepthThree.Exact.TRIAux

namespace MajorityDepthThree.Exact.TRIAux
open MajorityDepthThree.Exact

variable {α : Type} [DecidableEq α]

theorem tri_meet {V : Finset α} {F : CNF α} {S : Finset α} (hS : S ∈ transversals V F)
    (x y z : α) (h : (({x, y, z} : Finset α), (∅ : Finset α)) ∈ F) :
    x ∈ S ∨ y ∈ S ∨ z ∈ S := by
  have := (tri_mem_trans.1 hS).2 _ h
  unfold Clause.Holds at this
  rcases this with ⟨w, hw⟩ | ⟨w, hw⟩
  · rw [Finset.mem_inter] at hw
    obtain ⟨hwS, hw⟩ := hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> tauto
  · simp at hw

theorem tri_main (V : Finset α) (F : CNF α)
    (hv : ValidCNF V F) (hm : Monotone F) (hw : Width 3 F) (hIH : CoverIH α V.card)
    (h3 : ∀ e ∈ F, e.1.card = 3)
    (hpair : ∀ e ∈ F, ∀ e' ∈ F, e ≠ e' → (e.1 ∩ e'.1).card ≤ 1)
    (hdeg : ∀ x : α, (F.filter (fun e => x ∈ e.1)).card ≤ 2)
    (a b c d e f : α) (hdist : [a, b, c, d, e, f].Nodup)
    (h1 : (({a, b, d} : Finset α), (∅ : Finset α)) ∈ F)
    (h2 : (({b, c, e} : Finset α), (∅ : Finset α)) ∈ F)
    (h3' : (({a, c, f} : Finset α), (∅ : Finset α)) ∈ F) :
    coverValue (transversals V F) r q ≤ p ^ V.card := by
  classical
  have H : TriHyp V F a b c d e f := ⟨hv, hm, hw, hIH, h3, hpair, hdeg, hdist, h1, h2, h3'⟩
  obtain ⟨hab, hac, had, hae, haf, hbc, hbd, hbe, hbf, hcd, hce, hcf, hde, hdf, hef⟩ := H.ne
  obtain ⟨haV, hbV, hcV, hdV, heV, hfV⟩ := H.mem_V
  obtain ⟨hq2, hpq, hrq, hrp, hq0, hp0, hr0, hqlo, hqhi, hplo, hphi, hc0, hc1, hc2, hc3, hc3lo,
    h32, h21, h10, hbeta, hb0, hb1, hbud, hanti, hB0, hB1, hB2, hB3⟩ := Cover.constants
  have s2 : ∀ x y : α, x ∈ V → y ∈ V → ({x, y} : Finset α) ⊆ V := by
    intro x y hx hy z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have s3 : ∀ x y w : α, x ∈ V → y ∈ V → w ∈ V → ({x, y, w} : Finset α) ⊆ V := by
    intro x y w hx hy hw z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have hne' := (⟨hab, hac, had, hae, haf, hbc, hbd, hbe, hbf, hcd, hce, hcf, hde, hdf, hef,
    hab.symm, hac.symm, had.symm, hae.symm, haf.symm, hbc.symm, hbd.symm, hbe.symm, hbf.symm,
    hcd.symm, hce.symm, hcf.symm, hde.symm, hdf.symm, hef.symm⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
      _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
  let R1 := triR V {d, e, f} {a, b, c} (s3 _ _ _ hdV heV hfV) (s3 _ _ _ haV hbV hcV)
    (by simp [hne'])
  let R2 := triR V {a, e} {b, c} (s2 _ _ haV heV) (s2 _ _ hbV hcV) (by simp [hne'])
  let R3 := triR V {b, f} {c, a} (s2 _ _ hbV hfV) (s2 _ _ hcV haV) (by simp [hne'])
  let R4 := triR V {c, d} {a, b} (s2 _ _ hcV hdV) (s2 _ _ haV hbV) (by simp [hne'])
  let R5 := triR V {a, b} {c, e, f} (s2 _ _ haV hbV) (s3 _ _ _ hcV heV hfV) (by simp [hne'])
  let R6 := triR V {a, b, e} {c, f} (s3 _ _ _ haV hbV heV) (s2 _ _ hcV hfV) (by simp [hne'])
  let R7 := triR V {a, b, f} {c, e} (s3 _ _ _ haV hbV hfV) (s2 _ _ hcV heV) (by simp [hne'])
  let R8 := triR V {b, c} {a, f, d} (s2 _ _ hbV hcV) (s3 _ _ _ haV hfV hdV) (by simp [hne'])
  let R9 := triR V {b, c, f} {a, d} (s3 _ _ _ hbV hcV hfV) (s2 _ _ haV hdV) (by simp [hne'])
  let R10 := triR V {b, c, d} {a, f} (s3 _ _ _ hbV hcV hdV) (s2 _ _ haV hfV) (by simp [hne'])
  let R11 := triR V {c, a} {b, d, e} (s2 _ _ hcV haV) (s3 _ _ _ hbV hdV heV) (by simp [hne'])
  let R12 := triR V {c, a, d} {b, e} (s3 _ _ _ hcV haV hdV) (s2 _ _ hbV heV) (by simp [hne'])
  let R13 := triR V {c, a, e} {b, d} (s3 _ _ _ hcV haV heV) (s2 _ _ hbV hdV) (by simp [hne'])
  let ρ : Fin 13 → Restriction V := ![R1, R2, R3, R4, R5, R6, R7, R8, R9, R10, R11, R12, R13]
  let δ : ℝ := 1 - q
  let coeff : Fin 13 → ℝ := ![1, 1, 1, 1, 1, δ, δ, 1, δ, δ, 1, δ, δ]
  let W : α → ℝ := fun x => triW (triAct F x)
  let B : α → α → ℝ := fun x y => coverBudget (triI (triAct F x) + triI (triAct F y))
  let ω : Fin 13 → ℝ := ![coverBudget 0, W d * W f * coverBudget 0, W e * W d * coverBudget 0,
    W f * W e * coverBudget 0, W d * B e f, W d * coverBudget 0, W d * coverBudget 0,
    W e * B f d, W e * coverBudget 0, W e * coverBudget 0,
    W f * B d e, W f * coverBudget 0, W f * coverBudget 0]
  have hcoeff : ∀ i, 0 ≤ coeff i := by
    intro i; fin_cases i <;> simp [coeff, δ] <;> linarith
  have hres : ∀ i, coverValue (transversals (V \ (ρ i).support) (restrictCNF F (ρ i))) r q ≤
      ω i * p ^ (V \ (ρ i).support).card := by
    intro i
    fin_cases i
    · exact tri_R1 H _ _ _
    · exact tri_R2 H _ _ _
    · exact tri_R2 H.rot _ _ _
    · exact tri_R2 H.rot.rot _ _ _
    · exact tri_R5 H _ _ _
    · exact tri_R6 H _ _ _
    · exact tri_R7 H _ _ _
    · exact tri_R5 H.rot _ _ _
    · exact tri_R6 H.rot _ _ _
    · exact tri_R7 H.rot _ _ _
    · exact tri_R5 H.rot.rot _ _ _
    · exact tri_R6 H.rot.rot _ _ _
    · exact tri_R7 H.rot.rot _ _ _
  have hcov : ∀ S ∈ transversals V F,
      1 ≤ ∑ i ∈ Finset.univ.filter (fun i => Compatible (transversals V F) (ρ i) S),
        coeff i * q ^ (S ∩ (ρ i).neg).card := by
    intro S hS
    have ht1' := tri_meet hS a b d h1
    have ht2' := tri_meet hS b c e h2
    have ht3' := tri_meet hS a c f h3'
    have key : ∀ i, ((ρ i).pos ⊆ S ∧ ∀ x ∈ (ρ i).neg, x ∈ S → x = a ∨ x = b ∨ x = c) →
        Compatible (transversals V F) (ρ i) S := by
      intro i hi
      fin_cases i <;>
        exact tri_compat H _ rfl S hS hi.1 hi.2 (by simp [ρ, R1, R2, R3, R4, R5, R6, R7, R8, R9,
          R10, R11, R12, R13, triR, hne']) (by simp [ρ, R1, R2, R3, R4, R5, R6, R7, R8, R9,
          R10, R11, R12, R13, triR, hne']) (by simp [ρ, R1, R2, R3, R4, R5, R6, R7, R8, R9,
          R10, R11, R12, R13, triR, hne'])
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
      (s := Finset.univ.filter (fun i => (ρ i).pos ⊆ S ∧
        ∀ x ∈ (ρ i).neg, x ∈ S → x = a ∨ x = b ∨ x = c)) ?_ ?_)
    rotate_left
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact key i hi
    · intro i _ _
      exact mul_nonneg (hcoeff i) (pow_nonneg hq0.le _)
    rw [Finset.sum_filter]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, ρ, coeff, R1, R2, R3, R4, R5, R6, R7, R8,
      R9, R10, R11, R12, R13, triR, Matrix.cons_val_zero, Matrix.cons_val_succ]
    simp only [δ]
    exact tri_covnum S a b c d e f hab hac had hae haf hbc hbd hbe hbf hcd hce hcf hde hdf hef
      ht1' ht2' ht3'
  have hmain := Cover.restriction_cover_bound V F hv ρ coeff ω hcoeff hcov hres
  refine hmain.trans ?_
  have hpn : 0 ≤ p ^ V.card := pow_nonneg hp0.le _
  suffices hs : (∑ i, coeff i * ω i * (1 / 2 : ℝ) ^ (ρ i).pos.card * q ^ (ρ i).neg.card) ≤ 1 by
    nlinarith
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, ρ, coeff, ω, R1, R2, R3, R4, R5, R6, R7, R8,
    R9, R10, R11, R12, R13, triR, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.succ_zero_eq_one]
  simp [hne', hB0]
  simp only [δ, W, B]
  exact tri_num _ _ _

end MajorityDepthThree.Exact.TRIAux

open MajorityDepthThree.Exact MajorityDepthThree.Exact.TRIAux

theorem solution {α : Type} [DecidableEq α] (V : Finset α) (F : CNF α)
    (hv : ValidCNF V F) (hm : Monotone F) (hw : Width 3 F) (hIH : CoverIH α V.card)
    (h3 : ∀ e ∈ F, e.1.card = 3)
    (hpair : ∀ e ∈ F, ∀ e' ∈ F, e ≠ e' → (e.1 ∩ e'.1).card ≤ 1)
    (hdeg : ∀ x : α, (F.filter (fun e => x ∈ e.1)).card ≤ 2)
    (a b c d e f : α) (hdist : [a, b, c, d, e, f].Nodup)
    (h1 : (({a, b, d} : Finset α), (∅ : Finset α)) ∈ F)
    (h2 : (({b, c, e} : Finset α), (∅ : Finset α)) ∈ F)
    (h3' : (({a, c, f} : Finset α), (∅ : Finset α)) ∈ F) :
    coverValue (transversals V F) r q ≤ p ^ V.card :=
  tri_main V F hv hm hw hIH h3 hpair hdeg a b c d e f hdist h1 h2 h3'
