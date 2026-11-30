-- Prove2me | solution 1 for MajorityDepthThree.Exact.Cover.case_S4_path
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T21:19:53.837506+00:00
-- url     : https://prove2.me/submissions/d7655e7c-2fa0-4b8c-882c-49cb159cbe29

import Definitions.hex_1b.hex_7b.Def_MajorityDepthThree_Exact_CoverInduction
import Theorems.hex_2e.hex_39.Thm_MajorityDepthThree_Exact_Cover_restriction_cover_bound
import Theorems.hex_a8.hex_36.Thm_MajorityDepthThree_Exact_Cover_compatible_of_hits
import Theorems.hex_e3.hex_53.Thm_MajorityDepthThree_Exact_Cover_restrict_IH
import Theorems.hex_d1.hex_75.Thm_MajorityDepthThree_Exact_Cover_constants
set_option autoImplicit false

namespace MajorityDepthThree.Exact.S4Aux
open MajorityDepthThree.Exact

variable {α : Type} [DecidableEq α]

def rPN (V P N : Finset α) (hP : P ⊆ V) (hN : N ⊆ V) (hd : Disjoint P N) : Restriction V where
  pos := P
  neg := N
  pos_sub := hP
  neg_sub := hN
  disjoint := hd
  extra := ∅
  extra_valid := by intro c hc; simp at hc

theorem S4_mem_T {V : Finset α} {F : CNF α} {S : Finset α} (hS : S ∈ transversals V F) :
    S ⊆ V ∧ ∀ c ∈ F, c.Holds S := by
  simp only [transversals, Finset.mem_filter, Finset.mem_powerset] at hS
  exact hS

theorem S4_hit {V : Finset α} {F : CNF α} (hm : Monotone F) {S : Finset α}
    (hS : S ∈ transversals V F) {c : Clause α} (hc : c ∈ F) : ∃ x ∈ c.1, x ∈ S := by
  have h := (S4_mem_T hS).2 c hc
  rcases h with ⟨x, hx⟩ | ⟨x, hx⟩
  · rw [Finset.mem_inter] at hx; exact ⟨x, hx.2, hx.1⟩
  · rw [hm c hc] at hx; simp at hx

theorem S4_pair {V : Finset α} {F : CNF α} (hm : Monotone F) {S : Finset α}
    (hS : S ∈ transversals V F) {a b : α}
    (hc : (({a, b} : Finset α), (∅ : Finset α)) ∈ F) : a ∈ S ∨ b ∈ S := by
  obtain ⟨x, hx, hxS⟩ := S4_hit hm hS hc
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact Or.inl hxS
  · exact Or.inr hxS

theorem S4_compat_loc {V : Finset α} {F : CNF α} (hv : ValidCNF V F) (hm : Monotone F)
    (ρ : Restriction V) (hext : ρ.extra = ∅) {S : Finset α} (hS : S ∈ transversals V F)
    (hpos : ρ.pos ⊆ S)
    (hloc : ∀ c ∈ F, Disjoint c.1 ρ.pos → ∀ x ∈ c.1, x ∈ ρ.neg → x ∉ S) :
    Compatible (transversals V F) ρ S := by
  apply Cover.compatible_of_hits V F hv hm ρ S hS hpos
  · intro c hc hdis
    obtain ⟨x, hxc, hxS⟩ := S4_hit hm hS hc
    refine ⟨x, hxc, hxS, ?_⟩
    simp only [Restriction.support, Finset.mem_union, not_or]
    exact ⟨fun h => Finset.disjoint_left.mp hdis hxc h, fun h => hloc c hc hdis x hxc h hxS⟩
  · rw [hext]; intro c hc; simp at hc

theorem S4_compat_sc {V : Finset α} {F : CNF α} (hv : ValidCNF V F) (hm : Monotone F)
    (ρ : Restriction V) (hext : ρ.extra = ∅) {S : Finset α} (hS : S ∈ transversals V F)
    (hpos : ρ.pos ⊆ S) (hneg : Disjoint S ρ.neg) :
    Compatible (transversals V F) ρ S :=
  S4_compat_loc hv hm ρ hext hS hpos
    (fun _ _ _ _ _ hx hxS => Finset.disjoint_left.mp hneg hxS hx)

theorem S4_cov_sub {k : ℕ} (P : Fin k → Prop) [DecidablePred P] (g : Fin k → ℝ)
    (hg : ∀ i, 0 ≤ g i) (J : Finset (Fin k)) (hJ : ∀ i ∈ J, P i) (h : 1 ≤ ∑ i ∈ J, g i) :
    1 ≤ ∑ i ∈ Finset.univ.filter P, g i :=
  h.trans (Finset.sum_le_sum_of_subset_of_nonneg
    (by intro i hi; simp [hJ i hi]) (fun i _ _ => hg i))

theorem S4_qpow_ge {S N : Finset α} : q ^ N.card ≤ q ^ (S ∩ N).card := by
  obtain ⟨_, _, _, _, hq0, _, _, _, hqu, _⟩ := Cover.constants
  exact pow_le_pow_of_le_one hq0.le (by linarith) (Finset.card_le_card Finset.inter_subset_right)

theorem S4_qpow_one {S N : Finset α} (h : Disjoint S N) : q ^ (S ∩ N).card = 1 := by
  rw [Finset.disjoint_iff_inter_eq_empty.mp h]; simp

theorem S4_qpow_nonneg (n : ℕ) : 0 ≤ q ^ n := by
  obtain ⟨_, _, _, _, hq0, _⟩ := Cover.constants
  exact pow_nonneg hq0.le _

theorem S4_res {V : Finset α} {F : CNF α} (hv : ValidCNF V F) (hm : Monotone F) (hw : Width 3 F)
    (hIH : CoverIH α V.card) (ρ : Restriction V) (hne : ρ.support.Nonempty)
    (hext : ρ.extra = ∅) (k : ℕ) (hk : k ≤ twoClauseCount (restrictCNF F ρ)) :
    coverValue (transversals (V \ ρ.support) (restrictCNF F ρ)) r q ≤
      coverBudget k * p ^ (V \ ρ.support).card := by
  have h := Cover.restrict_IH V F hv hm hw hIH ρ hne
    (by rw [hext]; intro c hc; simp at hc) (by rw [hext]; intro c hc; simp at hc)
  obtain ⟨_, _, _, _, _, hp0, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hanti, -⟩ :=
    Cover.constants
  exact h.trans (mul_le_mul_of_nonneg_right (hanti _ _ hk) (pow_nonneg hp0.le _))

theorem S4_count (G : CNF α) (W : Finset (Finset α))
    (hW : ∀ X ∈ W, (X, (∅ : Finset α)) ∈ G ∧ X.card = 2) : W.card ≤ twoClauseCount G := by
  unfold twoClauseCount
  rw [← Finset.card_image_of_injective W (f := fun X => (X, (∅ : Finset α)))
    (by intro X Y h; exact (Prod.ext_iff.mp h).1)]
  apply Finset.card_le_card
  intro c hc
  obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hc
  rw [Finset.mem_filter]
  exact ⟨(hW X hX).1, by simp [Clause.width, (hW X hX).2]⟩

theorem S4_mem_restrict {V : Finset α} {F : CNF α} (hm : Monotone F) (ρ : Restriction V)
    {c : Clause α} (hc : c ∈ F) (hd : Disjoint c.1 ρ.pos) :
    (c.1 \ ρ.support, (∅ : Finset α)) ∈ restrictCNF F ρ := by
  unfold restrictCNF
  apply Finset.mem_union_left
  apply Finset.mem_image.mpr
  refine ⟨c, Finset.mem_filter.mpr ⟨hc, hd, by rw [hm c hc]; exact Finset.disjoint_empty_left _⟩, ?_⟩
  rw [hm c hc]; simp

/-- one 2-clause survives -/
theorem S4_one {V : Finset α} {F : CNF α} (hm : Monotone F) (ρ : Restriction V)
    {c : Clause α} (hc : c ∈ F) (hd : Disjoint c.1 ρ.pos) (h2 : (c.1 \ ρ.support).card = 2) :
    1 ≤ twoClauseCount (restrictCNF F ρ) := by
  have := S4_count (restrictCNF F ρ) {c.1 \ ρ.support} (by
    intro X hX; rw [Finset.mem_singleton] at hX; subst hX
    exact ⟨S4_mem_restrict hm ρ hc hd, h2⟩)
  simpa using this

theorem S4_valid_pair {V : Finset α} {F : CNF α} (hv : ValidCNF V F) {a b : α}
    (h : (({a, b} : Finset α), (∅ : Finset α)) ∈ F) : a ∈ V ∧ b ∈ V := by
  have := (hv _ h).1
  exact ⟨this (by simp), this (by simp)⟩

/-- branch on `x`: `x = 1`, or `x = 0` and all neighbours `Y` set to one. -/
theorem S4_branch {V : Finset α} {F : CNF α} (hv : ValidCNF V F) (hm : Monotone F)
    (hw : Width 3 F) (hIH : CoverIH α V.card) (x : α) (Y : Finset α) (hxV : x ∈ V)
    (hYV : Y ⊆ V) (hxY : x ∉ Y)
    (hY : ∀ y ∈ Y, (({x, y} : Finset α), (∅ : Finset α)) ∈ F) (k1 k2 : ℕ)
    (hk1 : ∀ ρ : Restriction V, ρ.pos = {x} → ρ.neg = ∅ → k1 ≤ twoClauseCount (restrictCNF F ρ))
    (hk2 : ∀ ρ : Restriction V, ρ.pos = Y → ρ.neg = {x} →
      k2 ≤ twoClauseCount (restrictCNF F ρ)) :
    coverValue (transversals V F) r q ≤
      (coverBudget k1 * (1 / 2) + coverBudget k2 * (1 / 2) ^ Y.card * q) * p ^ V.card := by
  classical
  let ρ1 := rPN V {x} ∅ (by simpa using hxV) (Finset.empty_subset _) (Finset.disjoint_empty_right _)
  let ρ2 := rPN V Y {x} hYV (by simpa using hxV) (by simpa using hxY)
  have h := Cover.restriction_cover_bound V F hv ![ρ1, ρ2] ![1, 1]
    ![coverBudget k1, coverBudget k2] (by intro i; fin_cases i <;> simp) ?_ ?_
  · refine h.trans_eq ?_
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ρ1, ρ2, rPN,
      Finset.card_singleton, Finset.card_empty]
    ring
  · intro S hS
    by_cases hx : x ∈ S
    · apply S4_cov_sub _ _ (fun i => mul_nonneg (by fin_cases i <;> simp) (S4_qpow_nonneg _)) {0}
      · intro i hi; rw [Finset.mem_singleton] at hi; subst hi
        exact S4_compat_sc hv hm ρ1 rfl hS (by simpa [ρ1, rPN] using hx)
          (by simp [ρ1, rPN])
      · simp [ρ1, rPN]
    · have hYS : Y ⊆ S := by
        intro y hy
        rcases S4_pair hm hS (hY y hy) with h | h
        · exact absurd h hx
        · exact h
      apply S4_cov_sub _ _ (fun i => mul_nonneg (by fin_cases i <;> simp) (S4_qpow_nonneg _)) {1}
      · intro i hi; rw [Finset.mem_singleton] at hi; subst hi
        exact S4_compat_sc hv hm ρ2 rfl hS hYS (by simpa [ρ2, rPN] using hx)
      · simp only [Finset.sum_singleton, Matrix.cons_val_one, Matrix.cons_val_zero, one_mul]
        rw [S4_qpow_one (by simpa [ρ2, rPN] using hx)]
  · intro i
    fin_cases i
    · exact S4_res hv hm hw hIH ρ1 ⟨x, by simp [ρ1, rPN, Restriction.support]⟩ rfl k1
        (hk1 ρ1 rfl rfl)
    · exact S4_res hv hm hw hIH ρ2 ⟨x, by simp [ρ2, rPN, Restriction.support]⟩ rfl k2
        (hk2 ρ2 rfl rfl)

end MajorityDepthThree.Exact.S4Aux

namespace MajorityDepthThree.Exact.S4Aux
open MajorityDepthThree.Exact

theorem S4_num : (1 / 2 + q / 8 ≤ c₃) ∧ (c₁ * (1 / 2) + c₁ * (1 / 2) ^ 2 * q ≤ c₃) ∧
    (c₂ * (1 / 2) + c₃ * (1 / 2) * q ≤ c₃) ∧ (q * c₂ ≤ c₃) ∧ (3 * q / 4 = c₃) := by
  obtain ⟨hq2, hpq, hrq, hrp, hq0, hp0, hr0, hql, hqu, hpl, hpu, hc0, hc1, hc2, hc3, -⟩ :=
    Cover.constants
  have hrl : (0.6123 : ℝ) ≤ r := by nlinarith
  have hc1u : c₁ ≤ 0.845 := by rw [hc1, div_le_iff₀ (by linarith)]; nlinarith
  have hc1p : 0 ≤ c₁ := by rw [hc1]; apply div_nonneg <;> linarith
  have hsq : c₁ ^ 2 ≤ 0.714025 := by nlinarith [mul_le_mul hc1u hc1u hc1p (by norm_num)]
  rw [hc3, hc2]
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, ?_⟩
  have h : (3 * q / 4 - r) * q = 0 := by nlinarith
  rcases mul_eq_zero.mp h with h | h
  · linarith
  · linarith

end MajorityDepthThree.Exact.S4Aux

namespace MajorityDepthThree.Exact.S4Aux
open MajorityDepthThree.Exact

variable {α : Type} [DecidableEq α]

theorem S4_cst : 0 < p ∧ 0 < q ∧ q ≤ 1 ∧ 1 ≤ 2 * q ∧ coverBudget 0 = 1 ∧ coverBudget 1 = c₁ ∧
    coverBudget 2 = c₂ ∧ (∀ k l, k ≤ l → coverBudget l ≤ coverBudget k) := by
  obtain ⟨hq2, hpq, hrq, hrp, hq0, hp0, hr0, hql, hqu, hpl, hpu, hc0, hc1, hc2, hc3, hc3l, h32,
    h21, h10, hβ, hβ0, hβ1, hcbB, hanti, hcb0, hcb1, hcb2, hcb3⟩ := Cover.constants
  exact ⟨hp0, hq0, by linarith, by linarith, hcb0, hcb1, hcb2, hanti⟩

theorem S4_card3 {b c d : α} (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ({b, c, d} : Finset α).card = 3 := by
  rw [Finset.card_eq_three]; exact ⟨b, c, d, hbc, hbd, hcd, rfl⟩

theorem S4_star_main (V : Finset α) (F : CNF α)
    (hv : ValidCNF V F) (hm : Monotone F) (hw : Width 3 F) (hIH : CoverIH α V.card)
    (a b c d : α) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h1 : (({a, b} : Finset α), (∅ : Finset α)) ∈ F)
    (h2 : (({a, c} : Finset α), (∅ : Finset α)) ∈ F)
    (h3 : (({a, d} : Finset α), (∅ : Finset α)) ∈ F) :
    coverValue (transversals V F) r q ≤ c₃ * p ^ V.card := by
  obtain ⟨hp0, -, -, -, hcb0, -⟩ := S4_cst
  have h := S4_branch hv hm hw hIH a {b, c, d} (S4_valid_pair hv h1).1 (by
      intro w hw'; simp only [Finset.mem_insert, Finset.mem_singleton] at hw'
      rcases hw' with rfl | rfl | rfl
      · exact (S4_valid_pair hv h1).2
      · exact (S4_valid_pair hv h2).2
      · exact (S4_valid_pair hv h3).2) (by simp [hab, hac, had]) (by
      intro w hw'; simp only [Finset.mem_insert, Finset.mem_singleton] at hw'
      rcases hw' with rfl | rfl | rfl <;> assumption) 0 0
    (fun _ _ _ => Nat.zero_le _) (fun _ _ _ => Nat.zero_le _)
  rw [hcb0, S4_card3 hbc hbd hcd] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by have := S4_num.1; linarith) (pow_nonneg hp0.le _))

theorem S4_ext2 {V : Finset α} {F : CNF α} (hv : ValidCNF V F) (hm : Monotone F)
    (hw : Width 3 F) (hIH : CoverIH α V.card) (x y z : α) (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z)
    (h1 : (({x, y} : Finset α), (∅ : Finset α)) ∈ F)
    (h2 : (({x, z} : Finset α), (∅ : Finset α)) ∈ F)
    (D : Clause α) (hD : D ∈ F) (hDx : Disjoint D.1 {x}) (hD2 : (D.1 \ ({x} ∪ ∅)).card = 2)
    (C : Clause α) (hC : C ∈ F) (hCyz : Disjoint C.1 {y, z})
    (hC2 : (C.1 \ ({y, z} ∪ {x})).card = 2) :
    coverValue (transversals V F) r q ≤ c₃ * p ^ V.card := by
  obtain ⟨hp0, -, -, -, -, hcb1, -⟩ := S4_cst
  have h := S4_branch hv hm hw hIH x {y, z} (S4_valid_pair hv h1).1 (by
      intro w hw'; simp only [Finset.mem_insert, Finset.mem_singleton] at hw'
      rcases hw' with rfl | rfl
      · exact (S4_valid_pair hv h1).2
      · exact (S4_valid_pair hv h2).2) (by simp [hxy, hxz]) (by
      intro w hw'; simp only [Finset.mem_insert, Finset.mem_singleton] at hw'
      rcases hw' with rfl | rfl <;> assumption) 1 1
    (fun ρ hp hn => S4_one hm ρ hD (by rw [hp]; exact hDx) (by
        simp only [Restriction.support, hp, hn]; exact hD2))
    (fun ρ hp hn => S4_one hm ρ hC (by rw [hp]; exact hCyz) (by
        simp only [Restriction.support, hp, hn]; exact hC2))
  rw [hcb1, Finset.card_pair hyz] at h
  exact h.trans (mul_le_mul_of_nonneg_right S4_num.2.1 (pow_nonneg hp0.le _))

theorem S4_P3K2_main (V : Finset α) (F : CNF α)
    (hv : ValidCNF V F) (hm : Monotone F) (hw : Width 3 F) (hIH : CoverIH α V.card)
    (a b c d e : α) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    (h1 : (({a, b} : Finset α), (∅ : Finset α)) ∈ F)
    (h2 : (({b, c} : Finset α), (∅ : Finset α)) ∈ F)
    (h3 : (({d, e} : Finset α), (∅ : Finset α)) ∈ F) :
    coverValue (transversals V F) r q ≤ c₃ * p ^ V.card := by
  have h1' : (({b, a} : Finset α), (∅ : Finset α)) ∈ F := by rw [Finset.pair_comm]; exact h1
  refine S4_ext2 hv hm hw hIH b a c (Ne.symm hab) hbc hac h1' h2 _ h3 ?_ ?_ _ h3 ?_ ?_
  · simp [hbd, hbe]
  · have : ({d, e} : Finset α) \ ({b} ∪ ∅) = {d, e} := by
      ext w; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_union, Finset.notMem_empty]; constructor
      · tauto
      · rintro (rfl | rfl) <;> simp_all [Ne.symm]
    simp only [this, Finset.card_pair hde]
  · simp [had, hae, hcd, hce]
  · have : ({d, e} : Finset α) \ ({a, c} ∪ {b}) = {d, e} := by
      ext w; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_union]; constructor
      · tauto
      · rintro (rfl | rfl) <;> simp_all [Ne.symm]
    simp only [this, Finset.card_pair hde]

end MajorityDepthThree.Exact.S4Aux

namespace MajorityDepthThree.Exact.S4Aux
open MajorityDepthThree.Exact

variable {α : Type} [DecidableEq α]

theorem S4_card_erase3 {X T : Finset α} {x : α} (hx : x ∈ X) (hX : X.card = 3)
    (hT : Disjoint X T) : (X \ (T ∪ {x})).card = 2 := by
  have : X \ (T ∪ {x}) = X.erase x := by
    ext w; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton, Finset.mem_erase]
    constructor
    · rintro ⟨h, h'⟩; exact ⟨fun e => h' (Or.inr e), h⟩
    · rintro ⟨h, h'⟩; exact ⟨h', fun e => e.elim (fun t => Finset.disjoint_left.mp hT h' t) h⟩
  rw [this, Finset.card_erase_of_mem hx, hX]

theorem S4_card_pair_sdiff {X T : Finset α} (hT : Disjoint X T) (h : X.card = 2) :
    (X \ T).card = 2 := by
  rw [Finset.sdiff_eq_self_of_disjoint hT, h]

theorem S4_card_clause3 {F : CNF α} (hw : Width 3 F) (hred : Reduced F) {C : Clause α}
    (hC : C ∈ F) (hne : C.1.card ≠ 2) : C.1.card = 3 := by
  have h2 := hred.1 C hC
  have h3 := hw C hC
  simp only [Clause.width] at h3
  omega

theorem S4_red_pair {F : CNF α} (hred : Reduced F) {C : Clause α} (hC : C ∈ F)
    (h3 : C.1.card = 3) {u v : α} (huv : (({u, v} : Finset α), (∅ : Finset α)) ∈ F)
    (hu : u ∈ C.1) (hv : v ∈ C.1) : False := by
  have := hred.2 C hC _ huv (by
    intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> assumption)
  rw [← this] at h3
  have := Finset.card_le_two (a := u) (b := v)
  simp only at h3; omega

theorem S4_tri_iso (V : Finset α) (F : CNF α)
    (hv : ValidCNF V F) (hm : Monotone F) (hw : Width 3 F) (hIH : CoverIH α V.card)
    (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : (({a, b} : Finset α), (∅ : Finset α)) ∈ F)
    (h2 : (({b, c} : Finset α), (∅ : Finset α)) ∈ F)
    (h3 : (({a, c} : Finset α), (∅ : Finset α)) ∈ F)
    (h2c : ∀ C ∈ F, 2 ≤ C.1.card)
    (hiso : ∀ C ∈ F, (a ∈ C.1 ∨ b ∈ C.1 ∨ c ∈ C.1) → C.1 ⊆ {a, b, c}) :
    coverValue (transversals V F) r q ≤ c₃ * p ^ V.card := by
  classical
  obtain ⟨hp0, hq0, hq1, h2q, hcb0, -⟩ := S4_cst
  have haV := (S4_valid_pair hv h1).1
  have hbV := (S4_valid_pair hv h1).2
  have hcV := (S4_valid_pair hv h2).2
  have sub2 : ∀ u v : α, u ∈ V → v ∈ V → ({u, v} : Finset α) ⊆ V := by
    intro u v hu hv' w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> assumption
  -- any clause containing one of a b c contains another one of them
  have key : ∀ C ∈ F, ∀ w ∈ C.1, (w = a ∨ w = b ∨ w = c) →
      ∃ u ∈ C.1, u ≠ w ∧ (u = a ∨ u = b ∨ u = c) := by
    intro C hC w hw hw'
    obtain ⟨u, hu, hne⟩ := Finset.exists_mem_ne (s := C.1) (by have := h2c C hC; omega) w
    refine ⟨u, hu, hne, ?_⟩
    have := hiso C hC (by rcases hw' with rfl | rfl | rfl <;> simp_all) hu
    simpa using this
  have loc : ∀ (P : Finset α) (w : α), (w = a ∨ w = b ∨ w = c) →
      (∀ u, (u = a ∨ u = b ∨ u = c) → u ≠ w → u ∈ P) →
      ∀ (S : Finset α), ∀ C ∈ F, Disjoint C.1 P → ∀ x ∈ C.1, x ∈ ({w} : Finset α) → x ∉ S := by
    intro P w hw hP S C hC hdis x hx hxw
    rw [Finset.mem_singleton] at hxw; subst hxw
    obtain ⟨u, hu, hne, hu'⟩ := key C hC x hx hw
    exact absurd (hP u hu' hne) (Finset.disjoint_left.mp hdis hu)
  let ρ1 := rPN V {a, b} {c} (sub2 a b haV hbV) (by simpa using hcV) (by simp [hab, hac, hbc, Ne.symm hab, Ne.symm hac, Ne.symm hbc])
  let ρ2 := rPN V {b, c} {a} (sub2 b c hbV hcV) (by simpa using haV) (by simp [hab, hac, hbc, Ne.symm hab, Ne.symm hac, Ne.symm hbc])
  let ρ3 := rPN V {a, c} {b} (sub2 a c haV hcV) (by simpa using hbV) (by simp [hab, hac, hbc, Ne.symm hab, Ne.symm hac, Ne.symm hbc])
  have h := Cover.restriction_cover_bound V F hv ![ρ1, ρ2, ρ3] (fun _ => 1) (fun _ => 1)
    (fun _ => zero_le_one) ?_ ?_
  · refine h.trans (le_of_eq ?_)
    rw [← S4_num.2.2.2.2]
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      ρ1, ρ2, ρ3, rPN, Finset.card_singleton, Finset.card_pair hab, Finset.card_pair hbc,
      Finset.card_pair hac, Matrix.tail_cons, Matrix.head_cons]
    ring
  · intro S hS
    have hg : ∀ i, q ≤ (fun _ => (1 : ℝ)) i * q ^ (S ∩ (![ρ1, ρ2, ρ3] i).neg).card := by
      intro i
      fin_cases i <;> simp only [one_mul] <;>
        exact le_trans (by simp [ρ1, ρ2, ρ3, rPN]) (S4_qpow_ge (S := S))
    have hgn : ∀ i, 0 ≤ (fun _ => (1 : ℝ)) i * q ^ (S ∩ (![ρ1, ρ2, ρ3] i).neg).card :=
      fun i => le_trans hq0.le (hg i)
    have pab := S4_pair hm hS h1
    have pbc := S4_pair hm hS h2
    have pac := S4_pair hm hS h3
    by_cases hc : c ∈ S
    · by_cases ha : a ∈ S
      · by_cases hb : b ∈ S
        · apply S4_cov_sub _ _ hgn Finset.univ
          · intro i _
            fin_cases i
            · exact S4_compat_loc hv hm ρ1 rfl hS (by
                intro w hw; simp only [ρ1, rPN, Finset.mem_insert, Finset.mem_singleton] at hw
                rcases hw with rfl | rfl <;> assumption)
                (loc {a, b} c (by simp) (by intro u hu hne; simp; tauto) S)
            · exact S4_compat_loc hv hm ρ2 rfl hS (by
                intro w hw; simp only [ρ2, rPN, Finset.mem_insert, Finset.mem_singleton] at hw
                rcases hw with rfl | rfl <;> assumption)
                (loc {b, c} a (by simp) (by intro u hu hne; simp; tauto) S)
            · exact S4_compat_loc hv hm ρ3 rfl hS (by
                intro w hw; simp only [ρ3, rPN, Finset.mem_insert, Finset.mem_singleton] at hw
                rcases hw with rfl | rfl <;> assumption)
                (loc {a, c} b (by simp) (by intro u hu hne; simp; tauto) S)
          · rw [Fin.sum_univ_three]
            have := hg 0; have := hg 1; have := hg 2
            linarith
        · apply S4_cov_sub _ _ hgn {2}
          · intro i hi; rw [Finset.mem_singleton] at hi; subst hi
            exact S4_compat_sc hv hm ρ3 rfl hS (by
                intro w hw; simp only [ρ3, rPN, Finset.mem_insert, Finset.mem_singleton] at hw
                rcases hw with rfl | rfl <;> assumption) (by simpa [ρ3, rPN] using hb)
          · rw [Finset.sum_singleton]
            simp only [one_mul]
            rw [S4_qpow_one (by simpa [ρ3, rPN] using hb)]
      · have hb : b ∈ S := by tauto
        apply S4_cov_sub _ _ hgn {1}
        · intro i hi; rw [Finset.mem_singleton] at hi; subst hi
          exact S4_compat_sc hv hm ρ2 rfl hS (by
              intro w hw; simp only [ρ2, rPN, Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl <;> assumption) (by simpa [ρ2, rPN] using ha)
        · rw [Finset.sum_singleton]
          simp only [one_mul]
          rw [S4_qpow_one (by simpa [ρ2, rPN] using ha)]
    · have ha : a ∈ S := by tauto
      have hb : b ∈ S := by tauto
      apply S4_cov_sub _ _ hgn {0}
      · intro i hi; rw [Finset.mem_singleton] at hi; subst hi
        exact S4_compat_sc hv hm ρ1 rfl hS (by
            intro w hw; simp only [ρ1, rPN, Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl <;> assumption) (by simpa [ρ1, rPN] using hc)
      · rw [Finset.sum_singleton]
        simp only [one_mul]
        rw [S4_qpow_one (by simpa [ρ1, rPN] using hc)]
  · intro i
    have e : ∀ (ρ : Restriction V), ρ.extra = ∅ → ρ.support.Nonempty →
        coverValue (transversals (V \ ρ.support) (restrictCNF F ρ)) r q ≤
          (fun _ => (1 : ℝ)) i * p ^ (V \ ρ.support).card := by
      intro ρ hext hne
      have := S4_res hv hm hw hIH ρ hne hext 0 (Nat.zero_le _)
      rwa [hcb0] at this
    fin_cases i
    · exact e ρ1 rfl ⟨c, by simp [ρ1, rPN, Restriction.support]⟩
    · exact e ρ2 rfl ⟨a, by simp [ρ2, rPN, Restriction.support]⟩
    · exact e ρ3 rfl ⟨b, by simp [ρ3, rPN, Restriction.support]⟩

theorem S4_tri_main (V : Finset α) (F : CNF α)
    (hv : ValidCNF V F) (hm : Monotone F) (hw : Width 3 F) (hIH : CoverIH α V.card)
    (hred : Reduced F) (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : (({a, b} : Finset α), (∅ : Finset α)) ∈ F)
    (h2 : (({b, c} : Finset α), (∅ : Finset α)) ∈ F)
    (h3 : (({a, c} : Finset α), (∅ : Finset α)) ∈ F)
    (honly : ∀ e ∈ F, e.1.card = 2 → (a ∈ e.1 ∨ b ∈ e.1 ∨ c ∈ e.1) →
      e.1 ⊆ ({a, b, c} : Finset α)) :
    coverValue (transversals V F) r q ≤ c₃ * p ^ V.card := by
  by_cases hext : ∃ C ∈ F, (a ∈ C.1 ∨ b ∈ C.1 ∨ c ∈ C.1) ∧ ¬ C.1 ⊆ {a, b, c}
  · obtain ⟨C, hC, hmem, hns⟩ := hext
    have hc3 : C.1.card = 3 := S4_card_clause3 hw hred hC (fun h => hns (honly C hC h hmem))
    have h1' : (({b, a} : Finset α), (∅ : Finset α)) ∈ F := by rw [Finset.pair_comm]; exact h1
    have h2' : (({c, b} : Finset α), (∅ : Finset α)) ∈ F := by rw [Finset.pair_comm]; exact h2
    have h3' : (({c, a} : Finset α), (∅ : Finset α)) ∈ F := by rw [Finset.pair_comm]; exact h3
    rcases hmem with ha | hb | hc
    · have hb : b ∉ C.1 := fun hb => S4_red_pair hred hC hc3 h1 ha hb
      have hc : c ∉ C.1 := fun hc => S4_red_pair hred hC hc3 h3 ha hc
      exact S4_ext2 hv hm hw hIH a b c hab hac hbc h1 h3 _ h2 (by simp [hab, hac, hbc, Ne.symm hab, Ne.symm hac, Ne.symm hbc])
        (S4_card_pair_sdiff (by simp [hab, hac, hbc, Ne.symm hab, Ne.symm hac, Ne.symm hbc]) (Finset.card_pair hbc)) C hC
        (by simp [hb, hc]) (S4_card_erase3 ha hc3 (by simp [hb, hc]))
    · have ha : a ∉ C.1 := fun ha => S4_red_pair hred hC hc3 h1 ha hb
      have hc : c ∉ C.1 := fun hc => S4_red_pair hred hC hc3 h2 hb hc
      exact S4_ext2 hv hm hw hIH b a c (Ne.symm hab) hbc hac h1' h2 _ h3
        (by simp [hab, hac, hbc, Ne.symm hab, Ne.symm hac, Ne.symm hbc])
        (S4_card_pair_sdiff (by simp [hab, hac, hbc, Ne.symm hab, Ne.symm hac, Ne.symm hbc]) (Finset.card_pair hac)) C hC
        (by simp [ha, hc]) (S4_card_erase3 hb hc3 (by simp [ha, hc]))
    · have ha : a ∉ C.1 := fun ha => S4_red_pair hred hC hc3 h3 ha hc
      have hb : b ∉ C.1 := fun hb => S4_red_pair hred hC hc3 h2 hb hc
      exact S4_ext2 hv hm hw hIH c a b (Ne.symm hac) (Ne.symm hbc) hab h3' h2' _ h1
        (by simp [hab, hac, hbc, Ne.symm hab, Ne.symm hac, Ne.symm hbc])
        (S4_card_pair_sdiff (by simp [hab, hac, hbc, Ne.symm hab, Ne.symm hac, Ne.symm hbc]) (Finset.card_pair hab)) C hC
        (by simp [ha, hb]) (S4_card_erase3 hc hc3 (by simp [ha, hb]))
  · push Not at hext
    exact S4_tri_iso V F hv hm hw hIH a b c hab hac hbc h1 h2 h3 hred.1 hext

end MajorityDepthThree.Exact.S4Aux

namespace MajorityDepthThree.Exact.S4Aux
open MajorityDepthThree.Exact

variable {α : Type} [DecidableEq α]

theorem S4_coef5 : ∀ i, 0 ≤ (![1, 1, 1, 1 - q, 1 - q] : Fin 5 → ℝ) i := by
  obtain ⟨-, -, hq1, -⟩ := S4_cst
  intro i; fin_cases i <;> simp <;> linarith

theorem S4_exR (V P N : Finset α) (hP : P ⊆ V) (hN : N ⊆ V) (hd : Disjoint P N) :
    ∃ ρ : Restriction V, ρ.pos = P ∧ ρ.neg = N ∧ ρ.extra = ∅ :=
  ⟨rPN V P N hP hN hd, rfl, rfl, rfl⟩

theorem S4_path_iso (V : Finset α) (F : CNF α)
    (hv : ValidCNF V F) (hm : Monotone F) (hw : Width 3 F) (hIH : CoverIH α V.card)
    (a b c d : α) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h1 : (({a, b} : Finset α), (∅ : Finset α)) ∈ F)
    (h2 : (({b, c} : Finset α), (∅ : Finset α)) ∈ F)
    (h3 : (({c, d} : Finset α), (∅ : Finset α)) ∈ F)
    (hbo : ∀ C ∈ F, b ∈ C.1 → C.1 = {a, b} ∨ C.1 = {b, c})
    (hco : ∀ C ∈ F, c ∈ C.1 → C.1 = {b, c} ∨ C.1 = {c, d}) :
    coverValue (transversals V F) r q ≤ c₃ * p ^ V.card := by
  classical
  obtain ⟨hp0, hq0, hq1, h2q, hcb0, -⟩ := S4_cst
  have haV := (S4_valid_pair hv h1).1
  have hbV := (S4_valid_pair hv h1).2
  have hcV := (S4_valid_pair hv h2).2
  have hdV := (S4_valid_pair hv h3).2
  have hba := Ne.symm hab; have hca := Ne.symm hac; have hda := Ne.symm had
  have hcb := Ne.symm hbc; have hdb := Ne.symm hbd; have hdc := Ne.symm hcd
  have sb : ∀ X : Finset α, (∀ w ∈ X, w = a ∨ w = b ∨ w = c ∨ w = d) → X ⊆ V := by
    intro X hX w hw; rcases hX w hw with rfl | rfl | rfl | rfl <;> assumption
  obtain ⟨ρ1, p1, n1, e1⟩ := S4_exR V {b, d} {c} (sb _ (by intro w hw; simp at hw; tauto))
    (sb _ (by intro w hw; simp at hw; tauto)) (by simp only [Finset.disjoint_insert_left,
      Finset.disjoint_singleton_left, Finset.mem_insert, Finset.mem_singleton]; tauto)
  obtain ⟨ρ2, p2, n2, e2⟩ := S4_exR V {a, c} {b} (sb _ (by intro w hw; simp at hw; tauto))
    (sb _ (by intro w hw; simp at hw; tauto)) (by simp only [Finset.disjoint_insert_left,
      Finset.disjoint_singleton_left, Finset.mem_insert, Finset.mem_singleton]; tauto)
  obtain ⟨ρ3, p3, n3, e3⟩ := S4_exR V {b, c} {a, d} (sb _ (by intro w hw; simp at hw; tauto))
    (sb _ (by intro w hw; simp at hw; tauto)) (by simp only [Finset.disjoint_insert_left,
      Finset.disjoint_singleton_left, Finset.mem_insert, Finset.mem_singleton]; tauto)
  obtain ⟨ρ4, p4, n4, e4⟩ := S4_exR V {a, b, c} {d} (sb _ (by intro w hw; simp at hw; tauto))
    (sb _ (by intro w hw; simp at hw; tauto)) (by simp only [Finset.disjoint_insert_left,
      Finset.disjoint_singleton_left, Finset.mem_insert, Finset.mem_singleton]; tauto)
  obtain ⟨ρ5, p5, n5, e5⟩ := S4_exR V {b, c, d} {a} (sb _ (by intro w hw; simp at hw; tauto))
    (sb _ (by intro w hw; simp at hw; tauto)) (by simp only [Finset.disjoint_insert_left,
      Finset.disjoint_singleton_left, Finset.mem_insert, Finset.mem_singleton]; tauto)
  have loc1 : ∀ S : Finset α, ∀ C ∈ F, Disjoint C.1 ρ1.pos →
      ∀ x ∈ C.1, x ∈ ρ1.neg → x ∉ S := by
    intro S C hC hdis x hx hxn
    rw [n1, Finset.mem_singleton] at hxn; rw [hxn] at hx; rw [p1] at hdis
    rcases hco C hC hx with h | h <;> rw [h] at hdis <;> simp [hbc, hcd, hcb, hdc] at hdis
  have loc2 : ∀ S : Finset α, ∀ C ∈ F, Disjoint C.1 ρ2.pos →
      ∀ x ∈ C.1, x ∈ ρ2.neg → x ∉ S := by
    intro S C hC hdis x hx hxn
    rw [n2, Finset.mem_singleton] at hxn; rw [hxn] at hx; rw [p2] at hdis
    rcases hbo C hC hx with h | h <;> rw [h] at hdis <;> simp [hab, hbc, hba, hcb] at hdis
  have hcoef := S4_coef5
  have h := Cover.restriction_cover_bound V F hv ![ρ1, ρ2, ρ3, ρ4, ρ5] ![1, 1, 1, 1 - q, 1 - q]
    (fun _ => 1) hcoef ?_ ?_
  · refine h.trans (le_of_eq ?_)
    rw [← S4_num.2.2.2.2]
    simp only [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons,
      p1, p2, p3, p4, p5, n1, n2, n3, n4, n5]
    rw [Finset.card_pair hbd, Finset.card_pair hac, Finset.card_pair hbc, Finset.card_pair had,
      S4_card3 hab hac hbc, S4_card3 hbc hbd hcd]
    simp only [Finset.card_singleton]
    ring
  · intro S hS
    have hgn : ∀ i, 0 ≤ (![1, 1, 1, 1 - q, 1 - q] : Fin 5 → ℝ) i *
        q ^ (S ∩ (![ρ1, ρ2, ρ3, ρ4, ρ5] i).neg).card :=
      fun i => mul_nonneg (hcoef i) (S4_qpow_nonneg _)
    have pab := S4_pair hm hS h1
    have pbc := S4_pair hm hS h2
    have pcd := S4_pair hm hS h3
    have qb : q ≤ q ^ (S ∩ ({b} : Finset α)).card := le_trans (by simp) (S4_qpow_ge (S := S))
    have qc : q ≤ q ^ (S ∩ ({c} : Finset α)).card := le_trans (by simp) (S4_qpow_ge (S := S))
    have ps : ∀ X : Finset α, ∀ ρ : Restriction V, ρ.pos = X → (∀ w ∈ X, w ∈ S) → ρ.pos ⊆ S := by
      intro X ρ h hX; rw [h]; exact hX
    have dj : ∀ ρ : Restriction V, ∀ y : α, ρ.neg = {y} → y ∉ S → Disjoint S ρ.neg := by
      intro ρ y h hy; rw [h]; exact Finset.disjoint_singleton_right.mpr hy
    by_cases hb : b ∈ S
    · by_cases hc : c ∈ S
      · by_cases ha : a ∈ S
        · by_cases hd : d ∈ S
          · apply S4_cov_sub _ _ hgn {0, 1}
            · intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
              rcases hi with rfl | rfl
              · exact S4_compat_loc hv hm ρ1 e1 hS (ps _ _ p1 (by simp; tauto)) (loc1 S)
              · exact S4_compat_loc hv hm ρ2 e2 hS (ps _ _ p2 (by simp; tauto)) (loc2 S)
            · rw [Finset.sum_pair (by decide)]
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, n1, n2,
                one_mul]
              linarith
          · apply S4_cov_sub _ _ hgn {1, 3}
            · intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
              rcases hi with rfl | rfl
              · exact S4_compat_loc hv hm ρ2 e2 hS (ps _ _ p2 (by simp; tauto)) (loc2 S)
              · exact S4_compat_sc hv hm ρ4 e4 hS (ps _ _ p4 (by simp; tauto)) (dj ρ4 d n4 hd)
            · rw [Finset.sum_pair (by decide)]
              simp only [Matrix.cons_val_one, Matrix.cons_val_three, Matrix.head_cons, Matrix.cons_val_zero,
                Matrix.tail_cons, n2, n4, one_mul]
              rw [S4_qpow_one (Finset.disjoint_singleton_right.mpr hd)]
              linarith
        · by_cases hd : d ∈ S
          · apply S4_cov_sub _ _ hgn {0, 4}
            · intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
              rcases hi with rfl | rfl
              · exact S4_compat_loc hv hm ρ1 e1 hS (ps _ _ p1 (by simp; tauto)) (loc1 S)
              · exact S4_compat_sc hv hm ρ5 e5 hS (ps _ _ p5 (by simp; tauto)) (dj ρ5 a n5 ha)
            · rw [Finset.sum_pair (by decide)]
              simp only [Matrix.cons_val_zero, Matrix.cons_val_four, Matrix.head_cons,
                Matrix.tail_cons, n1, n5, one_mul]
              rw [S4_qpow_one (Finset.disjoint_singleton_right.mpr ha)]
              linarith
          · apply S4_cov_sub _ _ hgn {2}
            · intro i hi; rw [Finset.mem_singleton] at hi; subst hi
              exact S4_compat_sc hv hm ρ3 e3 hS (ps _ _ p3 (by simp; tauto))
                (by rw [n3]; simp [ha, hd])
            · rw [Finset.sum_singleton]
              simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, n3, one_mul]
              rw [S4_qpow_one (by simp [ha, hd])]
      · have hd : d ∈ S := by tauto
        apply S4_cov_sub _ _ hgn {0}
        · intro i hi; rw [Finset.mem_singleton] at hi; subst hi
          exact S4_compat_sc hv hm ρ1 e1 hS (ps _ _ p1 (by simp; tauto)) (dj ρ1 c n1 hc)
        · rw [Finset.sum_singleton]
          simp only [Matrix.cons_val_zero, n1, one_mul]
          rw [S4_qpow_one (Finset.disjoint_singleton_right.mpr hc)]
    · have hc : c ∈ S := by tauto
      have ha : a ∈ S := by tauto
      apply S4_cov_sub _ _ hgn {1}
      · intro i hi; rw [Finset.mem_singleton] at hi; subst hi
        exact S4_compat_sc hv hm ρ2 e2 hS (ps _ _ p2 (by simp; tauto)) (dj ρ2 b n2 hb)
      · rw [Finset.sum_singleton]
        simp only [Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero, n2, one_mul]
        rw [S4_qpow_one (Finset.disjoint_singleton_right.mpr hb)]
  · intro i
    have e : ∀ (ρ : Restriction V), ρ.extra = ∅ → ρ.support.Nonempty →
        coverValue (transversals (V \ ρ.support) (restrictCNF F ρ)) r q ≤
          (fun _ => (1 : ℝ)) i * p ^ (V \ ρ.support).card := by
      intro ρ hext hne
      have := S4_res hv hm hw hIH ρ hne hext 0 (Nat.zero_le _)
      rwa [hcb0] at this
    have ne : ∀ (ρ : Restriction V) (x : α) (X : Finset α), ρ.pos = X → x ∈ X →
        ρ.support.Nonempty := by
      intro ρ x X h hx; exact ⟨x, by rw [Restriction.support, h]; exact Finset.mem_union_left _ hx⟩
    fin_cases i
    · exact e ρ1 e1 (ne ρ1 b _ p1 (by simp))
    · exact e ρ2 e2 (ne ρ2 a _ p2 (by simp))
    · exact e ρ3 e3 (ne ρ3 b _ p3 (by simp))
    · exact e ρ4 e4 (ne ρ4 a _ p4 (by simp))
    · exact e ρ5 e5 (ne ρ5 b _ p5 (by simp))

theorem S4_path_main (V : Finset α) (F : CNF α)
    (hv : ValidCNF V F) (hm : Monotone F) (hw : Width 3 F) (hIH : CoverIH α V.card)
    (hred : Reduced F) (a b c d : α) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h1 : (({a, b} : Finset α), (∅ : Finset α)) ∈ F)
    (h2 : (({b, c} : Finset α), (∅ : Finset α)) ∈ F)
    (h3 : (({c, d} : Finset α), (∅ : Finset α)) ∈ F)
    (honly : ∀ e ∈ F, e.1.card = 2 → (b ∈ e.1 ∨ c ∈ e.1) →
      e.1 = ({a, b} : Finset α) ∨ e.1 = ({b, c} : Finset α) ∨ e.1 = ({c, d} : Finset α)) :
    coverValue (transversals V F) r q ≤ c₃ * p ^ V.card := by
  have hba := Ne.symm hab; have hca := Ne.symm hac; have hda := Ne.symm had
  have hcb := Ne.symm hbc; have hdb := Ne.symm hbd; have hdc := Ne.symm hcd
  by_cases hb : ∃ C ∈ F, b ∈ C.1 ∧ C.1 ≠ {a, b} ∧ C.1 ≠ {b, c}
  · obtain ⟨C, hC, hbC, hn1, hn2⟩ := hb
    have hc3 : C.1.card = 3 := S4_card_clause3 hw hred hC (by
      intro h2'
      rcases honly C hC h2' (Or.inl hbC) with h | h | h
      · exact hn1 h
      · exact hn2 h
      · rw [h] at hbC; simp [hbc, hbd] at hbC)
    have ha : a ∉ C.1 := fun ha => S4_red_pair hred hC hc3 h1 ha hbC
    have hc : c ∉ C.1 := fun hc => S4_red_pair hred hC hc3 h2 hbC hc
    have h1' : (({b, a} : Finset α), (∅ : Finset α)) ∈ F := by rw [Finset.pair_comm]; exact h1
    exact S4_ext2 hv hm hw hIH b a c (Ne.symm hab) hbc hac h1' h2 _ h3
      (by simp [hbc, hbd, hcb, hdb])
      (S4_card_pair_sdiff (by simp [hbc, hbd, hcb, hdb]) (Finset.card_pair hcd)) C hC
      (by simp [ha, hc]) (S4_card_erase3 hbC hc3 (by simp [ha, hc]))
  · push Not at hb
    by_cases hc : ∃ C ∈ F, c ∈ C.1 ∧ C.1 ≠ {b, c} ∧ C.1 ≠ {c, d}
    · obtain ⟨C, hC, hcC, hn1, hn2⟩ := hc
      have hc3 : C.1.card = 3 := S4_card_clause3 hw hred hC (by
        intro h2'
        rcases honly C hC h2' (Or.inr hcC) with h | h | h
        · rw [h] at hcC; simp [hac, hbc] at hcC
          rcases hcC with h' | h'
          · exact hac h'.symm
          · exact hbc h'.symm
        · exact hn1 h
        · exact hn2 h)
      have hb' : b ∉ C.1 := fun hb' => S4_red_pair hred hC hc3 h2 hb' hcC
      have hd : d ∉ C.1 := fun hd => S4_red_pair hred hC hc3 h3 hcC hd
      have h2' : (({c, b} : Finset α), (∅ : Finset α)) ∈ F := by rw [Finset.pair_comm]; exact h2
      exact S4_ext2 hv hm hw hIH c b d (Ne.symm hbc) hcd hbd h2' h3 _ h1
        (by simp [hac, hbc, hca, hcb])
        (S4_card_pair_sdiff (by simp [hac, hbc, hca, hcb]) (Finset.card_pair hab)) C hC
        (by simp [hb', hd]) (S4_card_erase3 hcC hc3 (by simp [hb', hd]))
    · push Not at hc
      refine S4_path_iso V F hv hm hw hIH a b c d hab hac had hbc hbd hcd h1 h2 h3 ?_ ?_
      · intro C hC hbC
        by_cases e1 : C.1 = {a, b}
        · exact Or.inl e1
        · exact Or.inr (hb C hC hbC e1)
      · intro C hC hcC
        by_cases e1 : C.1 = {b, c}
        · exact Or.inl e1
        · exact Or.inr (hc C hC hcC e1)

end MajorityDepthThree.Exact.S4Aux

open MajorityDepthThree.Exact MajorityDepthThree.Exact.S4Aux

theorem solution {α : Type} [DecidableEq α] (V : Finset α) (F : CNF α)
    (hv : ValidCNF V F) (hm : Monotone F) (hw : Width 3 F) (hIH : CoverIH α V.card)
    (hred : Reduced F) (a b c d : α) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h1 : (({a, b} : Finset α), (∅ : Finset α)) ∈ F)
    (h2 : (({b, c} : Finset α), (∅ : Finset α)) ∈ F)
    (h3 : (({c, d} : Finset α), (∅ : Finset α)) ∈ F)
    (honly : ∀ e ∈ F, e.1.card = 2 → (b ∈ e.1 ∨ c ∈ e.1) →
      e.1 = ({a, b} : Finset α) ∨ e.1 = ({b, c} : Finset α) ∨ e.1 = ({c, d} : Finset α)) :
    coverValue (transversals V F) r q ≤ c₃ * p ^ V.card :=
  S4_path_main V F hv hm hw hIH hred a b c d hab hac had hbc hbd hcd h1 h2 h3 honly
