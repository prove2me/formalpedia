-- Prove2me | Definitions.hex_ca.hex_63.Def_SMFC_Basic
-- name    : SMFC_Basic
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T04:54:06.777619+00:00
-- url     : https://prove2.me/theorems/ca631f30-2e67-52dd-9b04-3b11487c1298
-- title:
--   Basic lemmas on clutters, blockers and binary clutters
-- statement:
--   A library of elementary facts about clutters, blockers and binary clutters used throughout the formalization of Seymour 1977, Sections 2–5. It contains:
--
--   1. blocker basics: every set meeting all members of $\mathbf L$ includes a member of $b(\mathbf L)$; every set meeting all members of $b(\mathbf L)$ includes a member of $\mathbf L$ (half of $b(b(\mathbf L))=\mathbf L$); for $x\in A\in\mathbf L$ there is $B\in b(\mathbf L)$ with $A\cap B=\{x\}$;
--   2. $\tau$, $mb(\mathbf L)$ and the weighted minimum $\tau_w$; weak duality and the tightness of critical packings of $\mathbf L_w$;
--   3. parity in binary clutters: $\sum_{u\in B}\sum_{A\ni u}q(A)\equiv\sum_A q(A)\pmod 2$ for $B\in b(\mathbf L)$, and its consequence that a critical packing of $\mathbf L_w$ forces $|\{u\in B: w(u)\text{ odd}\}|\equiv\tau_w(\mathbf L)$;
--   4. cycles, circuits and points: the intrinsic description of parallel elements, the equivalence-class structure of points, circuits inside small cycles, and the circuit decomposition of cycles ((3.6)(iii));
--   5. contraction: $\mathbf L/Z$ is a clutter, $E(\mathbf L/Z)\subseteq E(\mathbf L)-Z$, $b(\mathbf L/Z)=b(\mathbf L)\setminus Z$ ((2.1)), and contraction preserves binarity.
-- source:
--   Seymour 1977, The Matroids with the Max-Flow Min-Cut Property, JCTB 23, https://doi.org/10.1016/0095-8956(77)90031-4, Sections 2-4: (2.1) p. 194, (3.2)(ii) p. 200, (3.6) p. 202

import Mathlib
import Definitions.hex_7a.hex_89.Def_SMFC_Sec5
import Definitions.hex_f9.hex_b3.Def_SeymourMFMC_Binary_IsCircuit
import Definitions.hex_7f.hex_f6.Def_SeymourMFMC_Binary_mb
import Definitions.hex_82.hex_c5.Def_SeymourMFMC_Binary_deletion

namespace SeymourMFMC.Binary

set_option linter.unusedSectionVars false

variable {α : Type*} [DecidableEq α]

/-! ### Ground set, blocker -/

theorem mem_ground {L : Finset (Finset α)} {x : α} : x ∈ ground L ↔ ∃ A ∈ L, x ∈ A := by
  unfold ground
  rw [Finset.mem_sup]
  simp

theorem subset_ground {L : Finset (Finset α)} {A : Finset α} (hA : A ∈ L) : A ⊆ ground L := by
  intro x hx; exact mem_ground.2 ⟨A, hA, hx⟩

theorem mem_blocker {L : Finset (Finset α)} {B : Finset α} :
    B ∈ blocker L ↔ B ⊆ ground L ∧ Meets L B ∧ ∀ B' ⊂ B, ¬ Meets L B' := by
  unfold blocker
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_ssubsets]

theorem blocker_subset_ground {L : Finset (Finset α)} {B : Finset α} (hB : B ∈ blocker L) :
    B ⊆ ground L := (mem_blocker.1 hB).1

theorem blocker_meets {L : Finset (Finset α)} {B A : Finset α} (hB : B ∈ blocker L)
    (hA : A ∈ L) : (A ∩ B).Nonempty := (mem_blocker.1 hB).2.1 A hA

theorem bas_exists_minimal_subset (P : Finset α → Prop) :
    ∀ (n : ℕ) (W : Finset α), W.card = n → P W →
      ∃ B ⊆ W, P B ∧ ∀ B' ⊂ B, ¬ P B' := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W hcard hPW
    by_cases hmin : ∀ B' ⊂ W, ¬ P B'
    · exact ⟨W, Finset.Subset.rfl, hPW, hmin⟩
    · push Not at hmin
      rcases hmin with ⟨B', hB'ss, hPB'⟩
      have hlt : B'.card < n := hcard ▸ Finset.card_lt_card hB'ss
      rcases ih B'.card hlt B' rfl hPB' with ⟨B, hBB', hPB, hBmin⟩
      exact ⟨B, hBB'.trans hB'ss.subset, hPB, hBmin⟩

/-- Every set meeting all members of `L` includes a member of `b(L)`. -/
theorem exists_blocker_subset (L : Finset (Finset α)) (S : Finset α) (hS : Meets L S) :
    ∃ B ∈ blocker L, B ⊆ S := by
  have hSG : Meets L (S ∩ ground L) := by
    intro A hA
    rcases hS A hA with ⟨x, hx⟩
    rw [Finset.mem_inter] at hx
    exact ⟨x, Finset.mem_inter.mpr ⟨hx.1, Finset.mem_inter.mpr ⟨hx.2, subset_ground hA hx.1⟩⟩⟩
  obtain ⟨B, hBSG, hMB, hBmin⟩ :=
    bas_exists_minimal_subset (Meets L) (S ∩ ground L).card (S ∩ ground L) rfl hSG
  refine ⟨B, ?_, hBSG.trans Finset.inter_subset_left⟩
  exact mem_blocker.2 ⟨hBSG.trans Finset.inter_subset_right, hMB, hBmin⟩

/-- Half of `b(b(L)) = L`: a set meeting every member of `b(L)` includes a member of `L`. -/
theorem exists_mem_subset_of_meets_blocker (L : Finset (Finset α)) (X : Finset α)
    (hX : ∀ B ∈ blocker L, (B ∩ X).Nonempty) : ∃ A ∈ L, A ⊆ X := by
  by_contra h
  push Not at h
  have hM : Meets L (ground L \ X) := by
    intro A hA
    obtain ⟨x, hxA, hxX⟩ := Finset.not_subset.1 (h A hA)
    exact ⟨x, Finset.mem_inter.2 ⟨hxA, Finset.mem_sdiff.2 ⟨subset_ground hA hxA, hxX⟩⟩⟩
  obtain ⟨B, hB, hBs⟩ := exists_blocker_subset L _ hM
  obtain ⟨y, hy⟩ := hX B hB
  rw [Finset.mem_inter] at hy
  exact (Finset.mem_sdiff.1 (hBs hy.1)).2 hy.2

/-- For a clutter, if `x ∈ A ∈ L` there is `B ∈ b(L)` with `A ∩ B = {x}`. -/
theorem exists_blocker_inter_eq_singleton {L : Finset (Finset α)} (hL : IsClutter L)
    {A : Finset α} (hA : A ∈ L) {x : α} (hx : x ∈ A) :
    ∃ B ∈ blocker L, A ∩ B = {x} := by
  have hM : Meets L (insert x (ground L \ A)) := by
    intro A' hA'
    by_cases h : A' = A
    · subst h; exact ⟨x, Finset.mem_inter.2 ⟨hx, Finset.mem_insert_self _ _⟩⟩
    · have hns : ¬ A' ⊆ A := fun hs => h (hL A' hA' A hA hs)
      obtain ⟨y, hyA', hyA⟩ := Finset.not_subset.1 hns
      exact ⟨y, Finset.mem_inter.2 ⟨hyA', Finset.mem_insert_of_mem
        (Finset.mem_sdiff.2 ⟨subset_ground hA' hyA', hyA⟩)⟩⟩
  obtain ⟨B, hB, hBs⟩ := exists_blocker_subset L _ hM
  refine ⟨B, hB, ?_⟩
  obtain ⟨y, hy⟩ := blocker_meets hB hA
  have hsub : A ∩ B ⊆ {x} := by
    intro z hz
    rw [Finset.mem_inter] at hz
    rcases Finset.mem_insert.1 (hBs hz.2) with h | h
    · exact Finset.mem_singleton.2 h
    · exact absurd hz.1 (Finset.mem_sdiff.1 h).2
  have hyx : y = x := Finset.mem_singleton.1 (hsub hy)
  subst hyx
  exact Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.2 hy)

theorem empty_not_mem_of_ne {L : Finset (Finset α)} (hL : IsClutter L) (hne : L ≠ {∅}) :
    ∅ ∉ L := by
  intro h
  apply hne
  ext A
  simp only [Finset.mem_singleton]
  constructor
  · intro hA; exact (hL ∅ h A hA (Finset.empty_subset _)).symm
  · rintro rfl; exact h

theorem blocker_nonempty {L : Finset (Finset α)} (hL : IsClutter L) (hne : L ≠ {∅}) :
    (blocker L).Nonempty := by
  have h0 := empty_not_mem_of_ne hL hne
  have hM : Meets L (ground L) := by
    intro A hA
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.2 (fun h => h0 (h ▸ hA))
    exact ⟨x, Finset.mem_inter.2 ⟨hx, subset_ground hA hx⟩⟩
  obtain ⟨B, hB, _⟩ := exists_blocker_subset L _ hM
  exact ⟨B, hB⟩

theorem blocker_eq_empty_iff {L : Finset (Finset α)} (hL : IsClutter L) :
    blocker L = ∅ ↔ L = {∅} := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨B, hB⟩ := blocker_nonempty hL hne
    rw [h] at hB; simp at hB
  · rintro rfl
    rw [Finset.eq_empty_iff_forall_notMem]
    intro B hB
    obtain ⟨y, hy⟩ := blocker_meets hB (Finset.mem_singleton_self ∅)
    simp at hy

/-! ### τ and mb -/

theorem tau_le_card {L : Finset (Finset α)} {B : Finset α} (hB : B ∈ blocker L) :
    tau L ≤ B.card := by
  unfold tau
  rw [dif_pos ⟨B, hB⟩]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hB)

theorem bas_exists_card_eq_tau {L : Finset (Finset α)} (h : (blocker L).Nonempty) :
    ∃ B ∈ blocker L, B.card = tau L := by
  unfold tau
  rw [dif_pos h]
  obtain ⟨B, hB, hBe⟩ := Finset.mem_image.1 (Finset.min'_mem ((blocker L).image Finset.card)
    (h.image _))
  exact ⟨B, hB, hBe⟩

theorem mem_mb {L : Finset (Finset α)} {B : Finset α} :
    B ∈ mb L ↔ B ∈ blocker L ∧ B.card = tau L := by
  unfold mb; rw [Finset.mem_filter]

theorem exists_mem_mb {L : Finset (Finset α)} (h : (blocker L).Nonempty) :
    ∃ B ∈ mb L, True := by
  obtain ⟨B, hB, he⟩ := bas_exists_card_eq_tau h
  exact ⟨B, mem_mb.2 ⟨hB, he⟩, trivial⟩

theorem exists_mb_of_critical {L : Finset (Finset α)} (hc : IsCritical L) {x : α}
    (hx : x ∈ ground L) : ∃ B ∈ mb L, x ∈ B := by
  unfold IsCritical at hc
  rw [← hc] at hx
  exact mem_ground.1 hx

/-! ### Weighted τ -/

theorem tauW_le {L : Finset (Finset α)} (w : α → ℕ) {B : Finset α} (hB : B ∈ blocker L) :
    tauW L w ≤ ∑ x ∈ B, w x := by
  unfold tauW
  rw [dif_pos ⟨B, hB⟩]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem (fun B => ∑ x ∈ B, w x) hB)

theorem exists_tauW {L : Finset (Finset α)} (w : α → ℕ) (h : (blocker L).Nonempty) :
    ∃ B ∈ blocker L, ∑ x ∈ B, w x = tauW L w := by
  unfold tauW
  rw [dif_pos h]
  obtain ⟨B, hB, hBe⟩ := Finset.mem_image.1
    (Finset.min'_mem ((blocker L).image (fun B => ∑ x ∈ B, w x)) (h.image _))
  exact ⟨B, hB, hBe⟩

theorem bas_tauW_empty {L : Finset (Finset α)} (w : α → ℕ) (h : ¬ (blocker L).Nonempty) :
    tauW L w = 0 := by
  unfold tauW; rw [dif_neg h]

theorem bas_tau_empty {L : Finset (Finset α)} (h : ¬ (blocker L).Nonempty) :
    tau L = 0 := by
  unfold tau; rw [dif_neg h]

theorem tauW_one (L : Finset (Finset α)) : tauW L (fun _ => 1) = tau L := by
  by_cases h : (blocker L).Nonempty
  · obtain ⟨B, hB, hBe⟩ := exists_tauW (fun _ => 1) h
    obtain ⟨B', hB', hB'e⟩ := bas_exists_card_eq_tau h
    apply le_antisymm
    · have := tauW_le (fun _ => (1 : ℕ)) hB'
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at this
      omega
    · have := tau_le_card hB
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at hBe
      omega
  · rw [bas_tauW_empty _ h, bas_tau_empty h]

/-- `tauW` only depends on `w` on `E(L)`. -/
theorem tauW_congr {L : Finset (Finset α)} {w w' : α → ℕ}
    (h : ∀ x ∈ ground L, w x = w' x) : tauW L w = tauW L w' := by
  have hs : ∀ B ∈ blocker L, ∑ x ∈ B, w x = ∑ x ∈ B, w' x := fun B hB =>
    Finset.sum_congr rfl (fun x hx => h x (blocker_subset_ground hB hx))
  by_cases hne : (blocker L).Nonempty
  · obtain ⟨B, hB, hBe⟩ := exists_tauW w hne
    obtain ⟨B', hB', hB'e⟩ := exists_tauW w' hne
    apply le_antisymm
    · have := tauW_le w hB'; rw [hs B' hB'] at this; omega
    · have := tauW_le w' hB; rw [← hs B hB] at this; omega
  · rw [bas_tauW_empty _ hne, bas_tauW_empty _ hne]

theorem bas_packsW_mono {L : Finset (Finset α)} {w w' : α → ℕ}
    (h : ∀ x ∈ ground L, w x = w' x) : PacksW L w → PacksW L w' := by
  rintro ⟨q, hq, B, hB, hBq, hmin⟩
  have hs : ∀ B ∈ blocker L, ∑ x ∈ B, w x = ∑ x ∈ B, w' x := fun B hB =>
    Finset.sum_congr rfl (fun x hx => h x (blocker_subset_ground hB hx))
  refine ⟨q, fun x hx => (h x hx) ▸ hq x hx, B, hB, (hs B hB) ▸ hBq, fun B' hB' => ?_⟩
  rw [← hs B hB, ← hs B' hB']; exact hmin B' hB'

theorem packsW_congr {L : Finset (Finset α)} {w w' : α → ℕ}
    (h : ∀ x ∈ ground L, w x = w' x) : PacksW L w ↔ PacksW L w' :=
  ⟨bas_packsW_mono h, bas_packsW_mono (fun x hx => (h x hx).symm)⟩

theorem isMengerian_iff (L : Finset (Finset α)) :
    IsMengerian L ↔ L = {∅} ∨ ∀ w : α → ℕ, PacksW L w := Iff.rfl

/-- Weak duality: a packing with loads `≤ w` has value at most `w(B)` for each `B ∈ b(L)`. -/
theorem sum_le_of_load_le {L : Finset (Finset α)} {w : α → ℕ} {q : Finset α → ℕ}
    (hq : ∀ x ∈ ground L, ∑ A ∈ L.filter (fun A => x ∈ A), q A ≤ w x)
    {B : Finset α} (hB : B ∈ blocker L) : ∑ A ∈ L, q A ≤ ∑ x ∈ B, w x := by
  rw [mem_blocker] at hB
  rcases hB with ⟨hBG, hMB, _⟩
  have hstep1 : ∑ A ∈ L, q A ≤ ∑ A ∈ L, ∑ x ∈ B, (if x ∈ A then q A else 0) := by
    refine Finset.sum_le_sum (fun A hA => ?_)
    rcases hMB A hA with ⟨x, hx⟩
    rw [Finset.mem_inter] at hx
    have hle := Finset.single_le_sum
      (f := fun y => if y ∈ A then q A else 0) (fun _ _ => Nat.zero_le _) hx.2
    simpa [hx.1] using hle
  rw [Finset.sum_comm] at hstep1
  refine le_trans hstep1 (Finset.sum_le_sum (fun x hxB => ?_))
  rw [← Finset.sum_filter]
  exact hq x (hBG hxB)

/-- A packing certificate: loads `≤ w` and value `≥ tauW L w` gives `PacksW`. -/
theorem packsW_of_le {L : Finset (Finset α)} (hne : (blocker L).Nonempty) {w : α → ℕ}
    (q : Finset α → ℕ)
    (hq : ∀ x ∈ ground L, ∑ A ∈ L.filter (fun A => x ∈ A), q A ≤ w x)
    (hv : tauW L w ≤ ∑ A ∈ L, q A) : PacksW L w := by
  obtain ⟨B, hB, hBe⟩ := exists_tauW w hne
  have h1 := sum_le_of_load_le hq hB
  refine ⟨q, hq, B, hB, by omega, fun B' hB' => ?_⟩
  rw [hBe]; exact tauW_le w hB'

/-- Unpacking `PacksW`: a packing with loads `≤ w` and value `tauW L w`. -/
theorem packsW_iff {L : Finset (Finset α)} (hne : (blocker L).Nonempty) {w : α → ℕ} :
    PacksW L w ↔ ∃ q : Finset α → ℕ,
      (∀ x ∈ ground L, ∑ A ∈ L.filter (fun A => x ∈ A), q A ≤ w x) ∧
        ∑ A ∈ L, q A = tauW L w := by
  constructor
  · rintro ⟨q, hq, B, hB, hBq, hmin⟩
    refine ⟨q, hq, ?_⟩
    obtain ⟨B1, hB1, hB1e⟩ := exists_tauW w hne
    have := tauW_le w hB
    have := hmin B1 hB1
    omega
  · rintro ⟨q, hq, hv⟩
    exact packsW_of_le hne q hq hv.ge

/-- Tightness: if `L_w` packs and is critical, every element carries load exactly `w`. -/
theorem load_eq_of_packsW_critW {L : Finset (Finset α)} {w : α → ℕ} {q : Finset α → ℕ}
    (hq : ∀ x ∈ ground L, ∑ A ∈ L.filter (fun A => x ∈ A), q A ≤ w x)
    (hv : ∑ A ∈ L, q A = tauW L w) (hc : CritW L w) :
    ∀ x ∈ ground L, ∑ A ∈ L.filter (fun A => x ∈ A), q A = w x := by
  intro x hx
  by_cases hw : w x = 0
  · have := hq x hx; omega
  · obtain ⟨B, hB, hxB, hBe⟩ := hc x hx (Nat.pos_of_ne_zero hw)
    have hge := sum_le_of_load_le (w := fun u => ∑ A ∈ L.filter (fun A => u ∈ A), q A)
      (fun _ _ => le_refl _) hB
    by_contra hne
    have hlt : ∑ A ∈ L.filter (fun A => x ∈ A), q A < w x := lt_of_le_of_ne (hq x hx) hne
    have : ∑ u ∈ B, ∑ A ∈ L.filter (fun A => u ∈ A), q A < ∑ u ∈ B, w u :=
      Finset.sum_lt_sum (fun u hu => hq u (blocker_subset_ground hB hu)) ⟨x, hxB, hlt⟩
    omega

/-! ### Parity in binary clutters -/

theorem bas_sum_load_eq (L : Finset (Finset α)) (q : Finset α → ℕ) (B : Finset α) :
    ∑ x ∈ B, ∑ A ∈ L.filter (fun A => x ∈ A), q A = ∑ A ∈ L, q A * (A ∩ B).card := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
  congr 2
  ext z
  simp only [Finset.mem_filter, Finset.mem_inter, and_comm]

/-- For a binary clutter, `∑_{u ∈ B} load(u) ≡ ∑_A q(A) (mod 2)` for `B ∈ b(L)`. -/
theorem sum_load_mod_two {L : Finset (Finset α)} (hbin : IsBinary L) (q : Finset α → ℕ)
    {B : Finset α} (hB : B ∈ blocker L) :
    (∑ x ∈ B, ∑ A ∈ L.filter (fun A => x ∈ A), q A) % 2 = (∑ A ∈ L, q A) % 2 := by
  rw [bas_sum_load_eq]
  have h1 := Finset.sum_nat_mod L 2 (fun A => q A * (A ∩ B).card)
  have h2 := Finset.sum_nat_mod L 2 q
  rw [h1, h2]
  congr 1
  refine Finset.sum_congr rfl fun A hA => ?_
  have h := Nat.odd_iff.1 (hbin A hA B hB)
  rw [Nat.mul_mod, h, mul_one, Nat.mod_mod]

theorem bas_sum_mod_two_card (B : Finset α) (w : α → ℕ) :
    (∑ u ∈ B, w u) % 2 = (B.filter (fun u => Odd (w u))).card % 2 := by
  rw [Finset.card_filter, Finset.sum_nat_mod, Finset.sum_nat_mod (f := fun u => if Odd (w u) then 1 else 0)]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases h : Odd (w u)
  · rw [if_pos h, Nat.odd_iff.1 h]
  · rw [if_neg h, Nat.not_odd_iff.1 h]

/-- The parity consequence of a critical packing of `L_w`: for every `B ∈ b(L)`, the number of
elements of `B` of odd weight is `≡ τ(L_w) (mod 2)`. -/
theorem parity_of_packsW {L : Finset (Finset α)} (hbin : IsBinary L) {w : α → ℕ}
    (hp : PacksW L w) (hc : CritW L w) :
    ∀ B ∈ blocker L, (B.filter (fun u => Odd (w u))).card % 2 = tauW L w % 2 := by
  intro B hB
  have hne : (blocker L).Nonempty := ⟨B, hB⟩
  obtain ⟨q, hq, hv⟩ := (packsW_iff hne).1 hp
  have hl := load_eq_of_packsW_critW hq hv hc
  rw [← bas_sum_mod_two_card, ← hv, ← sum_load_mod_two hbin q hB]
  congr 1
  exact Finset.sum_congr rfl fun u hu => (hl u (blocker_subset_ground hB hu)).symm

/-! ### Cycles, circuits, points -/

theorem isCycle_iff {L : Finset (Finset α)} {S : Finset α} :
    IsCycle L S ↔ S ⊆ ground L ∧ ∀ B ∈ blocker L, Even (S ∩ B).card := Iff.rfl

theorem isCycle_symmDiff {L : Finset (Finset α)} {S T : Finset α} (hS : IsCycle L S)
    (hT : IsCycle L T) : IsCycle L (symmDiff S T) := by
  refine ⟨?_, fun B hB => ?_⟩
  · intro x hx
    rw [Finset.mem_symmDiff] at hx
    rcases hx with ⟨h, _⟩ | ⟨h, _⟩
    · exact hS.1 h
    · exact hT.1 h
  · have e : symmDiff S T ∩ B = ((S ∩ B) \ (T ∩ B)) ∪ ((T ∩ B) \ (S ∩ B)) := by
      ext x; simp only [Finset.mem_inter, Finset.mem_symmDiff, Finset.mem_union,
        Finset.mem_sdiff]; tauto
    have hd : Disjoint ((S ∩ B) \ (T ∩ B)) ((T ∩ B) \ (S ∩ B)) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      exact (Finset.mem_sdiff.1 h2).2 (Finset.mem_sdiff.1 h1).1
    rw [e, Finset.card_union_of_disjoint hd]
    have a1 := Finset.card_sdiff_add_card_inter (S ∩ B) (T ∩ B)
    have a2 := Finset.card_sdiff_add_card_inter (T ∩ B) (S ∩ B)
    rw [Finset.inter_comm (T ∩ B)] at a2
    have e1 := Nat.even_iff.1 (hS.2 B hB)
    have e2 := Nat.even_iff.1 (hT.2 B hB)
    rw [Nat.even_iff]; omega

theorem circuit_mem_iff_of_pair {L : Finset (Finset α)} {u v : α} (hC : IsCircuit L {u, v})
    {B : Finset α} (hB : B ∈ blocker L) : u ∈ B ↔ v ∈ B := by
  by_cases huv : u = v
  · subst huv; rfl
  have hk := Nat.even_iff.1 (hC.2.1.2 B hB)
  constructor
  · intro hu
    by_contra hv
    have : ({u, v} ∩ B : Finset α) = {u} := by
      ext w; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, h⟩
        · rfl
        · exact absurd h hv
      · rintro rfl; exact ⟨Or.inl rfl, hu⟩
    rw [this, Finset.card_singleton] at hk; omega
  · intro hv
    by_contra hu
    have : ({u, v} ∩ B : Finset α) = {v} := by
      ext w; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, h⟩
        · exact absurd h hu
        · rfl
      · rintro rfl; exact ⟨Or.inr rfl, hv⟩
    rw [this, Finset.card_singleton] at hk; omega

theorem bas_singleton_not_cycle {L : Finset (Finset α)} (hL : IsClutter L) (x : α) :
    ¬ IsCycle L {x} := by
  intro h
  have hx : x ∈ ground L := h.1 (Finset.mem_singleton_self x)
  obtain ⟨A, hA, hxA⟩ := mem_ground.1 hx
  obtain ⟨B, hB, hAB⟩ := exists_blocker_inter_eq_singleton hL hA hxA
  have hxB : x ∈ B := (Finset.mem_inter.1 (hAB ▸ Finset.mem_singleton_self x : x ∈ A ∩ B)).2
  have he := Nat.even_iff.1 (h.2 B hB)
  have : ({x} ∩ B : Finset α) = {x} := by
    rw [Finset.singleton_inter_of_mem hxB]
  rw [this, Finset.card_singleton] at he; omega

theorem bas_pair_isCircuit {L : Finset (Finset α)} (hL : IsClutter L) {x y : α} (hxy : x ≠ y)
    (hx : x ∈ ground L) (hy : y ∈ ground L) (h : ∀ B ∈ blocker L, (x ∈ B ↔ y ∈ B)) :
    IsCircuit L {x, y} := by
  refine ⟨⟨x, Finset.mem_insert_self _ _⟩, ⟨?_, fun B hB => ?_⟩, fun C' hC' hne => ?_⟩
  · intro z hz; rcases Finset.mem_insert.1 hz with rfl | hz
    · exact hx
    · rw [Finset.mem_singleton.1 hz]; exact hy
  · by_cases hxB : x ∈ B
    · have hyB := (h B hB).1 hxB
      have : ({x, y} ∩ B : Finset α) = {x, y} := Finset.inter_eq_left.2 (by
        intro z hz; rcases Finset.mem_insert.1 hz with rfl | hz
        · exact hxB
        · rw [Finset.mem_singleton.1 hz]; exact hyB)
      rw [this, Finset.card_pair hxy]; exact even_two
    · have hyB : y ∉ B := fun hy => hxB ((h B hB).2 hy)
      have : ({x, y} ∩ B : Finset α) = ∅ := by
        ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
          Finset.notMem_empty, iff_false, not_and]
        rintro (rfl | rfl)
        · exact hxB
        · exact hyB
      rw [this, Finset.card_empty]; exact ⟨0, rfl⟩
  · rw [Finset.mem_ssubsets] at hC'
    obtain ⟨z, hz⟩ := hne
    have hzs : C' = {z} := by
      apply Finset.Subset.antisymm _ (Finset.singleton_subset_iff.2 hz)
      intro t ht
      have ht2 := hC'.1 ht
      have hz2 := hC'.1 hz
      rw [Finset.mem_singleton]
      by_contra htz
      apply hC'.2
      intro u hu
      rcases Finset.mem_insert.1 hu with rfl | hu
      · rcases Finset.mem_insert.1 ht2 with h1 | h1
        · rw [← h1]; exact ht
        · rcases Finset.mem_insert.1 hz2 with h2 | h2
          · rw [← h2]; exact hz
          · rw [Finset.mem_singleton] at h1 h2; exact absurd (h1.trans h2.symm) htz
      · rw [Finset.mem_singleton.1 hu]
        rcases Finset.mem_insert.1 ht2 with h1 | h1
        · rcases Finset.mem_insert.1 hz2 with h2 | h2
          · exact absurd (h1.trans h2.symm) htz
          · rw [← Finset.mem_singleton.1 h2]; exact hz
        · rw [← Finset.mem_singleton.1 h1]; exact ht
    rw [hzs]; exact bas_singleton_not_cycle hL z

theorem mem_point_self (L : Finset (Finset α)) (x : α) : x ∈ point L x := by
  unfold point; exact Finset.mem_insert_self _ _

/-- Parallel elements, intrinsically: for `x ∈ E(L)` of a binary clutter, `y ∈ ⟨x⟩` iff
`y ∈ E(L)` and every member of `b(L)` contains both or neither of `x, y`. -/
theorem mem_point_iff {L : Finset (Finset α)} (hL : IsClutter L) (hbin : IsBinary L)
    {x y : α} (hx : x ∈ ground L) :
    y ∈ point L x ↔ y ∈ ground L ∧ ∀ B ∈ blocker L, (x ∈ B ↔ y ∈ B) := by
  unfold point
  rw [Finset.mem_insert, Finset.mem_filter]
  constructor
  · rintro (rfl | ⟨hy, hC⟩)
    · exact ⟨hx, fun _ _ => Iff.rfl⟩
    · exact ⟨hy, fun B hB => circuit_mem_iff_of_pair hC hB⟩
  · rintro ⟨hy, h⟩
    by_cases hxy : y = x
    · exact Or.inl hxy
    · exact Or.inr ⟨hy, bas_pair_isCircuit hL (Ne.symm hxy) hx hy h⟩

theorem point_subset_ground {L : Finset (Finset α)} {x : α} (hx : x ∈ ground L) :
    point L x ⊆ ground L := by
  unfold point
  intro y hy
  rcases Finset.mem_insert.1 hy with rfl | hy
  · exact hx
  · exact (Finset.mem_filter.1 hy).1

theorem point_eq_of_mem {L : Finset (Finset α)} (hL : IsClutter L) (hbin : IsBinary L)
    {x y : α} (hx : x ∈ ground L) (hy : y ∈ point L x) : point L y = point L x := by
  obtain ⟨hyg, hxy⟩ := (mem_point_iff hL hbin hx).1 hy
  ext z
  rw [mem_point_iff hL hbin hx, mem_point_iff hL hbin hyg]
  constructor
  · rintro ⟨hz, h⟩; exact ⟨hz, fun B hB => (hxy B hB).trans (h B hB)⟩
  · rintro ⟨hz, h⟩; exact ⟨hz, fun B hB => (hxy B hB).symm.trans (h B hB)⟩

theorem mem_point_comm {L : Finset (Finset α)} (hL : IsClutter L) (hbin : IsBinary L)
    {x y : α} (hx : x ∈ ground L) (hy : y ∈ point L x) : x ∈ point L y := by
  rw [point_eq_of_mem hL hbin hx hy]; exact mem_point_self L x

theorem point_subset_of_mem_blocker {L : Finset (Finset α)} (hL : IsClutter L)
    (hbin : IsBinary L) {x : α} {B : Finset α} (hB : B ∈ blocker L) (hx : x ∈ B) :
    point L x ⊆ B := by
  have hxg := blocker_subset_ground hB hx
  intro z hz
  exact ((mem_point_iff hL hbin hxg).1 hz).2 B hB |>.1 hx

theorem bas_exists_circuit_sub {L : Finset (Finset α)} {S : Finset α} (hS : IsCycle L S)
    (hne : S.Nonempty) : ∃ C ⊆ S, IsCircuit L C := by
  obtain ⟨C, hCS, ⟨hCne, hC⟩, hmin⟩ := bas_exists_minimal_subset
    (fun C => C.Nonempty ∧ IsCycle L C) S.card S rfl ⟨hne, hS⟩
  refine ⟨C, hCS, hCne, hC, fun C' hC' hC'ne hcyc => ?_⟩
  exact hmin C' (Finset.mem_ssubsets.1 hC') ⟨hC'ne, hcyc⟩

theorem bas_circuit_card_ge_two {L : Finset (Finset α)} (hL : IsClutter L) {C : Finset α}
    (hC : IsCircuit L C) : 2 ≤ C.card := by
  by_contra h
  have h1 : C.card = 1 := by
    have := Finset.card_pos.2 hC.1; omega
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 h1
  exact bas_singleton_not_cycle hL x hC.2.1

theorem bas_symmDiff_sub {S C : Finset α} (h : C ⊆ S) : symmDiff S C = S \ C := by
  ext x; simp only [Finset.mem_symmDiff, Finset.mem_sdiff]
  constructor
  · rintro (h1 | ⟨h1, h2⟩)
    · exact h1
    · exact absurd (h h1) h2
  · intro h1; exact Or.inl h1

/-- A cycle with at most five elements, no two of which are parallel, is a circuit. -/
theorem isCircuit_of_isCycle_small {L : Finset (Finset α)} (hL : IsClutter L)
    (hbin : IsBinary L) {S : Finset α} (hS : IsCycle L S) (hne : S.Nonempty)
    (hcard : S.card ≤ 5) (hpar : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → y ∉ point L x) :
    IsCircuit L S := by
  obtain ⟨C, hCS, hC⟩ := bas_exists_circuit_sub hS hne
  have two : ∀ C ⊆ S, IsCircuit L C → 3 ≤ C.card := by
    intro D hDS hD
    have h2 := bas_circuit_card_ge_two hL hD
    by_contra h3
    have : D.card = 2 := by omega
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 this
    apply hpar a (hDS (Finset.mem_insert_self _ _)) b
      (hDS (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) hab
    unfold point
    refine Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨?_, hD⟩)
    exact hS.1 (hDS (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  by_cases hCe : C = S
  · rw [← hCe]; exact hC
  have hss : C ⊂ S := Finset.ssubset_iff_subset_ne.2 ⟨hCS, hCe⟩
  have hcyc : IsCycle L (S \ C) := by
    rw [← bas_symmDiff_sub hCS]; exact isCycle_symmDiff hS hC.2.1
  have hne2 : (S \ C).Nonempty := Finset.sdiff_nonempty.2 (fun h => hCe (Finset.Subset.antisymm hCS h))
  obtain ⟨C', hC'S, hC'⟩ := bas_exists_circuit_sub hcyc hne2
  have h1 := two C hCS hC
  have h2 := two C' (hC'S.trans Finset.sdiff_subset) hC'
  have h3 := Finset.card_le_card hC'S
  have h4 := Finset.card_sdiff_add_card_inter S C
  rw [Finset.inter_eq_right.2 hCS] at h4
  omega

/-- Every cycle contained in `E(L)` of a binary clutter is a disjoint union of circuits; in
particular a nonempty cycle includes a circuit through any of its elements. -/
theorem exists_circuit_of_isCycle {L : Finset (Finset α)} (hL : IsClutter L)
    (hbin : IsBinary L) {S : Finset α} (hS : IsCycle L S) {x : α} (hx : x ∈ S) :
    ∃ C ⊆ S, IsCircuit L C ∧ x ∈ C ∧ IsCycle L (S \ C) := by
  suffices H : ∀ n, ∀ S : Finset α, S.card = n → IsCycle L S → x ∈ S →
      ∃ C ⊆ S, IsCircuit L C ∧ x ∈ C by
    obtain ⟨C, hCS, hC, hxC⟩ := H _ S rfl hS hx
    refine ⟨C, hCS, hC, hxC, ?_⟩
    rw [← bas_symmDiff_sub hCS]; exact isCycle_symmDiff hS hC.2.1
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S hn hS hx
    obtain ⟨C, hCS, hC⟩ := bas_exists_circuit_sub hS ⟨x, hx⟩
    by_cases hxC : x ∈ C
    · exact ⟨C, hCS, hC, hxC⟩
    · have hcyc : IsCycle L (S \ C) := by
        rw [← bas_symmDiff_sub hCS]; exact isCycle_symmDiff hS hC.2.1
      have hlt : (S \ C).card < n := by
        rw [← hn]; apply Finset.card_lt_card
        refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.sdiff_subset, fun he => ?_⟩
        obtain ⟨c, hc⟩ := hC.1
        have : c ∈ S \ C := by rw [he]; exact hCS hc
        exact (Finset.mem_sdiff.1 this).2 hc
      obtain ⟨C', hC'S, hC', hxC'⟩ := ih _ hlt (S \ C) rfl hcyc (Finset.mem_sdiff.2 ⟨hx, hxC⟩)
      exact ⟨C', hC'S.trans Finset.sdiff_subset, hC', hxC'⟩

/-! ### Arrows -/

theorem arrow_irrefl (L : Finset (Finset α)) (x : α) : ¬ Arrow L x x :=
  fun h => h.2.2.2 (mem_point_self L x)

theorem arrow_mb_trans {L : Finset (Finset α)} {x y z : α} (hxy : Arrow L x y)
    (hyz : Arrow L y z) : ∀ B ∈ mb L, x ∈ B → z ∈ B :=
  fun B hB hx => hyz.2.2.1 B hB (hxy.2.2.1 B hB hx)

/-! ### Contraction -/

theorem mem_contraction {L : Finset (Finset α)} {Z A : Finset α} :
    A ∈ contraction L Z ↔ (∃ A₀ ∈ L, A = A₀ \ Z) ∧
      ∀ A₁ ∈ L, A₁ \ Z ⊆ A → A₁ \ Z = A := by
  unfold contraction
  simp only [Finset.mem_filter, Finset.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  constructor
  · rintro ⟨⟨A₀, hA₀, rfl⟩, h⟩; exact ⟨⟨A₀, hA₀, rfl⟩, h⟩
  · rintro ⟨⟨A₀, hA₀, rfl⟩, h⟩; exact ⟨⟨A₀, hA₀, rfl⟩, h⟩

theorem contraction_isClutter (L : Finset (Finset α)) (Z : Finset α) :
    IsClutter (contraction L Z) := by
  intro A hA B hB hAB
  obtain ⟨⟨A₀, hA₀, rfl⟩, _⟩ := mem_contraction.1 hA
  exact (mem_contraction.1 hB).2 A₀ hA₀ hAB

theorem ground_contraction_subset (L : Finset (Finset α)) (Z : Finset α) :
    ground (contraction L Z) ⊆ ground L \ Z := by
  intro x hx
  obtain ⟨A, hA, hxA⟩ := mem_ground.1 hx
  obtain ⟨⟨A₀, hA₀, rfl⟩, _⟩ := mem_contraction.1 hA
  rw [Finset.mem_sdiff] at hxA ⊢
  exact ⟨subset_ground hA₀ hxA.1, hxA.2⟩

theorem bas_exists_contraction_sub (L : Finset (Finset α)) (Z : Finset α) {A : Finset α}
    (hA : A ∈ L) : ∃ X ∈ contraction L Z, X ⊆ A \ Z := by
  obtain ⟨X, hXs, hX, hmin⟩ := bas_exists_minimal_subset
    (fun C => C ∈ L.image (· \ Z)) (A \ Z).card (A \ Z) rfl (Finset.mem_image_of_mem _ hA)
  refine ⟨X, ?_, hXs⟩
  unfold contraction
  refine Finset.mem_filter.2 ⟨hX, fun A' hA' hA'X => ?_⟩
  by_contra hne
  exact hmin A' (Finset.ssubset_iff_subset_ne.2 ⟨hA'X, hne⟩) hA'

theorem bas_blocker_contraction_of {L : Finset (Finset α)} {Z B : Finset α}
    (hB : B ∈ blocker L) (hBZ : Disjoint B Z) : B ∈ blocker (contraction L Z) := by
  obtain ⟨hBG, hM, hmin⟩ := mem_blocker.1 hB
  refine mem_blocker.2 ⟨?_, ?_, ?_⟩
  · intro b hb
    by_contra hbg
    apply hmin (B.erase b) (Finset.erase_ssubset hb)
    intro A hA
    obtain ⟨X, hX, hXs⟩ := bas_exists_contraction_sub L Z hA
    obtain ⟨⟨A', hA', rfl⟩, _⟩ := mem_contraction.1 hX
    obtain ⟨y, hy⟩ := hM A' hA'
    rw [Finset.mem_inter] at hy
    have hyZ : y ∉ Z := Finset.disjoint_left.1 hBZ hy.2
    have hyX : y ∈ A' \ Z := Finset.mem_sdiff.2 ⟨hy.1, hyZ⟩
    have hyb : y ≠ b := by
      rintro rfl; exact hbg (mem_ground.2 ⟨_, hX, hyX⟩)
    exact ⟨y, Finset.mem_inter.2 ⟨(Finset.mem_sdiff.1 (hXs hyX)).1,
      Finset.mem_erase.2 ⟨hyb, hy.2⟩⟩⟩
  · intro X hX
    obtain ⟨⟨A₀, hA₀, rfl⟩, _⟩ := mem_contraction.1 hX
    obtain ⟨y, hy⟩ := hM A₀ hA₀
    rw [Finset.mem_inter] at hy
    exact ⟨y, Finset.mem_inter.2 ⟨Finset.mem_sdiff.2 ⟨hy.1, Finset.disjoint_left.1 hBZ hy.2⟩,
      hy.2⟩⟩
  · intro B' hB' hM'
    apply hmin B' hB'
    intro A hA
    obtain ⟨X, hX, hXs⟩ := bas_exists_contraction_sub L Z hA
    obtain ⟨y, hy⟩ := hM' X hX
    rw [Finset.mem_inter] at hy
    exact ⟨y, Finset.mem_inter.2 ⟨(Finset.mem_sdiff.1 (hXs hy.1)).1, hy.2⟩⟩

/-- (2.1): `b(L/Z) = b(L)\Z`. -/
theorem mem_blocker_contraction {L : Finset (Finset α)} {Z B : Finset α} :
    B ∈ blocker (contraction L Z) ↔ B ∈ blocker L ∧ Disjoint B Z := by
  constructor
  · intro hB
    obtain ⟨hBG, hM, hmin⟩ := mem_blocker.1 hB
    have hBZ : Disjoint B Z := by
      rw [Finset.disjoint_left]; intro x hx hxZ
      exact (Finset.mem_sdiff.1 (ground_contraction_subset L Z (hBG hx))).2 hxZ
    have hML : Meets L B := by
      intro A hA
      obtain ⟨X, hX, hXs⟩ := bas_exists_contraction_sub L Z hA
      obtain ⟨y, hy⟩ := hM X hX
      rw [Finset.mem_inter] at hy
      exact ⟨y, Finset.mem_inter.2 ⟨(Finset.mem_sdiff.1 (hXs hy.1)).1, hy.2⟩⟩
    obtain ⟨B₀, hB₀, hB₀s⟩ := exists_blocker_subset L B hML
    have hB₀Z : Disjoint B₀ Z := Finset.disjoint_of_subset_left hB₀s hBZ
    have hB₀c := bas_blocker_contraction_of hB₀ hB₀Z
    have he : B₀ = B := by
      by_contra hne
      exact hmin B₀ (Finset.ssubset_iff_subset_ne.2 ⟨hB₀s, hne⟩) (mem_blocker.1 hB₀c).2.1
    subst he
    exact ⟨hB₀, hBZ⟩
  · rintro ⟨hB, hBZ⟩; exact bas_blocker_contraction_of hB hBZ

theorem contraction_isBinary {L : Finset (Finset α)} (hbin : IsBinary L) (Z : Finset α) :
    IsBinary (contraction L Z) := by
  intro A hA B hB
  obtain ⟨⟨A₀, hA₀, rfl⟩, _⟩ := mem_contraction.1 hA
  obtain ⟨hB', hBZ⟩ := mem_blocker_contraction.1 hB
  have : (A₀ \ Z) ∩ B = A₀ ∩ B := by
    ext x; simp only [Finset.mem_inter, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, Finset.disjoint_left.1 hBZ h2⟩, h2⟩
  rw [this]; exact hbin A₀ hA₀ B hB'

end SeymourMFMC.Binary


