-- Prove2me | Definitions.hex_d9.hex_b3.Def_CB_30
-- name    : CB_30
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T02:39:05.83371+00:00
-- url     : https://prove2.me/theorems/d9b3c804-8fe2-5c07-9f0d-8217e0d70d3e
-- title:
--   Coordinating Boundaries library, part 30
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.MRG.Levels`, `Solutions.MRG.PartB` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Mathlib
import Definitions.hex_e0.hex_79.Def_CoordBoundaries_Throughput_Partition

section
open Classical
namespace CoordBoundaries.Throughput
namespace MRG
end MRG
namespace Partition
section PartFacts
variable {I : Instance} (P : Partition I.T)
theorem mrg_pt_le {a b : Fin (P.len + 1)} (h : a ≤ b) : P.pt a ≤ P.pt b := P.pt_mono.monotone h
theorem mrg_lo_lt_hi (k : Fin P.len) : P.lo k < P.hi k := by
  unfold Partition.lo Partition.hi
  exact P.pt_mono (Fin.castSucc_lt_succ)
theorem mrg_hi_le_lo {k' k : Fin P.len} (h : k' < k) : P.hi k' ≤ P.lo k := by
  unfold Partition.lo Partition.hi
  apply P.mrg_pt_le
  rw [Fin.le_def]; simp; omega
theorem mrg_hi_le_hi {k k' : Fin P.len} (h : k ≤ k') : P.hi k ≤ P.hi k' := by
  unfold Partition.hi; apply P.mrg_pt_le; rw [Fin.le_def]; simp; omega
theorem mrg_lo_le_lo {k k' : Fin P.len} (h : k ≤ k') : P.lo k ≤ P.lo k' := by
  unfold Partition.lo; apply P.mrg_pt_le; rw [Fin.le_def]; simp; omega
theorem mrg_BL_eq_of (j : Fin I.n) (k : Fin P.len) (h1 : P.lo k ≤ I.r j) (h2 : I.r j < P.hi k) :
    P.BL j = k := by
  unfold Partition.BL
  have : (Finset.univ.filter fun k' : Fin P.len => P.hi k' ≤ I.r j) = Finset.Iio k := by
    ext k'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
    constructor
    · intro h; by_contra hc; push Not at hc
      have := P.mrg_hi_le_hi hc; omega
    · intro h; have := P.mrg_hi_le_lo h; omega
  rw [this, Fin.card_Iio]
theorem mrg_BR_eq_of (j : Fin I.n) (k : Fin P.len) (h1 : P.lo k < I.d j) (h2 : I.d j ≤ P.hi k) :
    P.BR j = k := by
  unfold Partition.BR
  have : (Finset.univ.filter fun k' : Fin P.len => P.hi k' < I.d j) = Finset.Iio k := by
    ext k'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
    constructor
    · intro h; by_contra hc; push Not at hc
      have := P.mrg_hi_le_hi hc; omega
    · intro h; have := P.mrg_hi_le_lo h; omega
  rw [this, Fin.card_Iio]
theorem mrg_not_eligible_char (j : Fin I.n) (k : Fin P.len) (t : ℕ) (hp : 0 < I.p j)
    (hw1 : I.r j ≤ t) (hw2 : t + I.p j ≤ I.d j) (hk1 : P.lo k ≤ t) (hk2 : t + I.p j ≤ P.hi k)
    (hne : ¬ P.Eligible j k) : P.BlockInWindow j k ∧ ¬ P.SpansSuperOf j k := by
  have elig_of_BL : P.BL j = k → False := by
    intro hBL; apply hne
    by_cases hloc : P.BL j = P.BR j
    · exact Or.inl ⟨hloc, hBL.symm⟩
    · exact Or.inr ⟨hloc, Or.inl hBL.symm⟩
  have elig_of_BR : P.BR j = k → False := by
    intro hBR; apply hne
    by_cases hloc : P.BL j = P.BR j
    · exact Or.inl ⟨hloc, by rw [hloc]; exact hBR.symm⟩
    · exact Or.inr ⟨hloc, Or.inr (Or.inl hBR.symm)⟩
  have hBW : P.BlockInWindow j k := by
    by_contra hc
    unfold Partition.BlockInWindow at hc
    rcases not_and_or.mp hc with h | h
    · push Not at h
      exact elig_of_BL (P.mrg_BL_eq_of j k (by omega) (by omega))
    · push Not at h
      exact elig_of_BR (P.mrg_BR_eq_of j k (by omega) (by omega))
  refine ⟨hBW, fun hsp => ?_⟩
  apply hne
  by_cases hloc : P.BL j = P.BR j
  · 
    left; refine ⟨hloc, ?_⟩
    obtain ⟨hb1, hb2⟩ := hBW
    have hle : P.BL j ≤ k := by
      unfold Partition.BL
      calc (Finset.univ.filter fun k' : Fin P.len => P.hi k' ≤ I.r j).card
          ≤ (Finset.Iio k).card := by
            apply Finset.card_le_card; intro k' hk'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk'
            simp only [Finset.mem_Iio]; by_contra hc; push Not at hc
            have := P.mrg_hi_le_hi hc; have := P.mrg_lo_lt_hi k; omega
        _ = k := Fin.card_Iio k
    have hge : (k : ℕ) ≤ P.BR j := by
      unfold Partition.BR
      calc (k : ℕ) = (Finset.Iio k).card := (Fin.card_Iio k).symm
        _ ≤ _ := by
            apply Finset.card_le_card; intro k' hk'
            simp only [Finset.mem_Iio] at hk'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have := P.mrg_hi_le_lo hk'; have := P.mrg_lo_lt_hi k; omega
    omega
  · exact Or.inr ⟨hloc, Or.inr (Or.inr hsp)⟩
theorem mrg_block_unique (j : Fin I.n) (t : ℕ) (hp : 0 < I.p j) (k k' : Fin P.len)
    (h1 : P.lo k ≤ t) (h2 : t + I.p j ≤ P.hi k) (h1' : P.lo k' ≤ t) (h2' : t + I.p j ≤ P.hi k') :
    k = k' := by
  rcases lt_trichotomy k k' with h | h | h
  · have := P.mrg_hi_le_lo h; omega
  · exact h
  · have := P.mrg_hi_le_lo h; omega
end PartFacts
end Partition
namespace MRG
theorem tau_lt {τ : ℕ → ℕ} {r : ℕ} (hm : ∀ a < r, τ a < τ (a + 1)) {a b : ℕ} (hab : a < b)
    (hb : b ≤ r) : τ a < τ b := by
  induction b with
  | zero => omega
  | succ b ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hab with h | h
    · exact lt_trans (ih h (by omega)) (hm b (by omega))
    · subst h; exact hm a (by omega)
theorem tau_le {τ : ℕ → ℕ} {r : ℕ} (hm : ∀ a < r, τ a < τ (a + 1)) {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ r) : τ a ≤ τ b := by
  rcases Nat.lt_or_eq_of_le hab with h | h
  · exact (tau_lt hm h hb).le
  · rw [h]
def lvLen (r g : ℕ) : ℕ := (r + g - 1) / g
theorem lt_lvLen_iff {r g c : ℕ} (hg : 0 < g) : c < lvLen r g ↔ c * g < r := by
  unfold lvLen
  constructor
  · intro h
    have : (c + 1) * g ≤ r + g - 1 := (Nat.le_div_iff_mul_le hg).mp h
    rw [Nat.add_mul] at this; omega
  · intro h
    apply (Nat.le_div_iff_mul_le hg).mpr
    rw [Nat.succ_mul]; omega
theorem lvLen_mul_ge {r g : ℕ} (hg : 0 < g) : r ≤ lvLen r g * g := by
  unfold lvLen
  have h1 := Nat.div_add_mod (r + g - 1) g
  have h2 := Nat.mod_lt (r + g - 1) hg
  rw [Nat.mul_comm]; omega
def levelPart (T r g Γ : ℕ) (τ : ℕ → ℕ) (h0 : τ 0 = 0) (hr : τ r = T)
    (hm : ∀ a < r, τ a < τ (a + 1)) (hg : 0 < g) : Partition T where
  len := lvLen r g
  pt c := τ (min ((c : ℕ) * g) r)
  pt_mono := by
    intro c c' hcc'
    have hc : (c : ℕ) < lvLen r g := by have := c'.isLt; rw [Fin.lt_def] at hcc'; omega
    rw [lt_lvLen_iff hg] at hc
    have hcc : (c : ℕ) < c' := hcc'
    have : (c : ℕ) * g < (c' : ℕ) * g := Nat.mul_lt_mul_of_pos_right hcc hg
    simp only
    rw [min_eq_left hc.le]
    apply tau_lt hm _ (min_le_right _ _)
    exact lt_min this hc
  pt_zero := by simp [h0]
  pt_last := by
    simp only [Fin.val_last]
    rw [min_eq_right (lvLen_mul_ge hg), hr]
  sb c := (c : ℕ) / Γ
  sb_mono := by
    intro a b hab; exact Nat.div_le_div_right hab
section LP
variable {I : Instance} {r g Γ : ℕ} {τ : ℕ → ℕ} {h0 : τ 0 = 0} {hr : τ r = I.T}
  {hm : ∀ a < r, τ a < τ (a + 1)} {hg : 0 < g}
@[simp] theorem levelPart_len : (levelPart I.T r g Γ τ h0 hr hm hg).len = lvLen r g := rfl
theorem levelPart_lo (c : Fin (levelPart I.T r g Γ τ h0 hr hm hg).len) :
    (levelPart I.T r g Γ τ h0 hr hm hg).lo c = τ (min ((c : ℕ) * g) r) := rfl
theorem levelPart_hi (c : Fin (levelPart I.T r g Γ τ h0 hr hm hg).len) :
    (levelPart I.T r g Γ τ h0 hr hm hg).hi c = τ (min (((c : ℕ) + 1) * g) r) := rfl
theorem levelPart_sb (c : Fin (levelPart I.T r g Γ τ h0 hr hm hg).len) :
    (levelPart I.T r g Γ τ h0 hr hm hg).sb c = (c : ℕ) / Γ := rfl
theorem div_lt_lvLen {a : ℕ} (ha : a < r) (hg : 0 < g) : a / g < lvLen r g := by
  rw [lt_lvLen_iff hg]; exact lt_of_le_of_lt (Nat.div_mul_le_self a g) ha
end LP
theorem tau_min_le {τ : ℕ → ℕ} {r : ℕ} (hm : ∀ a < r, τ a < τ (a + 1)) {x y : ℕ} (h : x ≤ y) :
    τ (min x r) ≤ τ (min y r) :=
  tau_le hm (min_le_min_right r h) (min_le_right _ _)
theorem div_mul_mono {a g u : ℕ} : a / (g * u) * (g * u) ≤ a / g * g := by
  rcases Nat.eq_zero_or_pos g with hg | hg
  · subst hg; simp
  rw [← Nat.div_div_eq_div_mul]
  calc a / g / u * (g * u) = (a / g / u * u) * g := by ring
    _ ≤ a / g * g := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
theorem succ_div_mul_mono {a g u : ℕ} (hu : 0 < u) :
    (a / g + 1) * g ≤ (a / (g * u) + 1) * (g * u) := by
  rcases Nat.eq_zero_or_pos g with hg | hg
  · subst hg; simp
  rw [← Nat.div_div_eq_div_mul]
  have : a / g + 1 ≤ (a / g / u + 1) * u := by
    have := Nat.lt_div_mul_add (a := a / g) hu; rw [Nat.add_mul]; simp at this ⊢; omega
  calc (a / g + 1) * g ≤ (a / g / u + 1) * u * g := Nat.mul_le_mul_right _ this
    _ = (a / g / u + 1) * (g * u) := by ring
end MRG
end CoordBoundaries.Throughput
end
section
open Classical
namespace CoordBoundaries.Throughput
namespace MRG
abbrev NSched (I : Instance) := Fin I.n → Option (Fin I.m × ℕ)
def toSched {I : Instance} (O : NSched I) : Sched I := fun j => (O j).map fun x => (x.1, (x.2 : ℝ))
def NFeasible (I : Instance) (O : NSched I) : Prop :=
  (∀ j i t, O j = some (i, t) → I.r j ≤ t ∧ t + I.p j ≤ I.d j) ∧
  (∀ j k i t t', j ≠ k → O j = some (i, t) → O k = some (i, t') → t + I.p j ≤ t' ∨ t' + I.p k ≤ t)
noncomputable def njobs {I : Instance} (O : NSched I) : Finset (Fin I.n) :=
  Finset.univ.filter fun j => (O j).isSome
noncomputable def elemJobs {I : Instance} (τ : ℕ → ℕ) (O : NSched I) (a : ℕ) : Finset (Fin I.n) :=
  Finset.univ.filter fun j => ∃ i t, O j = some (i, t) ∧ τ a ≤ t ∧ t + I.p j ≤ τ (a + 1)
theorem toSched_eq_some {I : Instance} {O : NSched I} {j : Fin I.n} {i : Fin I.m} {S : ℝ}
    (h : toSched O j = some (i, S)) : ∃ t : ℕ, O j = some (i, t) ∧ S = t := by
  unfold toSched at h
  cases hO : O j with
  | none => rw [hO] at h; simp at h
  | some x =>
    rw [hO] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨x.2, by rw [← h.1], h.2.symm⟩
theorem toSched_of {I : Instance} {O : NSched I} {j : Fin I.n} {i : Fin I.m} {t : ℕ}
    (h : O j = some (i, t)) : toSched O j = some (i, (t : ℝ)) := by
  unfold toSched; rw [h]; rfl
theorem scheduled_toSched {I : Instance} (O : NSched I) : scheduled (toSched O) = njobs O := by
  unfold scheduled njobs toSched; ext j; simp
theorem feasible_toSched {I : Instance} {O : NSched I} (h : NFeasible I O) :
    Feasible I (toSched O) := by
  constructor
  · intro j i S hS
    obtain ⟨t, ht, rfl⟩ := toSched_eq_some hS
    obtain ⟨h1, h2⟩ := h.1 j i t ht
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  · intro j k i S S' hjk hS hS'
    obtain ⟨t, ht, rfl⟩ := toSched_eq_some hS
    obtain ⟨t', ht', rfl⟩ := toSched_eq_some hS'
    rcases h.2 j k i t t' hjk ht ht' with h1 | h1
    · left; exact_mod_cast h1
    · right; exact_mod_cast h1
def KeepP {I : Instance} (P : Partition I.T) (j : Fin I.n) (t : ℕ) : Prop :=
  ∃ k : Fin P.len, P.lo k ≤ t ∧ t + I.p j ≤ P.hi k ∧ P.Eligible j k
noncomputable def filterSched {I : Instance} (P : Partition I.T) (O : NSched I) : NSched I :=
  fun j => match O j with
    | none => none
    | some x => if KeepP P j x.2 then some x else none
theorem filterSched_some {I : Instance} {P : Partition I.T} {O : NSched I} {j i t}
    (h : filterSched P O j = some (i, t)) : O j = some (i, t) ∧ KeepP P j t := by
  unfold filterSched at h
  cases hO : O j with
  | none => rw [hO] at h; simp at h
  | some x =>
    rw [hO] at h; simp only at h
    split_ifs at h with hk
    · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, hk⟩
theorem filterSched_feasible {I : Instance} {P : Partition I.T} {O : NSched I}
    (h : NFeasible I O) : NFeasible I (filterSched P O) := by
  constructor
  · intro j i t ht; exact h.1 j i t (filterSched_some ht).1
  · intro j k i t t' hjk ht ht'
    exact h.2 j k i t t' hjk (filterSched_some ht).1 (filterSched_some ht').1
def InW (I : Instance) (τ : ℕ → ℕ) (r g : ℕ) (j : Fin I.n) (a : ℕ) : Prop :=
  I.r j ≤ τ (min (a / g * g) r) ∧ τ (min ((a / g + 1) * g) r) ≤ I.d j
theorem InW_mono {I : Instance} {τ : ℕ → ℕ} {r : ℕ} (hm : ∀ a < r, τ a < τ (a + 1))
    {G u : ℕ} (hu : 0 < u) {j : Fin I.n} {a : ℕ} (h : InW I τ r (G * u) j a) : InW I τ r G j a :=
  ⟨le_trans h.1 (tau_min_le hm div_mul_mono),
   le_trans (tau_min_le hm (succ_div_mul_mono hu)) h.2⟩
section Char
variable {I : Instance} {τ : ℕ → ℕ} {r : ℕ} {h0 : τ 0 = 0} {hr : τ r = I.T}
  {hm : ∀ a < r, τ a < τ (a + 1)}
theorem exec_level {g Γ : ℕ} (hg : 0 < g) {j : Fin I.n} {a t : ℕ} (ha : a < r)
    (h1 : τ a ≤ t) (h2 : t + I.p j ≤ τ (a + 1)) :
    let P := levelPart I.T r g Γ τ h0 hr hm hg
    ∃ hk : a / g < P.len, P.lo ⟨a / g, hk⟩ ≤ t ∧ t + I.p j ≤ P.hi ⟨a / g, hk⟩ := by
  intro P
  refine ⟨div_lt_lvLen ha hg, ?_, ?_⟩
  · rw [levelPart_lo]
    calc τ (min (a / g * g) r) ≤ τ (min a r) := tau_min_le hm (Nat.div_mul_le_self a g)
      _ = τ a := by rw [min_eq_left ha.le]
      _ ≤ t := h1
  · rw [levelPart_hi]
    show t + I.p j ≤ τ (min ((a / g + 1) * g) r)
    calc t + I.p j ≤ τ (a + 1) := h2
      _ = τ (min (a + 1) r) := by rw [min_eq_left (by omega)]
      _ ≤ _ := tau_min_le hm (by have := Nat.lt_div_mul_add (a := a) hg; rw [Nat.add_mul]; omega)
theorem notKeep_char {g Γ : ℕ} (hg : 0 < g) (hΓ : 0 < Γ) {j : Fin I.n} {a t : ℕ} (ha : a < r)
    (h1 : τ a ≤ t) (h2 : t + I.p j ≤ τ (a + 1)) (hp : 0 < I.p j)
    (hw1 : I.r j ≤ t) (hw2 : t + I.p j ≤ I.d j)
    (hnk : ¬ KeepP (levelPart I.T r g Γ τ h0 hr hm hg) j t) :
    InW I τ r g j a ∧ ¬ InW I τ r (g * Γ) j a := by
  set P := levelPart I.T r g Γ τ h0 hr hm hg with hP
  obtain ⟨hk, hk1, hk2⟩ := exec_level (h0 := h0) (hr := hr) (hm := hm) (Γ := Γ) hg ha h1 h2
  have hne : ¬ P.Eligible j ⟨a / g, hk⟩ := fun he => hnk ⟨_, hk1, hk2, he⟩
  obtain ⟨hBW, hsp⟩ := P.mrg_not_eligible_char j ⟨a / g, hk⟩ t hp hw1 hw2 hk1 hk2 hne
  refine ⟨hBW, fun hW => hsp ?_⟩
  intro k' hk'
  rw [levelPart_sb, levelPart_sb] at hk'
  simp only at hk'
  have e1 : a / (g * Γ) = (k' : ℕ) / Γ := by rw [← Nat.div_div_eq_div_mul]; exact hk'.symm
  constructor
  · rw [levelPart_lo]
    refine le_trans hW.1 (tau_min_le hm ?_)
    rw [e1]
    calc (k' : ℕ) / Γ * (g * Γ) = ((k' : ℕ) / Γ * Γ) * g := by ring
      _ ≤ k' * g := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
  · rw [levelPart_hi]
    refine le_trans (tau_min_le hm ?_) hW.2
    rw [e1]
    have := Nat.lt_div_mul_add (a := (k' : ℕ)) hΓ
    calc ((k' : ℕ) + 1) * g ≤ ((k' : ℕ) / Γ + 1) * Γ * g :=
          Nat.mul_le_mul_right _ (by rw [Nat.add_mul]; simp at this ⊢; omega)
      _ = ((k' : ℕ) / Γ + 1) * (g * Γ) := by ring
end Char
section Count
variable {I : Instance} {τ : ℕ → ℕ} {r : ℕ} {h0 : τ 0 = 0} {hr : τ r = I.T}
  {hm : ∀ a < r, τ a < τ (a + 1)}
theorem elem_unique (hm : ∀ a < r, τ a < τ (a + 1)) {p t a a' : ℕ} (hp : 0 < p)
    (ha : a < r) (ha' : a' < r) (h1 : τ a ≤ t) (h2 : t + p ≤ τ (a + 1))
    (h1' : τ a' ≤ t) (h2' : t + p ≤ τ (a' + 1)) : a = a' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := tau_le hm (show a + 1 ≤ a' by omega) ha'.le
    omega
  · have := tau_le hm (show a' + 1 ≤ a by omega) ha.le
    omega
theorem njobs_le {K₀ : ℕ} (O : NSched I)
    (hal : ∀ j i t, O j = some (i, t) → ∃ a < r, τ a ≤ t ∧ t + I.p j ≤ τ (a + 1))
    (hcnt : ∀ a < r, (elemJobs τ O a).card ≤ K₀) : (njobs O).card ≤ r * K₀ := by
  have hs : njobs O ⊆ (Finset.range r).biUnion (elemJobs τ O) := by
    intro j hj
    simp only [njobs, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    obtain ⟨⟨i, t⟩, hO⟩ := Option.isSome_iff_exists.1 hj
    obtain ⟨a, ha, h1, h2⟩ := hal j i t hO
    exact Finset.mem_biUnion.2 ⟨a, Finset.mem_range.2 ha,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, i, t, hO, h1, h2⟩⟩
  calc (njobs O).card ≤ ∑ a ∈ Finset.range r, (elemJobs τ O a).card :=
        (Finset.card_le_card hs).trans Finset.card_biUnion_le
    _ ≤ ∑ a ∈ Finset.range r, K₀ := Finset.sum_le_sum fun a ha => hcnt a (Finset.mem_range.1 ha)
    _ = r * K₀ := by simp
theorem block_count (hp : ∀ j, 0 < I.p j) {g Γ : ℕ} (hg : 0 < g) {K₀ : ℕ}
    (O O' : NSched I) (hsub : ∀ j i t, O' j = some (i, t) → O j = some (i, t))
    (hal : ∀ j i t, O j = some (i, t) → ∃ a < r, τ a ≤ t ∧ t + I.p j ≤ τ (a + 1))
    (hcnt : ∀ a < r, (elemJobs τ O a).card ≤ K₀)
    (c : Fin (levelPart I.T r g Γ τ h0 hr hm hg).len) :
    ((scheduled (toSched O')).filter fun j => ∃ (i : Fin I.m) (S : ℝ), toSched O' j = some (i, S) ∧
        (levelPart I.T r g Γ τ h0 hr hm hg).ExecIn c j S).card ≤ g * K₀ := by
  have hs : ((scheduled (toSched O')).filter fun j => ∃ (i : Fin I.m) (S : ℝ),
      toSched O' j = some (i, S) ∧ (levelPart I.T r g Γ τ h0 hr hm hg).ExecIn c j S) ⊆
      ((Finset.Ico ((c : ℕ) * g) (((c : ℕ) + 1) * g)).filter (· < r)).biUnion (elemJobs τ O) := by
    intro j hj
    simp only [Finset.mem_filter] at hj
    obtain ⟨_, i, S, hS, hE⟩ := hj
    obtain ⟨t, ht, rfl⟩ := toSched_eq_some hS
    have hO := hsub j i t ht
    obtain ⟨a, ha, h1, h2⟩ := hal j i t hO
    have hE1 : τ (min ((c : ℕ) * g) r) ≤ t := by
      have h := hE.1
      change ((τ (min ((c : ℕ) * g) r) : ℕ) : ℝ) ≤ _ at h
      exact_mod_cast h
    have hE2 : t + I.p j ≤ τ (min (((c : ℕ) + 1) * g) r) := by
      have h := hE.2
      change _ ≤ ((τ (min (((c : ℕ) + 1) * g) r) : ℕ) : ℝ) at h
      exact_mod_cast h
    have hpj := hp j
    have hca : (c : ℕ) * g ≤ a := by
      by_contra hlt
      push Not at hlt
      have h3 : τ (min (a + 1) r) ≤ τ (min ((c : ℕ) * g) r) := tau_min_le hm (by omega)
      rw [min_eq_left (by omega : a + 1 ≤ r)] at h3
      omega
    have hac : a < ((c : ℕ) + 1) * g := by
      by_contra hlt
      push Not at hlt
      have h3 : τ (min (((c : ℕ) + 1) * g) r) ≤ τ (min a r) := tau_min_le hm hlt
      rw [min_eq_left ha.le] at h3
      omega
    exact Finset.mem_biUnion.2 ⟨a, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨hca, hac⟩, ha⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, i, t, hO, h1, h2⟩⟩
  have hI : ((Finset.Ico ((c : ℕ) * g) (((c : ℕ) + 1) * g)).filter (· < r)).card ≤ g := by
    calc _ ≤ (Finset.Ico ((c : ℕ) * g) (((c : ℕ) + 1) * g)).card := Finset.card_filter_le _ _
      _ = g := by rw [Nat.card_Ico, Nat.add_mul]; omega
  calc _ ≤ _ := Finset.card_le_card hs
    _ ≤ ∑ a ∈ ((Finset.Ico ((c : ℕ) * g) (((c : ℕ) + 1) * g)).filter (· < r)),
          (elemJobs τ O a).card := Finset.card_biUnion_le
    _ ≤ ∑ a ∈ ((Finset.Ico ((c : ℕ) * g) (((c : ℕ) + 1) * g)).filter (· < r)), K₀ :=
          Finset.sum_le_sum fun a ha => hcnt a (Finset.mem_filter.1 ha).2
    _ = _ * K₀ := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ g * K₀ := Nat.mul_le_mul_right _ hI
theorem levelPart_numSuper {g Γ : ℕ} (hg : 0 < g) :
    (levelPart I.T r g Γ τ h0 hr hm hg).numSuper ≤ (levelPart I.T r g Γ τ h0 hr hm hg).len / Γ + 1 := by
  unfold Partition.numSuper
  calc _ ≤ (Finset.range ((levelPart I.T r g Γ τ h0 hr hm hg).len / Γ + 1)).card := by
        apply Finset.card_le_card
        intro x hx
        obtain ⟨c, _, rfl⟩ := Finset.mem_image.1 hx
        rw [levelPart_sb, Finset.mem_range]
        exact Nat.lt_succ_of_le (Nat.div_le_div_right c.isLt.le)
    _ = _ := Finset.card_range _
theorem njobs_filterSched (P : Partition I.T) (O : NSched I) :
    njobs (filterSched P O) = (njobs O).filter (fun j => ∃ i t, O j = some (i, t) ∧ KeepP P j t) := by
  ext j
  simp only [njobs, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    obtain ⟨⟨i, t⟩, ht⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨hO, hk⟩ := filterSched_some ht
    exact ⟨by rw [hO]; rfl, i, t, hO, hk⟩
  · rintro ⟨_, i, t, hO, hk⟩
    have : filterSched P O j = some (i, t) := by
      unfold filterSched; rw [hO]; simp only; rw [if_pos hk]
    rw [this]; rfl
end Count
theorem rbig_aux {q K₀ X r N OPT : ℕ} (hq : 100 ≤ q) (hK : 1 ≤ K₀)
    (hopt : (1 - 1 / (q : ℝ)) * (OPT : ℝ) ≤ (N : ℝ)) (hNr : N ≤ r * K₀) (hbig : 5 * K₀ * X ≤ OPT) :
    4 * X ≤ r := by
  by_contra hlt
  push Not at hlt
  have h1 : (r + 1) * K₀ ≤ 4 * X * K₀ := Nat.mul_le_mul_right _ hlt
  have hX : (r : ℝ) * K₀ + K₀ ≤ 4 * (X : ℝ) * K₀ := by
    have : r * K₀ + K₀ ≤ 4 * X * K₀ := by rw [Nat.add_mul, one_mul] at h1; exact h1
    exact_mod_cast this
  have hb : (5 : ℝ) * K₀ * X ≤ OPT := by exact_mod_cast hbig
  have hNr' : (N : ℝ) ≤ r * K₀ := by exact_mod_cast hNr
  have hinv : 1 / (q : ℝ) ≤ 1 / 100 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; norm_cast; omega
  have h99 : (99 / 100 : ℝ) * OPT ≤ N := by
    have : (1 / (q : ℝ)) * OPT ≤ (1 / 100) * OPT := mul_le_mul_of_nonneg_right hinv (by positivity)
    linarith
  have hK' : (1 : ℝ) ≤ K₀ := by exact_mod_cast hK
  have hX0 : (0 : ℝ) ≤ X := by positivity
  nlinarith [mul_nonneg hX0 (by linarith : (0:ℝ) ≤ K₀)]
theorem thr_aux {q N N' B OPT : ℕ} (hq : 100 ≤ q)
    (hopt : (1 - 1 / (q : ℝ)) * (OPT : ℝ) ≤ (N : ℝ)) (hNB : N' + B = N) (hlB : q * B ≤ N) :
    (1 - 2 * eta q) * (OPT : ℝ) ≤ (N' : ℝ) := by
  have hBq : (q : ℝ) * B ≤ N := by exact_mod_cast hlB
  have hNB' : (N' : ℝ) + B = N := by exact_mod_cast hNB
  have hq0 : (0 : ℝ) < q := by
    have : (0 : ℕ) < q := by omega
    exact_mod_cast this
  have hx1 : 1 / (q : ℝ) ≤ 1 / 100 := by
    rw [div_le_div_iff₀ hq0 (by norm_num)]; norm_cast; omega
  have hx0 : 0 < 1 / (q : ℝ) := by positivity
  have hB : (B : ℝ) ≤ N * (1 / q) := by
    rw [mul_one_div, le_div_iff₀ hq0]; linarith
  have hO0 : (0 : ℝ) ≤ OPT := by positivity
  have h1 : (1 - 1 / (q : ℝ)) * OPT * (1 - 1 / q) ≤ (N : ℝ) * (1 - 1 / q) :=
    mul_le_mul_of_nonneg_right hopt (by linarith)
  unfold eta
  nlinarith [mul_nonneg (mul_nonneg hx0.le hx0.le) hO0]
def lvG (Δ Γ l : ℕ) : ℕ := max (2 * Δ * Γ ^ l) 1
theorem lvG_pos {Δ Γ l : ℕ} : 0 < lvG Δ Γ l := lt_max_of_lt_right one_pos
theorem lvG_eq {Δ Γ l : ℕ} (hΔ : 1 ≤ Δ) (hΓ : 1 ≤ Γ) : lvG Δ Γ l = 2 * Δ * Γ ^ l := by
  unfold lvG
  have := Nat.one_le_pow l Γ hΓ
  exact max_eq_left (by nlinarith)
theorem levels_certify {I : Instance} (hI : I.Valid) {q K₀ Δ : ℕ} (hq : 100 ≤ q) (hK : 1 ≤ K₀)
    (hΔ : 1 ≤ Δ) (hm1 : 1 ≤ I.m)
    {τ : ℕ → ℕ} {r : ℕ} (h0 : τ 0 = 0) (hr : τ r = I.T) (hm : ∀ a < r, τ a < τ (a + 1))
    (O : NSched I) (hF : NFeasible I O)
    (hal : ∀ j i t, O j = some (i, t) → ∃ a < r, τ a ≤ t ∧ t + I.p j ≤ τ (a + 1))
    (hcnt : ∀ a < r, (elemJobs τ O a).card ≤ K₀)
    (hopt : (1 - 1 / (q : ℝ)) * (OPT I : ℝ) ≤ ((njobs O).card : ℝ))
    (hden : 2 * I.m * r * q ≤ (njobs O).card)
    (hbig : 5 * K₀ * Δ * (2 * K₀ * q ^ 7) ^ q ≤ OPT I) :
    ∃ l < q, ∃ O' : Sched I,
      (levelPart I.T r (lvG Δ (2 * K₀ * q ^ 7) l) (2 * K₀ * q ^ 7) τ h0 hr hm lvG_pos).Certifies
        q Δ (2 * Δ * (2 * K₀ * q ^ 7) ^ l * K₀) O' := by
  have hp : ∀ j, 0 < I.p j := fun j => (hI j).1
  have hq1 : 1 ≤ q := by omega
  have hΓ1 : 1 ≤ 2 * K₀ * q ^ 7 := by
    have := Nat.one_le_pow 7 q hq1
    nlinarith
  have hΓ0 : 0 < 2 * K₀ * q ^ 7 := hΓ1
  generalize hΓdef : 2 * K₀ * q ^ 7 = Γ at hΓ1 hΓ0 hbig ⊢
  set N := (njobs O).card with hNdef
  let keep : ℕ → Fin I.n → Prop := fun l j => ∃ i t, O j = some (i, t) ∧
    KeepP (levelPart I.T r (lvG Δ Γ l) Γ τ h0 hr hm lvG_pos) j t
  let Bad : ℕ → Finset (Fin I.n) := fun l => (njobs O).filter (fun j => ¬ keep l j)
  let W : ℕ → Finset (Fin I.n) := fun l => (njobs O).filter (fun j => ∃ i t a, O j = some (i, t) ∧
    a < r ∧ τ a ≤ t ∧ t + I.p j ≤ τ (a + 1) ∧ InW I τ r (lvG Δ Γ l) j a ∧
    ¬ InW I τ r (lvG Δ Γ (l + 1)) j a)
  have hGs : ∀ l, lvG Δ Γ (l + 1) = lvG Δ Γ l * Γ := by
    intro l; rw [lvG_eq hΔ hΓ1, lvG_eq hΔ hΓ1, pow_succ]; ring
  have hBW : ∀ l, Bad l ⊆ W l := by
    intro l j hj
    simp only [Bad, Finset.mem_filter] at hj
    obtain ⟨hjN, hnk⟩ := hj
    have hjN' := hjN
    simp only [njobs, Finset.mem_filter, Finset.mem_univ, true_and] at hjN'
    obtain ⟨⟨i, t⟩, hO⟩ := Option.isSome_iff_exists.1 hjN'
    obtain ⟨a, ha, h1, h2⟩ := hal j i t hO
    obtain ⟨hw1, hw2⟩ := hF.1 j i t hO
    have hnk' : ¬ KeepP (levelPart I.T r (lvG Δ Γ l) Γ τ h0 hr hm lvG_pos) j t :=
      fun hk => hnk ⟨i, t, hO, hk⟩
    obtain ⟨hA, hB⟩ := notKeep_char lvG_pos hΓ0 ha h1 h2 (hp j) hw1 hw2 hnk'
    refine Finset.mem_filter.2 ⟨hjN, i, t, a, hO, ha, h1, h2, hA, ?_⟩
    rw [hGs]; exact hB
  have key : ∀ l l', l < l' → ∀ j, j ∈ W l → j ∈ W l' → False := by
    intro l l' hll' j hj hj'
    simp only [W, Finset.mem_filter] at hj hj'
    obtain ⟨_, i, t, a, hO, ha, h1, h2, _, hB⟩ := hj
    obtain ⟨_, i', t', a', hO', ha', h1', h2', hA', _⟩ := hj'
    rw [hO] at hO'
    simp only [Option.some.injEq, Prod.mk.injEq] at hO'
    obtain ⟨-, rfl⟩ := hO'
    have e := elem_unique hm (hp j) ha ha' h1 h2 h1' h2'
    subst e
    have eg : lvG Δ Γ l' = lvG Δ Γ (l + 1) * Γ ^ (l' - (l + 1)) := by
      rw [lvG_eq hΔ hΓ1, lvG_eq hΔ hΓ1, mul_assoc (2 * Δ), ← pow_add]
      congr 2; omega
    rw [eg] at hA'
    exact hB (InW_mono hm (pow_pos hΓ0 _) hA')
  have hdisj : ((Finset.range q : Finset ℕ) : Set ℕ).PairwiseDisjoint W := by
    intro l _ l' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro j hj hj'
    rcases lt_or_gt_of_ne hne with h | h
    · exact key l l' h j hj hj'
    · exact key l' l h j hj' hj
  have hsum : ∑ l ∈ Finset.range q, (Bad l).card ≤ N := by
    calc ∑ l ∈ Finset.range q, (Bad l).card ≤ ∑ l ∈ Finset.range q, (W l).card :=
          Finset.sum_le_sum fun l _ => Finset.card_le_card (hBW l)
      _ = ((Finset.range q).biUnion W).card := (Finset.card_biUnion hdisj).symm
      _ ≤ N := Finset.card_le_card (Finset.biUnion_subset.2 fun l _ => Finset.filter_subset _ _)
  obtain ⟨l, hl, hlB⟩ : ∃ l ∈ Finset.range q, q * (Bad l).card ≤ N := by
    apply Finset.exists_le_of_sum_le (Finset.nonempty_range_iff.2 (by omega))
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_range, smul_eq_mul]
    exact Nat.mul_le_mul_left _ hsum
  have hlq : l < q := Finset.mem_range.1 hl
  refine ⟨l, hlq, toSched (filterSched (levelPart I.T r (lvG Δ Γ l) Γ τ h0 hr hm lvG_pos) O), ?_⟩
  have hNr : N ≤ r * K₀ := njobs_le O hal hcnt
  have hbig' : 5 * K₀ * (Δ * Γ ^ q) ≤ OPT I := by rw [← mul_assoc]; exact hbig
  have hrbig : 4 * (Δ * Γ ^ q) ≤ r := rbig_aux hq hK hopt hNr hbig'
  have hsched : scheduled (toSched (filterSched (levelPart I.T r (lvG Δ Γ l) Γ τ h0 hr hm lvG_pos) O))
      = (njobs O).filter (keep l) := by
    rw [scheduled_toSched, njobs_filterSched]
  have hNB : (scheduled (toSched (filterSched (levelPart I.T r (lvG Δ Γ l) Γ τ h0 hr hm lvG_pos) O))).card
      + (Bad l).card = N := by
    rw [hsched]; exact Finset.card_filter_add_card_filter_not _
  have hlen : (levelPart I.T r (lvG Δ Γ l) Γ τ h0 hr hm lvG_pos).len * lvG Δ Γ l ≤ r + lvG Δ Γ l - 1 := by
    rw [levelPart_len]; unfold lvLen; exact Nat.div_mul_le_self _ _
  have hns := levelPart_numSuper (Γ := Γ) (h0 := h0) (hr := hr) (hm := hm) (lvG_pos (Δ := Δ) (Γ := Γ) (l := l))
  have hbc := fun c => block_count hp (lvG_pos (Δ := Δ) (Γ := Γ) (l := l)) (K₀ := K₀) (Γ := Γ) (h0 := h0) (hr := hr) (hm := hm) O
    (filterSched (levelPart I.T r (lvG Δ Γ l) Γ τ h0 hr hm lvG_pos) O)
    (fun j i t ht => (filterSched_some ht).1) hal hcnt c
  have hfeas := feasible_toSched (filterSched_feasible (P := levelPart I.T r (lvG Δ Γ l) Γ τ h0 hr hm lvG_pos) hF)
  have hg : lvG Δ Γ l = 2 * Δ * Γ ^ l := lvG_eq hΔ hΓ1
  clear hsched
  clear_value keep Bad W
  generalize levelPart I.T r (lvG Δ Γ l) Γ τ h0 hr hm lvG_pos = P at *
  generalize hN'def : (scheduled (toSched (filterSched P O))).card = N' at *
  generalize lvG Δ Γ l = g at *
  have hGq : Γ ^ (l + 1) ≤ Γ ^ q := Nat.pow_le_pow_right hΓ0 hlq
  have hgΓ : g * Γ ≤ 2 * (Δ * Γ ^ q) := by
    calc g * Γ = 2 * (Δ * Γ ^ (l + 1)) := by rw [hg, pow_succ]; ring
      _ ≤ 2 * (Δ * Γ ^ q) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hGq)
  have hgg : g ≤ g * Γ := Nat.le_mul_of_pos_right _ hΓ0
  have hg1 : 1 ≤ g := by rw [hg]; have := Nat.one_le_pow l Γ hΓ0; nlinarith
  have h2Δ : 2 * Δ ≤ g := by rw [hg]; have := Nat.one_le_pow l Γ hΓ0; nlinarith
  have hgl : g * P.len ≤ 2 * r := by rw [mul_comm]; omega
  have hΔlen : Δ * P.len ≤ r := by
    have h1 : 2 * Δ * P.len ≤ g * P.len := Nat.mul_le_mul_right _ h2Δ
    have h2 : 2 * (Δ * P.len) ≤ 2 * r := by rw [← mul_assoc]; omega
    omega
  have hnsΓ : P.numSuper * Γ ≤ P.len + Γ := by
    have := Nat.div_mul_le_self P.len Γ
    calc P.numSuper * Γ ≤ (P.len / Γ + 1) * Γ := Nat.mul_le_mul_right _ hns
      _ = P.len / Γ * Γ + Γ := by ring
      _ ≤ P.len + Γ := by omega
  have hA : g * P.numSuper * Γ ≤ 2 * r := by
    calc g * P.numSuper * Γ = g * (P.numSuper * Γ) := by ring
      _ ≤ g * (P.len + Γ) := Nat.mul_le_mul_left _ hnsΓ
      _ = P.len * g + g * Γ := by ring
      _ ≤ 2 * r := by omega
  have h2N' : N ≤ 2 * N' := by
    have : 2 * (Bad l).card ≤ q * (Bad l).card := Nat.mul_le_mul_right _ (by omega)
    omega
  have hmrq : I.m * r * q ≤ N' := by
    have : 2 * (I.m * r * q) = 2 * I.m * r * q := by ring
    omega
  refine ⟨hfeas, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j i S hS
    obtain ⟨t, ht, rfl⟩ := toSched_eq_some hS
    obtain ⟨_, k, hk1, hk2, _⟩ := filterSched_some ht
    refine ⟨k, Nat.cast_le.mpr hk1, ?_⟩
    rw [← Nat.cast_add]; exact Nat.cast_le.mpr hk2
  · rw [hN'def]
    exact thr_aux hq hopt hNB hlB
  · intro j i S hS
    obtain ⟨t, ht, rfl⟩ := toSched_eq_some hS
    obtain ⟨_, k, hk1, hk2, hel⟩ := filterSched_some ht
    refine ⟨k, ⟨Nat.cast_le.mpr hk1, ?_⟩, hel⟩
    rw [← Nat.cast_add]; exact Nat.cast_le.mpr hk2
  · intro c
    calc _ ≤ g * K₀ := hbc c
      _ = _ := by rw [hg]
  · rw [hN'def]
    unfold eta
    rw [div_div_eq_mul_div, div_one]
    have : I.m * Δ * P.len * q ≤ N' := by
      calc I.m * Δ * P.len * q = I.m * (Δ * P.len) * q := by ring
        _ ≤ I.m * r * q := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hΔlen)
        _ ≤ N' := hmrq
    exact_mod_cast this
  · rw [hN'def]
    unfold eta
    rw [one_div_pow, div_div_eq_mul_div, div_one]
    have : 2 * Δ * Γ ^ l * K₀ * P.numSuper * q ^ 8 ≤ N' := by
      have e2 : 2 * (2 * Δ * Γ ^ l * K₀ * P.numSuper * q ^ 8) = q * (g * P.numSuper * Γ) := by
        rw [hg, ← hΓdef]; ring
      have h3 : q * (g * P.numSuper * Γ) ≤ q * (2 * r) := Nat.mul_le_mul_left _ hA
      have h4 : q * r ≤ I.m * r * q := by
        calc q * r = 1 * r * q := by ring
          _ ≤ I.m * r * q := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hm1)
      have e3 : q * (2 * r) = 2 * (q * r) := by ring
      omega
    exact_mod_cast this
end MRG
end CoordBoundaries.Throughput
end


