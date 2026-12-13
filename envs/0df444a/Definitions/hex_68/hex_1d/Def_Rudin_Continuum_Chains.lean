-- Prove2me | Definitions.hex_68.hex_1d.Def_Rudin_Continuum_Chains
-- name    : Rudin_Continuum_Chains
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:13:24.944473+00:00
-- url     : https://prove2.me/theorems/681d8484-ff8d-563a-9c7a-092e61ec8e5b
-- title:
--   Standard strips, embeddings and the step map
-- statement:
--   Defines the rectangle $[0, L] \times [0, 1]$ and its interior (`rect`, `orect`), the standard links $[i, i+1] \times [0, 1]$ and their interiors (`slink`, `olink`), embeddings of the strip that are open on its interior (`Emb`), the chain they define (`toChain`), the affine maps $(x, y) \mapsto ((u_0 + x)/N, (1 + y)/N)$ (`amap`, `amapHomeo`), the step map that folds at $x = k$ and then rescales (`stepMap`), and the data and explicit form of one step $\Gamma_n \mapsto \Gamma_{n+1}$ (`StepData`, `IsStep`).
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Chains.lean

import Mathlib
import Definitions.hex_3d.hex_5b.Def_Rudin_Continuum_Defs
import Definitions.hex_16.hex_7e.Def_Rudin_Continuum_Fold

open Set Metric Topology Real

namespace Erdos910.Rudin

noncomputable section

namespace Chains

/-- The rectangle `[0, L] × [0, 1]`. -/
def rect (L : ℕ) : Set (ℝ × ℝ) := Icc 0 (L : ℝ) ×ˢ Icc 0 1

/-- The open rectangle `(0, L) × (0, 1)`. -/
def orect (L : ℕ) : Set (ℝ × ℝ) := Ioo 0 (L : ℝ) ×ˢ Ioo 0 1

/-- The `i`-th standard link `[i, i + 1] × [0, 1]`. -/
def slink (i : ℕ) : Set (ℝ × ℝ) := Icc (i : ℝ) (i + 1) ×ˢ Icc 0 1

/-- The interior `(i, i + 1) × (0, 1)` of the `i`-th standard link. -/
def olink (i : ℕ) : Set (ℝ × ℝ) := Ioo (i : ℝ) (i + 1) ×ˢ Ioo 0 1

theorem slink_subset_rect {i L : ℕ} (h : i < L) : slink i ⊆ rect L := by
  have : (i : ℝ) + 1 ≤ L := by exact_mod_cast h
  rintro ⟨x, y⟩ ⟨⟨h1, h2⟩, hy⟩
  exact ⟨⟨le_trans (Nat.cast_nonneg i) h1, h2.trans this⟩, hy⟩

theorem olink_subset_slink (i : ℕ) : olink i ⊆ slink i :=
  prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self

theorem orect_subset_rect (L : ℕ) : orect L ⊆ rect L :=
  prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self

theorem olink_subset_orect {i L : ℕ} (h : i < L) : olink i ⊆ orect L := by
  have : (i : ℝ) + 1 ≤ L := by exact_mod_cast h
  rintro ⟨x, y⟩ ⟨⟨h1, h2⟩, hy⟩
  exact ⟨⟨lt_of_le_of_lt (Nat.cast_nonneg i) h1, h2.trans_le this⟩, hy⟩

theorem isOpen_olink (i : ℕ) : IsOpen (olink i) := isOpen_Ioo.prod isOpen_Ioo

theorem isOpen_orect (L : ℕ) : IsOpen (orect L) := isOpen_Ioo.prod isOpen_Ioo

theorem isCompact_slink (i : ℕ) : IsCompact (slink i) := isCompact_Icc.prod isCompact_Icc

theorem isCompact_rect (L : ℕ) : IsCompact (rect L) := isCompact_Icc.prod isCompact_Icc

theorem slink_nonempty (i : ℕ) : (slink i).Nonempty :=
  ⟨((i : ℝ), 0), ⟨le_rfl, by linarith⟩, ⟨le_rfl, zero_le_one⟩⟩

theorem rect_subset_iUnion {L : ℕ} (hL : 1 ≤ L) : rect L ⊆ ⋃ i, ⋃ _ : i < L, slink i := by
  rintro ⟨x, y⟩ ⟨⟨hx0, hxL⟩, hy⟩
  refine mem_iUnion₂.2 ⟨min ⌊x⌋₊ (L - 1), by omega, ⟨?_, ?_⟩, hy⟩
  · calc ((min ⌊x⌋₊ (L - 1) : ℕ) : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast min_le_left _ _
      _ ≤ x := Nat.floor_le hx0
  · rcases le_total ⌊x⌋₊ (L - 1) with h | h
    · rw [min_eq_left h]; exact (Nat.lt_floor_add_one x).le
    · rw [min_eq_right h, Nat.cast_sub hL]; simp only [Nat.cast_one, sub_add_cancel]; exact hxL

theorem slink_inter_nonempty_iff (i j : ℕ) :
    (slink i ∩ slink j).Nonempty ↔ i ≤ j + 1 ∧ j ≤ i + 1 := by
  constructor
  · rintro ⟨p, ⟨⟨a1, a2⟩, _⟩, ⟨⟨b1, b2⟩, _⟩⟩
    constructor
    · have : (i : ℝ) ≤ j + 1 := a1.trans b2
      exact_mod_cast this
    · have : (j : ℝ) ≤ i + 1 := b1.trans a2
      exact_mod_cast this
  · rintro ⟨h1, h2⟩
    have h1' : (i : ℝ) ≤ j + 1 := by exact_mod_cast h1
    have h2' : (j : ℝ) ≤ i + 1 := by exact_mod_cast h2
    refine ⟨(max (i : ℝ) j, 0), ⟨⟨le_max_left _ _, ?_⟩, ⟨le_rfl, zero_le_one⟩⟩,
      ⟨⟨le_max_right _ _, ?_⟩, ⟨le_rfl, zero_le_one⟩⟩⟩
    · exact max_le (by linarith) h2'
    · exact max_le h1' (by linarith)

theorem slink_inter_succ (m : ℕ) : slink m ∩ slink (m + 1) = {((m : ℝ) + 1)} ×ˢ Icc 0 1 := by
  ext ⟨x, y⟩
  simp only [slink, mem_inter_iff, mem_prod, mem_Icc, mem_singleton_iff, Nat.cast_add,
    Nat.cast_one]
  constructor
  · rintro ⟨⟨⟨_, h2⟩, hy⟩, ⟨⟨h3, _⟩, _⟩⟩
    exact ⟨le_antisymm h2 h3, hy⟩
  · rintro ⟨rfl, hy⟩
    exact ⟨⟨⟨by linarith, le_rfl⟩, hy⟩, ⟨⟨le_rfl, by linarith⟩, hy⟩⟩

/-- `φ` embeds the standard rectangle of length `L` and is open on its interior. -/
structure Emb {E : Type} [TopologicalSpace E] (L : ℕ) (φ : ℝ × ℝ → E) : Prop where
  cont : ContinuousOn φ (rect L)
  inj : InjOn φ (rect L)
  isOpen : ∀ U ⊆ orect L, IsOpen U → IsOpen (φ '' U)

variable {E : Type} [MetricSpace E]

/-- The chain of 2-cells `φ ([i, i + 1] × [0, 1])`, `i < L`. -/
def toChain (L : ℕ) (φ : ℝ × ℝ → E) (h : Emb L φ) : Chain E where
  len := L
  link i := φ '' slink i
  isTwoCell i hi := by
    have hmem : ∀ st : unitInterval × unitInterval,
        (((i : ℝ) + st.1, (st.2 : ℝ)) : ℝ × ℝ) ∈ slink i := fun st =>
      ⟨⟨by linarith [st.1.2.1], by linarith [st.1.2.2]⟩, st.2.2⟩
    refine ⟨fun st => φ ((i : ℝ) + st.1, st.2), ?_, ?_, ?_⟩
    · exact h.cont.comp_continuous (by fun_prop) (fun st => slink_subset_rect hi (hmem st))
    · intro s t hst
      have := h.inj (slink_subset_rect hi (hmem s)) (slink_subset_rect hi (hmem t)) hst
      simp only [Prod.mk.injEq, add_right_inj] at this
      exact Prod.ext (Subtype.ext this.1) (Subtype.ext this.2)
    · ext p
      constructor
      · rintro ⟨st, rfl⟩
        exact ⟨_, hmem st, rfl⟩
      · rintro ⟨⟨x, y⟩, ⟨⟨h1, h2⟩, hy⟩, rfl⟩
        refine ⟨(⟨x - i, by constructor <;> linarith⟩, ⟨y, hy⟩), ?_⟩
        simp
  inter_nonempty_iff i hi j hj := by
    rw [← h.inj.image_inter (slink_subset_rect hi) (slink_subset_rect hj), image_nonempty,
      slink_inter_nonempty_iff]
  isArc_inter m hm := by
    have hm' : m < L := by omega
    rw [← h.inj.image_inter (slink_subset_rect hm') (slink_subset_rect hm), slink_inter_succ]
    have hmem : ∀ t : unitInterval, ((((m : ℝ) + 1), (t : ℝ)) : ℝ × ℝ) ∈ slink (m + 1) :=
      fun t => ⟨⟨by push_cast; exact le_rfl, by push_cast; linarith⟩, t.2⟩
    refine ⟨fun t => φ ((m : ℝ) + 1, t), ?_, ?_, ?_⟩
    · exact h.cont.comp_continuous (by fun_prop) (fun t => slink_subset_rect hm (hmem t))
    · intro s t hst
      have := h.inj (slink_subset_rect hm (hmem s)) (slink_subset_rect hm (hmem t)) hst
      simp only [Prod.mk.injEq, true_and] at this
      exact Subtype.ext this
    · ext p
      constructor
      · rintro ⟨t, rfl⟩
        exact ⟨_, ⟨mem_singleton _, t.2⟩, rfl⟩
      · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
        rw [mem_singleton_iff] at hx
        subst hx
        exact ⟨⟨y, hy⟩, rfl⟩

@[simp] theorem toChain_len (L : ℕ) (φ : ℝ × ℝ → E) (h : Emb L φ) : (toChain L φ h).len = L := rfl

@[simp] theorem toChain_link (L : ℕ) (φ : ℝ × ℝ → E) (h : Emb L φ) (i : ℕ) :
    (toChain L φ h).link i = φ '' slink i := rfl

theorem star_toChain {L : ℕ} {φ : ℝ × ℝ → E} (h : Emb L φ) (hL : 1 ≤ L) :
    (toChain L φ h).star = φ '' rect L := by
  apply Subset.antisymm
  · refine iUnion₂_subset fun i hi => image_mono (slink_subset_rect hi)
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨i, hi, hpi⟩ := mem_iUnion₂.1 (rect_subset_iUnion hL hp)
    exact mem_iUnion₂.2 ⟨i, hi, mem_image_of_mem φ hpi⟩

theorem Emb.image_subset_interior {L : ℕ} {φ : ℝ × ℝ → E} (h : Emb L φ) {s t : Set (ℝ × ℝ)}
    (hst : s ⊆ t) (ht : t ⊆ orect L) (hto : IsOpen t) : φ '' s ⊆ interior (φ '' t) :=
  (image_mono hst).trans (interior_maximal subset_rfl (h.isOpen t ht hto))

theorem Emb.image_olink_subset_interior {L : ℕ} {φ : ℝ × ℝ → E} (h : Emb L φ) {i : ℕ} (hi : i < L)
    {s : Set (ℝ × ℝ)} (hs : s ⊆ olink i) : φ '' s ⊆ interior (φ '' slink i) :=
  (h.image_subset_interior hs (olink_subset_orect hi) (isOpen_olink i)).trans
    (interior_mono (image_mono (olink_subset_slink i)))

/-- What one step `Γₙ ↦ Γₙ₊₁` needs, in the coordinates of `Γₙ`. Here `M` maps the standard
rectangle of length `L'` into the open rectangle of length `L`. The new chain starts in link `m`,
turns in the last link, where its link `m'` lies, and ends in the first link. -/
structure StepData (L m L' m' : ℕ) (M : ℝ × ℝ → ℝ × ℝ) (η : ℝ) : Prop where
  cont : Continuous M
  inj : InjOn M (rect L')
  isOpen : ∀ U ⊆ orect L', IsOpen U → IsOpen (M '' U)
  sub : ∀ k < L', M '' slink k ⊆ orect L
  refines : ∀ k < L', ∃ j < L, M '' slink k ⊆ slink j
  prop4 : ∀ l, l + 1 ≠ L → ∀ i j, i < j → j < L' → M '' slink i ⊆ slink l →
    M '' slink j ⊆ slink l → (∀ k, i < k → k < j → M '' slink k ⊆ olink l) ∨ (i < m' ∧ m' < j)
  first : M '' slink 0 ⊆ olink m
  mid : M '' slink m' ⊆ olink (L - 1)
  last : M '' slink (L' - 1) ⊆ olink 0
  small : ∀ k < L', ∀ p ∈ slink k, ∀ q ∈ slink k, dist (M p) (M q) ≤ η
  one_le : 1 ≤ m'
  lt : m' + 2 ≤ L'

theorem StepData.mapsTo {L m L' m' : ℕ} {M : ℝ × ℝ → ℝ × ℝ} {η : ℝ}
    (hs : StepData L m L' m' M η) : MapsTo M (rect L') (orect L) := by
  intro p hp
  obtain ⟨k, hk, hpk⟩ := mem_iUnion₂.1 (rect_subset_iUnion (by have := hs.lt; omega) hp)
  exact hs.sub k hk (mem_image_of_mem M hpk)

theorem Emb.comp {L m L' m' : ℕ} {φ : ℝ × ℝ → E} {M : ℝ × ℝ → ℝ × ℝ} {η : ℝ} (h : Emb L φ)
    (hs : StepData L m L' m' M η) : Emb L' (φ ∘ M) where
  cont := h.cont.comp hs.cont.continuousOn
    (fun _ hp => orect_subset_rect L (hs.mapsTo hp))
  inj := h.inj.comp hs.inj (fun _ hp => orect_subset_rect L (hs.mapsTo hp))
  isOpen U hU hUo := by
    rw [image_comp]
    exact h.isOpen _ (fun _ ⟨p, hp, hpe⟩ => hpe ▸ hs.mapsTo (orect_subset_rect L' (hU hp)))
      (hs.isOpen U hU hUo)

/-- The affine map `(x, y) ↦ ((u₀ + x) / N, (1 + y) / N)`. -/
def amap (N u₀ : ℕ) (p : ℝ × ℝ) : ℝ × ℝ := ((u₀ + p.1) / N, (1 + p.2) / N)

/-- The affine map as a homeomorphism. -/
def amapHomeo (N u₀ : ℕ) (hN : 0 < N) : ℝ × ℝ ≃ₜ ℝ × ℝ where
  toFun := amap N u₀
  invFun p := (N * p.1 - u₀, N * p.2 - 1)
  left_inv p := by
    have : (N : ℝ) ≠ 0 := by positivity
    simp only [amap]; ext <;> field_simp <;> ring
  right_inv p := by
    have : (N : ℝ) ≠ 0 := by positivity
    simp only [amap]; ext <;> field_simp <;> ring
  continuous_toFun := by unfold amap; fun_prop
  continuous_invFun := by fun_prop

/-- The step map: fold at `x = k`, then rescale and translate. -/
def stepMap (N u₀ k : ℕ) (p : ℝ × ℝ) : ℝ × ℝ := amap N u₀ (foldFun k 2 p)

section stepMap

variable {N u₀ k : ℕ}

theorem stepMap_of_le {p : ℝ × ℝ} (hp : p.1 ≤ k) :
    stepMap N u₀ k p = ((u₀ + p.1) / N, (1 + p.2) / N) := by
  rw [stepMap, foldFun_of_le hp, amap]

theorem stepMap_of_ge {p : ℝ × ℝ} (hp : (k : ℝ) + 1 ≤ p.1) :
    stepMap N u₀ k p = ((u₀ + 2 * k + 1 - p.1) / N, (5 - p.2) / N) := by
  rw [stepMap, foldFun_of_ge hp, amap]
  ext <;> simp <;> ring

theorem stepMap_fold_pt :
    stepMap N u₀ k ((k : ℝ) + 1 / 2, 1 / 2) = (((u₀ : ℝ) + k + 3 / 2) / N, (3 : ℝ) / N) := by
  rw [stepMap, foldFun_of_mid (by simp) (by linarith), amap]
  have : π * ((k : ℝ) + 1 / 2 - k) = π / 2 := by ring
  simp only [this, sin_pi_div_two, cos_pi_div_two]
  ext <;> simp <;> ring

variable (hN : 0 < N)
include hN

theorem image_lane1 {k' : ℕ} (hk' : k' + 1 ≤ k) :
    stepMap N u₀ k '' slink k' ⊆
      Icc (((u₀ : ℝ) + k') / N) (((u₀ : ℝ) + k' + 1) / N) ×ˢ Icc ((1 : ℝ) / N) ((2 : ℝ) / N) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hk : (k' : ℝ) + 1 ≤ k := by exact_mod_cast hk'
  rintro _ ⟨⟨x, y⟩, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl⟩
  simp only at h1 h2 h3 h4
  rw [stepMap_of_le (by simp only; linarith)]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> apply div_le_div_of_nonneg_right _ hN'.le <;> linarith

theorem image_lane2 {k' : ℕ} (hk' : k + 1 ≤ k') :
    stepMap N u₀ k '' slink k' ⊆
      Icc (((u₀ : ℝ) + 2 * k - k') / N) (((u₀ : ℝ) + 2 * k - k' + 1) / N) ×ˢ
        Icc ((4 : ℝ) / N) ((5 : ℝ) / N) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hk : (k : ℝ) + 1 ≤ k' := by exact_mod_cast hk'
  rintro _ ⟨⟨x, y⟩, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl⟩
  simp only at h1 h2 h3 h4
  rw [stepMap_of_ge (by simp only; linarith)]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> apply div_le_div_of_nonneg_right _ hN'.le <;> linarith

theorem image_fold :
    stepMap N u₀ k '' slink k ⊆
      Icc (((u₀ : ℝ) + k) / N) (((u₀ : ℝ) + k + 2) / N) ×ˢ Icc ((1 : ℝ) / N) ((5 : ℝ) / N) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rintro _ ⟨⟨x, y⟩, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl⟩
  simp only at h1 h2 h3 h4
  rcases h1.lt_or_eq with h1 | h1
  · rw [stepMap, foldFun_of_mid h1 h2, amap]
    simp only
    have hs0 : 0 ≤ sin (π * (x - k)) :=
      sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le (by linarith)) (by nlinarith [pi_pos])
    have hs1 := sin_le_one (π * (x - k))
    have hc0 := neg_one_le_cos (π * (x - k))
    have hc1 := cos_le_one (π * (x - k))
    have hr : 0 ≤ 2 - y := by linarith
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> apply div_le_div_of_nonneg_right _ hN'.le <;> nlinarith
  · rw [stepMap_of_le (by simp only; linarith)]
    simp only
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> apply div_le_div_of_nonneg_right _ hN'.le <;> linarith

end stepMap

theorem box_subset_olink {N : ℝ} (hN : 0 < N) {a b c d : ℝ} {l : ℕ} (h1 : l * N < a)
    (h2 : b < (l + 1) * N) (h3 : 0 < c) (h4 : d < N) :
    Icc (a / N) (b / N) ×ˢ Icc (c / N) (d / N) ⊆ olink l := by
  rintro ⟨x, y⟩ ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact lt_of_lt_of_le ((lt_div_iff₀ hN).2 h1) hx1
  · exact lt_of_le_of_lt hx2 ((div_lt_iff₀ hN).2 h2)
  · exact lt_of_lt_of_le (div_pos h3 hN) hy1
  · exact lt_of_le_of_lt hy2 ((div_lt_iff₀ hN).2 (by linarith))

theorem box_subset_slink {N : ℝ} (hN : 0 < N) {a b c d : ℝ} {l : ℕ} (h1 : l * N ≤ a)
    (h2 : b ≤ (l + 1) * N) (h3 : 0 ≤ c) (h4 : d ≤ N) :
    Icc (a / N) (b / N) ×ˢ Icc (c / N) (d / N) ⊆ slink l := by
  rintro ⟨x, y⟩ ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact le_trans ((le_div_iff₀ hN).2 h1) hx1
  · exact le_trans hx2 ((div_le_iff₀ hN).2 h2)
  · exact le_trans (div_nonneg h3 hN.le) hy1
  · exact le_trans hy2 ((div_le_iff₀ hN).2 (by linarith))

theorem box_subset_orect {N : ℝ} (hN : 0 < N) {a b c d : ℝ} {L : ℕ} (h1 : 0 < a)
    (h2 : b < L * N) (h3 : 0 < c) (h4 : d < N) :
    Icc (a / N) (b / N) ×ˢ Icc (c / N) (d / N) ⊆ orect L := by
  rintro ⟨x, y⟩ ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact lt_of_lt_of_le (div_pos h1 hN) hx1
  · exact lt_of_le_of_lt hx2 ((div_lt_iff₀ hN).2 h2)
  · exact lt_of_lt_of_le (div_pos h3 hN) hy1
  · exact lt_of_le_of_lt hy2 ((div_lt_iff₀ hN).2 (by linarith))

theorem dist_le_of_mem_box {a b c d s : ℝ} (h1 : b - a ≤ s) (h2 : d - c ≤ s) {p q : ℝ × ℝ}
    (hp : p ∈ Icc a b ×ˢ Icc c d) (hq : q ∈ Icc a b ×ˢ Icc c d) : dist p q ≤ s := by
  obtain ⟨⟨hp1, hp2⟩, ⟨hp3, hp4⟩⟩ := hp
  obtain ⟨⟨hq1, hq2⟩, ⟨hq3, hq4⟩⟩ := hq
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  refine max_le ?_ ?_ <;> rw [abs_le] <;> constructor <;> linarith

theorem le_of_mem_slink {N : ℝ} (hN : 0 < N) {a y : ℝ} {l : ℕ} (h : (a / N, y) ∈ slink l) :
    l * N ≤ a ∧ a ≤ (l + 1) * N := by
  obtain ⟨⟨h1, h2⟩, _⟩ := h
  exact ⟨(le_div_iff₀ hN).1 h1, (div_le_iff₀ hN).1 h2⟩

theorem exists_link_of_lt {N L a : ℕ} (hN : 0 < N) (h : a < L * N) :
    ∃ j < L, (j : ℝ) * N ≤ a ∧ (a : ℝ) + 1 ≤ (j + 1) * N := by
  refine ⟨a / N, (Nat.div_lt_iff_lt_mul hN).2 h, ?_, ?_⟩
  · exact_mod_cast Nat.div_mul_le_self a N
  · have := Nat.lt_div_mul_add (a := a) hN
    have : a + 1 ≤ (a / N + 1) * N := by rw [add_mul, one_mul]; omega
    exact_mod_cast this

/-- The explicit form of a step: `M` is the step map with `N ≥ 6` lane squares per link,
starting in link `m` and turning at `k = (L - 1 - m) N`. -/
def IsStep (L m L' m' : ℕ) (M : ℝ × ℝ → ℝ × ℝ) : Prop :=
  ∃ N, 6 ≤ N ∧ M = stepMap N (m * N + 1) ((L - 1 - m) * N) ∧
    L' = m * N + 1 + 2 * ((L - 1 - m) * N) ∧ m' = (L - 1 - m) * N

set_option maxHeartbeats 1000000 in
theorem exists_stepData {L m : ℕ} (hm : 1 ≤ m) (hmL : m + 2 ≤ L) {η : ℝ} (hη : 0 < η) :
    ∃ L' m' M, StepData L m L' m' M η ∧ IsStep L m L' m' M := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (4 / η)
  obtain ⟨N, hNdef⟩ : ∃ N, N = max N₀ 6 := ⟨_, rfl⟩
  have hN6 : 6 ≤ N := hNdef ▸ le_max_right _ _
  have hNpos : 0 < N := by omega
  have hN : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hN6' : (6 : ℝ) ≤ N := by exact_mod_cast hN6
  have hNη : 4 / (N : ℝ) ≤ η := by
    have : (N₀ : ℝ) ≤ N := by exact_mod_cast hNdef ▸ le_max_left N₀ 6
    rw [div_le_iff₀ hN]
    rw [div_lt_iff₀ hη] at hN₀
    nlinarith
  obtain ⟨u₀, hu₀⟩ : ∃ u, u = m * N + 1 := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = (L - 1 - m) * N := ⟨_, rfl⟩
  obtain ⟨L', hL'⟩ : ∃ L', L' = u₀ + 2 * k := ⟨_, rfl⟩
  -- arithmetic facts
  have hsumN : u₀ + k + N = L * N + 1 := by
    have : m + (L - 1 - m) + 1 = L := by omega
    calc u₀ + k + N = (m + (L - 1 - m) + 1) * N + 1 := by rw [hu₀, hk]; ring
      _ = L * N + 1 := by rw [this]
  have hkN : N ≤ k := by
    have : 1 ≤ L - 1 - m := by omega
    calc N = 1 * N := (one_mul N).symm
      _ ≤ (L - 1 - m) * N := Nat.mul_le_mul_right N this
      _ = k := hk.symm
  have hsum : (u₀ : ℝ) + k = L * N - N + 1 := by
    have : ((u₀ + k + N : ℕ) : ℝ) = ((L * N + 1 : ℕ) : ℝ) := by rw [hsumN]
    push_cast at this; linarith
  have hu₀' : (u₀ : ℝ) = m * N + 1 := by rw [hu₀]; push_cast; ring
  have hL'r : (L' : ℝ) = u₀ + 2 * k := by rw [hL']; push_cast; ring
  have hkr : (N : ℝ) ≤ k := by exact_mod_cast hkN
  have hL1 : ((L - 1 : ℕ) : ℝ) = L - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hmN0 : (0 : ℝ) ≤ m * N := by positivity
  have hLN : (3 : ℝ) * N ≤ L * N := by
    have : (3 : ℝ) ≤ L := by exact_mod_cast (show 3 ≤ L by omega)
    nlinarith
  refine ⟨L', k, stepMap N u₀ k, ?_, N, hN6, by rw [hu₀, hk], by rw [hL', hu₀, hk], hk⟩
  -- the boxes
  have lane1 := fun {k'} (h : k' + 1 ≤ k) => image_lane1 (u₀ := u₀) hNpos h
  have lane2 := fun {k'} (h : k + 1 ≤ k') => image_lane2 (u₀ := u₀) hNpos h
  have foldb := image_fold (u₀ := u₀) (k := k) hNpos
  -- the box of each link lies in the open rectangle
  have hsub : ∀ k' < L', stepMap N u₀ k '' slink k' ⊆ orect L := by
    intro k' hk'
    rcases lt_trichotomy k' k with h | rfl | h
    · have : (k' : ℝ) + 1 ≤ k := by exact_mod_cast h
      refine (lane1 h).trans (box_subset_orect hN ?_ ?_ ?_ ?_) <;>
        linarith [Nat.cast_nonneg (α := ℝ) k']
    · refine foldb.trans (box_subset_orect hN ?_ ?_ ?_ ?_) <;>
        linarith
    · have h1 : (k : ℝ) + 1 ≤ k' := by exact_mod_cast h
      have h2 : (k' : ℝ) + 1 ≤ L' := by exact_mod_cast hk'
      refine (lane2 h).trans (box_subset_orect hN ?_ ?_ ?_ ?_) <;> linarith
  -- the image of the new link `k'`, for the two lanes
  have pt₁ : ∀ k', k' + 1 ≤ k → stepMap N u₀ k ((k' : ℝ), 0) = (((u₀ : ℝ) + k') / N, (1 : ℝ) / N) ∧
      stepMap N u₀ k ((k' : ℝ) + 1, 0) = (((u₀ : ℝ) + k' + 1) / N, (1 : ℝ) / N) := by
    intro k' h
    have h' : (k' : ℝ) + 1 ≤ k := by exact_mod_cast h
    rw [stepMap_of_le (by simp only; linarith), stepMap_of_le (by simp only; linarith)]
    constructor <;> ext <;> (simp; try ring)
  have pt₂ : ∀ k', k + 1 ≤ k' → stepMap N u₀ k ((k' : ℝ), 0) = (((u₀ : ℝ) + 2 * k - k' + 1) / N, (5 : ℝ) / N) ∧
      stepMap N u₀ k ((k' : ℝ) + 1, 0) = (((u₀ : ℝ) + 2 * k - k') / N, (5 : ℝ) / N) := by
    intro k' h
    have h' : (k : ℝ) + 1 ≤ k' := by exact_mod_cast h
    rw [stepMap_of_ge (by simp only; linarith), stepMap_of_ge (by simp only; linarith)]
    constructor <;> ext <;> (simp; try ring)
  have mem_left : ∀ k' : ℕ, ((k' : ℝ), (0 : ℝ)) ∈ slink k' :=
    fun k' => ⟨⟨le_rfl, by linarith⟩, ⟨le_rfl, zero_le_one⟩⟩
  have mem_right : ∀ k' : ℕ, ((k' : ℝ) + 1, (0 : ℝ)) ∈ slink k' :=
    fun k' => ⟨⟨by linarith, le_rfl⟩, ⟨le_rfl, zero_le_one⟩⟩
  have hfold_not : ∀ l, l + 1 ≠ L → ¬ stepMap N u₀ k '' slink k ⊆ slink l := by
    intro l hl hsub'
    have hmem : ((k : ℝ) + 1 / 2, (1 / 2 : ℝ)) ∈ slink k :=
      ⟨⟨by linarith, by linarith⟩, ⟨by norm_num, by norm_num⟩⟩
    have := hsub' (mem_image_of_mem _ hmem)
    rw [stepMap_fold_pt] at this
    obtain ⟨h1, h2⟩ := le_of_mem_slink hN this
    have hlL : l < L := by
      have : (l : ℝ) < L := by nlinarith
      exact_mod_cast this
    have hLl : L < l + 2 := by
      have : (L : ℝ) < l + 2 := by nlinarith
      exact_mod_cast this
    omega
  refine
    { cont := (amapHomeo N u₀ hNpos).continuous.comp (continuous_foldFun _ _)
      inj := ?_
      isOpen := ?_
      sub := hsub
      refines := ?_
      prop4 := ?_
      first := ?_
      mid := ?_
      last := ?_
      small := ?_
      one_le := by omega
      lt := by omega }
  · -- injectivity
    have hsrc : rect L' ⊆ (fold (k : ℝ) 2).source := by
      rintro p ⟨_, ⟨_, h⟩⟩
      show p.2 < 2
      linarith
    exact (amapHomeo N u₀ hNpos).injective.injOn.comp ((fold (k : ℝ) 2).injOn.mono hsrc)
      (mapsTo_univ _ _)
  · -- openness
    intro U hU hUo
    have hsrc : U ⊆ (fold (k : ℝ) 2).source := by
      intro p hp
      have := (hU hp).2.2
      show p.2 < 2
      linarith
    have : stepMap N u₀ k '' U = (amapHomeo N u₀ hNpos) '' ((fold (k : ℝ) 2) '' U) := by
      rw [image_image]; rfl
    rw [this]
    exact (amapHomeo N u₀ hNpos).isOpenMap _ ((fold (k : ℝ) 2).isOpen_image_of_subset_source hUo hsrc)
  · -- refinement
    intro k' hk'
    rcases lt_trichotomy k' k with h | rfl | h
    · obtain ⟨j, hj, h1, h2⟩ := exists_link_of_lt (L := L) (a := u₀ + k') hNpos (by omega)
      push_cast at h1 h2
      exact ⟨j, hj, (lane1 h).trans (box_subset_slink hN h1 h2 (by norm_num) (by linarith))⟩
    · refine ⟨L - 1, by omega, foldb.trans (box_subset_slink hN ?_ ?_ ?_ ?_)⟩ <;>
        (try rw [hL1]) <;> linarith
    · obtain ⟨j, hj, h1, h2⟩ := exists_link_of_lt (L := L) (a := u₀ + 2 * k - k') hNpos (by omega)
      rw [Nat.cast_sub (by omega)] at h1 h2
      push_cast at h1 h2
      exact ⟨j, hj, (lane2 h).trans (box_subset_slink hN h1 h2 (by norm_num) (by linarith))⟩
  · -- property (4)
    intro l hl i j hij hj hi hjs
    by_cases hikj : i < k ∧ k < j
    · exact Or.inr hikj
    left
    have hik : i ≠ k := fun h => hfold_not l hl (h ▸ hi)
    have hjk : j ≠ k := fun h => hfold_not l hl (h ▸ hjs)
    have hcase : j < k ∨ k < i := by omega
    intro k' hik' hk'j
    have hik'r : (i : ℝ) + 1 ≤ k' := by exact_mod_cast hik'
    have hk'jr : (k' : ℝ) + 1 ≤ j := by exact_mod_cast hk'j
    rcases hcase with h | h
    · have m1 : (((u₀ : ℝ) + i) / N, (1 : ℝ) / N) ∈ slink l := by
        have := hi (mem_image_of_mem _ (mem_left i)); rwa [(pt₁ i (by omega)).1] at this
      have m2 : (((u₀ : ℝ) + j + 1) / N, (1 : ℝ) / N) ∈ slink l := by
        have := hjs (mem_image_of_mem _ (mem_right j)); rwa [(pt₁ j (by omega)).2] at this
      have hl1 := le_of_mem_slink hN m1
      have hl2 := le_of_mem_slink hN m2
      refine (lane1 (by omega)).trans (box_subset_olink hN ?_ ?_ ?_ ?_) <;>
        linarith [hl1.1, hl2.2]
    · have m1 : (((u₀ : ℝ) + 2 * k - i + 1) / N, (5 : ℝ) / N) ∈ slink l := by
        have := hi (mem_image_of_mem _ (mem_left i)); rwa [(pt₂ i (by omega)).1] at this
      have m2 : (((u₀ : ℝ) + 2 * k - j) / N, (5 : ℝ) / N) ∈ slink l := by
        have := hjs (mem_image_of_mem _ (mem_right j)); rwa [(pt₂ j (by omega)).2] at this
      have hl1 := le_of_mem_slink hN m1
      have hl2 := le_of_mem_slink hN m2
      have hk'' : k + 1 ≤ k' := by omega
      refine (lane2 hk'').trans (box_subset_olink hN ?_ ?_ ?_ ?_) <;>
        linarith [hl2.1, hl1.2]
  · -- the first new link lies in link `m`
    refine (lane1 (by omega)).trans (box_subset_olink hN ?_ ?_ ?_ ?_) <;>
      (try simp only [Nat.cast_zero, add_zero]) <;> linarith
  · -- the turning link lies in the last link
    refine foldb.trans (box_subset_olink hN ?_ ?_ ?_ ?_) <;> (try rw [hL1]) <;> linarith
  · -- the last new link lies in the first link
    have h : k + 1 ≤ L' - 1 := by omega
    have hL'1 : ((L' - 1 : ℕ) : ℝ) = L' - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have e1 : (u₀ : ℝ) + 2 * k - ((L' - 1 : ℕ) : ℝ) = 1 := by rw [hL'1]; linarith
    refine (lane2 h).trans (box_subset_olink hN ?_ ?_ ?_ ?_)
    · rw [e1]; simp
    · rw [e1]; simp only [Nat.cast_zero, zero_add, one_mul]; linarith
    · norm_num
    · linarith
  · -- the new links are small
    intro k' hk' p hp q hq
    have hp' := mem_image_of_mem (stepMap N u₀ k) hp
    have hq' := mem_image_of_mem (stepMap N u₀ k) hq
    refine le_trans ?_ hNη
    rcases lt_trichotomy k' k with h | rfl | h
    · refine dist_le_of_mem_box ?_ ?_ ((lane1 h) hp') ((lane1 h) hq') <;>
        rw [div_sub_div_same] <;> gcongr <;> linarith
    · refine dist_le_of_mem_box ?_ ?_ (foldb hp') (foldb hq') <;>
        rw [div_sub_div_same] <;> gcongr <;> linarith
    · refine dist_le_of_mem_box ?_ ?_ ((lane2 h) hp') ((lane2 h) hq') <;>
        rw [div_sub_div_same] <;> gcongr <;> linarith

end Chains

end

end Erdos910.Rudin


