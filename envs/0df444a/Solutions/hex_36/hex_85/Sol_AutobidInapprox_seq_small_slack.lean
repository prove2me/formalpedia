-- Prove2me | solution 1 for AutobidInapprox.seq_small_slack
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:04:37.012162+00:00
-- url     : https://prove2.me/submissions/dec877d8-7c19-4c09-9676-c9e5c1db82ff

import Mathlib
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence
import Theorems.hex_ea.hex_9e.Thm_AutobidInapprox_seq_optima_attained

noncomputable section
open Classical
open AutobidInapprox

namespace SSL

variable {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (T : ℕ)

abbrev J (T : ℕ) := ↥(Finset.Icc 1 T)

abbrev Z (N S : Type) (T : ℕ) := (J T → N → ℝ) × (J T → N → S → ℝ)

theorem continuous_fold_max (j : S) (s : Finset N) :
    Continuous (fun m : N → ℝ => s.fold max 0 (fun i' => m i' * I.val i' j)) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.fold_insert ha]
    exact ((continuous_apply a).mul continuous_const).max ih

theorem continuous_ho (i : N) (j : S) : Continuous (fun m : N → ℝ => I.highestOther m i j) := by
  unfold Instance.highestOther Instance.bid
  exact continuous_fold_max I j _

/-- Extend a finite sequence to all rounds. -/
def Lm (z : Z N S T) : ℕ → N → ℝ := fun t i => if h : t ∈ Finset.Icc 1 T then z.1 ⟨t, h⟩ i else 1
def Lx (z : Z N S T) : ℕ → N → S → ℝ :=
  fun t i j => if h : t ∈ Finset.Icc 1 T then z.2 ⟨t, h⟩ i j else 0

/-- Restrict a sequence to the rounds `1, …, T`. -/
def res (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) : Z N S T :=
  (fun t i => m t.1 i, fun t i j => x t.1 i j)

theorem sum_lift (z : Z N S T) (F : (N → ℝ) → (N → S → ℝ) → ℝ) :
    ∑ t ∈ Finset.Icc 1 T, F (Lm T z t) (Lx T z t) = ∑ t : J T, F (z.1 t) (z.2 t) := by
  rw [← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun t _ => ?_
  have h1 : Lm T z t = z.1 t := by funext i; simp [Lm, t.2]
  have h2 : Lx T z t = z.2 t := by funext i j; simp [Lx, t.2]
  rw [h1, h2]

theorem sum_res (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (F : (N → ℝ) → (N → S → ℝ) → ℝ) :
    ∑ t ∈ Finset.Icc 1 T, F (m t) (x t) = ∑ t : J T, F ((res T m x).1 t) ((res T m x).2 t) :=
  (Finset.sum_coe_sort (Finset.Icc 1 T) (fun t => F (m t) (x t))).symm

def revZ (z : Z N S T) : ℝ :=
  (1 / (T : ℝ)) * ∑ t : J T, ∑ i, ∑ j, z.2 t i j * I.highestOther (z.1 t) i j

def welZ (z : Z N S T) : ℝ :=
  (1 / (T : ℝ)) * ∑ t : J T, ∑ i, ∑ j, z.2 t i j * I.val i j

theorem rev_res (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) :
    I.seqRevenue T m x = revZ I T (res T m x) := by
  unfold Instance.seqRevenue revZ
  congr 1
  exact sum_res T m x (fun mm xx => ∑ i, ∑ j, xx i j * I.highestOther mm i j)

theorem wel_res (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) :
    I.seqWelfare T x = welZ I T (res T m x) := by
  unfold Instance.seqWelfare welZ
  congr 1
  exact sum_res T m x (fun _ xx => ∑ i, ∑ j, xx i j * I.val i j)

theorem rev_lift (z : Z N S T) : I.seqRevenue T (Lm T z) (Lx T z) = revZ I T z := by
  unfold Instance.seqRevenue revZ
  congr 1
  exact sum_lift T z (fun mm xx => ∑ i, ∑ j, xx i j * I.highestOther mm i j)

theorem wel_lift (z : Z N S T) : I.seqWelfare T (Lx T z) = welZ I T z := by
  unfold Instance.seqWelfare welZ
  congr 1
  exact sum_lift T z (fun _ xx => ∑ i, ∑ j, xx i j * I.val i j)

theorem isClosed_imp_pos {X : Type} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f)
    {P : X → Prop} (hP : IsClosed {z | P z}) : IsClosed {z | 0 < f z → P z} := by
  have : {z | 0 < f z → P z} = {z | f z ≤ 0} ∪ {z | P z} := by
    ext z; simp only [Set.mem_setOf_eq, Set.mem_union]
    constructor
    · intro h; by_cases h0 : 0 < f z
      · exact Or.inr (h h0)
      · exact Or.inl (not_lt.1 h0)
    · rintro (h | h) h0
      · linarith
      · exact h
  rw [this]; exact (isClosed_le hf continuous_const).union hP

theorem cont_ho_Z (t : J T) (i : N) (j : S) :
    Continuous fun z : Z N S T => I.highestOther (z.1 t) i j :=
  (continuous_ho I i j).comp (by fun_prop)

theorem continuous_revZ : Continuous (revZ I T : Z N S T → ℝ) := by
  unfold revZ
  have := cont_ho_Z I T
  fun_prop

theorem continuous_welZ : Continuous (welZ I T : Z N S T → ℝ) := by
  unfold welZ
  fun_prop


/-- Items 1-3 of Definition 4.1 in the finite-dimensional space. -/
def K : Set (Z N S T) :=
  {z | (∀ t i, 1 ≤ z.1 t i ∧ z.1 t i ≤ I.M) ∧ (∀ t i j, 0 ≤ z.2 t i j ∧ z.2 t i j ≤ 1) ∧
    (∀ t i j, 0 < z.2 t i j → ∀ i', z.1 t i' * I.val i' j ≤ z.1 t i * I.val i j) ∧
    (∀ t j, ∑ i, z.2 t i j = 1)}

def A (i : N) (z : Z N S T) : ℝ := (1 / (T : ℝ)) * ∑ t : J T, ∑ j, z.2 t i j * I.val i j
def B (i : N) (z : Z N S T) : ℝ :=
  (1 / (T : ℝ)) * ∑ t : J T, ∑ j, z.2 t i j * I.highestOther (z.1 t) i j

/-- Total RoS violation. -/
def g (z : Z N S T) : ℝ := ∑ i, max 0 (B I T i z - A I T i z)

theorem continuous_g : Continuous (g I T : Z N S T → ℝ) := by
  unfold g B A
  have := cont_ho_Z I T
  fun_prop

theorem isClosed_K : IsClosed (K I T) := by
  have cm : ∀ t i, Continuous fun z : Z N S T => z.1 t i := fun t i => by fun_prop
  have cx : ∀ t i j, Continuous fun z : Z N S T => z.2 t i j := fun t i j => by fun_prop
  unfold K
  simp only [Set.setOf_and, Set.setOf_forall]
  refine IsClosed.inter (isClosed_iInter fun t => isClosed_iInter fun i => ?_) (IsClosed.inter
    (isClosed_iInter fun t => isClosed_iInter fun i => isClosed_iInter fun j => ?_) (IsClosed.inter
    (isClosed_iInter fun t => isClosed_iInter fun i => isClosed_iInter fun j => ?_)
    (isClosed_iInter fun t => isClosed_iInter fun j => ?_)))
  · exact (isClosed_le continuous_const (cm t i)).inter (isClosed_le (cm t i) continuous_const)
  · exact (isClosed_le continuous_const (cx t i j)).inter (isClosed_le (cx t i j) continuous_const)
  · apply isClosed_imp_pos (cx t i j)
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun i' => isClosed_le (by fun_prop) (by fun_prop)
  · exact isClosed_eq (by fun_prop) continuous_const

theorem isCompact_K : IsCompact (K I T) := by
  have hc : IsCompact ((Set.univ.pi fun _ : J T => Set.univ.pi fun _ : N => Set.Icc (1 : ℝ) I.M) ×ˢ
      (Set.univ.pi fun _ : J T => Set.univ.pi fun _ : N =>
        Set.univ.pi fun _ : S => Set.Icc (0 : ℝ) 1)) :=
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).prod
      (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
        isCompact_Icc)
  refine hc.of_isClosed_subset (isClosed_K I T) ?_
  rintro ⟨m, x⟩ ⟨hm, hx, _⟩
  exact ⟨fun t _ i _ => hm t i, fun t _ i _ j _ => hx t i j⟩

theorem res_mem (β : ℝ) (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ)
    (h : I.IsSecondPriceSeq T β m x) :
    res T m x ∈ K I T ∧ ∀ i, B I T i (res T m x) - A I T i (res T m x) ≤ β := by
  obtain ⟨_, hA, hR⟩ := h
  refine ⟨⟨fun t i => (hA t.1 t.2).1 i, fun t i j => (hA t.1 t.2).2.1 i j,
    fun t i j hp => (hA t.1 t.2).2.2.1 i j hp, fun t j => (hA t.1 t.2).2.2.2 j⟩, fun i => ?_⟩
  have h1 := sum_res T m x (fun _ xx => ∑ j, xx i j * I.val i j)
  have h2 := sum_res T m x (fun mm xx => ∑ j, xx i j * I.highestOther mm i j)
  have := hR i
  rw [h1, h2] at this
  unfold A B
  linarith

theorem lift_mem (hT : 1 ≤ T) (z : Z N S T) (hz : z ∈ K I T) (hg : g I T z ≤ 0) :
    I.IsSecondPriceSeq T 0 (Lm T z) (Lx T z) := by
  obtain ⟨h1, h2, h3, h4⟩ := hz
  have hterm : ∀ i, B I T i z - A I T i z ≤ 0 := by
    intro i
    have hnn : ∀ k ∈ Finset.univ, 0 ≤ max 0 (B I T k z - A I T k z) := fun k _ => le_max_left _ _
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1
      (le_antisymm hg (Finset.sum_nonneg hnn)) i (Finset.mem_univ _)
    have := le_max_right 0 (B I T i z - A I T i z)
    linarith
  refine ⟨hT, fun t ht => ?_, fun i => ?_⟩
  · have em : Lm T z t = z.1 ⟨t, ht⟩ := by funext i; simp [Lm, ht]
    have ex : Lx T z t = z.2 ⟨t, ht⟩ := by funext i j; simp [Lx, ht]
    rw [em, ex]
    exact ⟨h1 _, h2 _, fun i j hp => h3 _ i j hp, h4 _⟩
  · have e1 := sum_lift T z (fun _ xx => ∑ j, xx i j * I.val i j)
    have e2 := sum_lift T z (fun mm xx => ∑ j, xx i j * I.highestOther mm i j)
    rw [e1, e2]
    have := hterm i
    unfold A B at this
    linarith

/-- The compactness gap lemma. -/
theorem gap {X : Type} [TopologicalSpace X] {Kx : Set X} (hK : IsCompact Kx) {G F : X → ℝ}
    (hG : Continuous G) (hF : Continuous F) (c ε : ℝ) (hε : 0 < ε)
    (h0 : ∀ z ∈ Kx, G z ≤ 0 → F z ≤ c) :
    ∃ δ, 0 < δ ∧ ∀ z ∈ Kx, G z < δ → F z < c + ε := by
  set C := Kx ∩ {z | c + ε ≤ F z}
  have hC : IsCompact C := hK.inter_right (isClosed_le continuous_const hF)
  rcases C.eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun z hz _ => ?_⟩
    by_contra hcon
    have : z ∈ C := ⟨hz, not_lt.1 hcon⟩
    rw [he] at this; exact this
  · obtain ⟨w, hw, hmin⟩ := hC.exists_isMinOn hne hG.continuousOn
    have hpos : 0 < G w := by
      by_contra hcon
      have := h0 w hw.1 (not_lt.1 hcon)
      have := hw.2
      simp only [Set.mem_setOf_eq] at this
      linarith
    refine ⟨G w, hpos, fun z hz hlt => ?_⟩
    by_contra hcon
    have hzC : z ∈ C := ⟨hz, not_lt.1 hcon⟩
    have := isMinOn_iff.1 hmin z hzC
    linarith

theorem g_le (β : ℝ) (z : Z N S T) (h : ∀ i, B I T i z - A I T i z ≤ β) :
    g I T z ≤ (Fintype.card N : ℝ) * max 0 β := by
  unfold g
  calc ∑ i, max 0 (B I T i z - A I T i z) ≤ ∑ _i : N, max 0 β :=
        Finset.sum_le_sum fun i _ => max_le_max le_rfl (h i)
    _ = (Fintype.card N : ℝ) * max 0 β := by simp

end SSL

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N] (I : Instance N S)
    (hV : I.Valid) (hNR : I.NoReserve) (T : ℕ) (hT : 1 ≤ T) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ β : ℝ, β ≤ δ → ∀ m x, I.IsSecondPriceSeq T β m x →
      (∃ m₀ x₀, I.IsSecondPriceSeq T 0 m₀ x₀ ∧ I.seqRevenue T m x ≤ I.seqRevenue T m₀ x₀ + ε) ∧
      (∃ m₀ x₀, I.IsSecondPriceSeq T 0 m₀ x₀ ∧ I.seqWelfare T x ≤ I.seqWelfare T x₀ + ε) := by
  obtain ⟨m₁, x₁, h₁, hmax₁⟩ := (seq_optima_attained I hV hNR T hT 0 le_rfl).1
  obtain ⟨m₂, x₂, h₂, hmax₂⟩ := (seq_optima_attained I hV hNR T hT 0 le_rfl).2.2.1
  obtain ⟨δ₁, hδ₁, hgap₁⟩ := SSL.gap (SSL.isCompact_K I T) (SSL.continuous_g I T)
    (SSL.continuous_revZ I T) (I.seqRevenue T m₁ x₁) ε hε (fun z hz hg => by
      rw [← SSL.rev_lift]; exact hmax₁ _ _ (SSL.lift_mem I T hT z hz hg))
  obtain ⟨δ₂, hδ₂, hgap₂⟩ := SSL.gap (SSL.isCompact_K I T) (SSL.continuous_g I T)
    (SSL.continuous_welZ I T) (I.seqWelfare T x₂) ε hε (fun z hz hg => by
      rw [← SSL.wel_lift I T z]; exact hmax₂ _ _ (SSL.lift_mem I T hT z hz hg))
  set n : ℝ := (Fintype.card N : ℝ)
  have hn : 0 ≤ n := by positivity
  refine ⟨min δ₁ δ₂ / (n + 1), by positivity, fun β hβ m x h => ?_⟩
  obtain ⟨hK, hB⟩ := SSL.res_mem I T β m x h
  have hgle := SSL.g_le I T β _ hB
  have hgδ : SSL.g I T (SSL.res T m x) < min δ₁ δ₂ := by
    have hm0 : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
    have h1 : max 0 β ≤ min δ₁ δ₂ / (n + 1) := max_le (by positivity) hβ
    have h2 : n * max 0 β ≤ n * (min δ₁ δ₂ / (n + 1)) := mul_le_mul_of_nonneg_left h1 hn
    have h3 : n * (min δ₁ δ₂ / (n + 1)) < min δ₁ δ₂ := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  refine ⟨⟨m₁, x₁, h₁, ?_⟩, ⟨m₂, x₂, h₂, ?_⟩⟩
  · rw [SSL.rev_res I T m x]
    exact (hgap₁ _ hK (hgδ.trans_le (min_le_left _ _))).le
  · rw [SSL.wel_res I T m x]
    exact (hgap₂ _ hK (hgδ.trans_le (min_le_right _ _))).le
