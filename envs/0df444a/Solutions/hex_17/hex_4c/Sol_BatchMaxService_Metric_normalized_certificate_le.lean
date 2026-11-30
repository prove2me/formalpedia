-- Prove2me | solution 1 for BatchMaxService.Metric.normalized_certificate_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:10:21.378641+00:00
-- url     : https://prove2.me/submissions/93ad9b2c-50ef-4ebd-8af5-cc82a2630c67

import Theorems.hex_5c.hex_ad.Thm_BatchMaxService_Metric_steiner_le_walkLength
import Definitions.hex_9f.hex_45.Def_BatchMaxService_Metric_Certificates
open BatchMaxService.Metric
namespace BMSChargeC
variable {n : ℕ}
def dE : ServiceEvent n := ⟨0, [], ∅⟩
def E (τ : Schedule n) (i : ℕ) : ServiceEvent n := τ.getD i dE
def dG : CertificateGroup := ⟨∅, 0, 0⟩
def G (gs : List CertificateGroup) (k : ℕ) : CertificateGroup := gs.getD k dG
theorem E_mem (τ : Schedule n) {i : ℕ} (h : i < τ.length) : E τ i ∈ τ := by
  unfold E; rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h
theorem sum_map_eq_range {α : Type} (d : α) (g : α → ℝ) :
    ∀ l : List α, (l.map g).sum = ∑ i ∈ Finset.range l.length, g (l.getD i d) := by
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.length_cons, Finset.sum_range_succ']
    simp [add_comm]
theorem walkLength_cons_cons [MetricSpace (Fin n)] (a b : Fin n) (l : List (Fin n)) :
    walkLength (a :: b :: l) = dist a b + walkLength (b :: l) := by
  simp [walkLength]
theorem walkLength_single [MetricSpace (Fin n)] (a : Fin n) : walkLength [a] = 0 := by
  simp [walkLength]
theorem walkLength_nonneg [MetricSpace (Fin n)] (w : List (Fin n)) : 0 ≤ walkLength w := by
  unfold walkLength
  apply List.sum_nonneg
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨uv, -, rfl⟩ := hx
  exact dist_nonneg
theorem walkLength_append_aux [MetricSpace (Fin n)] (y : Fin n) (ys : List (Fin n)) :
    ∀ (a : Fin n) (l : List (Fin n)), walkLength ((a :: l) ++ y :: ys) =
      walkLength (a :: l) + dist ((a :: l).getLast (by simp)) y + walkLength (y :: ys) := by
  intro a l
  induction l generalizing a with
  | nil => simp [walkLength_cons_cons, walkLength_single]
  | cons b l ih =>
    have h1 : walkLength ((a :: b :: l) ++ y :: ys) =
        dist a b + walkLength ((b :: l) ++ y :: ys) := walkLength_cons_cons a b (l ++ y :: ys)
    have h2 : walkLength (a :: b :: l) = dist a b + walkLength (b :: l) := walkLength_cons_cons a b l
    rw [h1, h2, ih b]
    simp only [List.getLast_cons_cons]
    ring
theorem walkLength_append_eq [MetricSpace (Fin n)] (w v : List (Fin n)) (hw : w ≠ [])
    (hv : v ≠ []) (hc : v.head? = w.getLast?) :
    walkLength (w ++ v) = walkLength w + walkLength v := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hw
  obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil hv
  rw [walkLength_append_aux]
  rw [List.getLast?_eq_some_getLast (by simp)] at hc
  simp only [List.head?_cons, Option.some.injEq] at hc
  rw [← hc]; simp
theorem foldl_max_ge (l : List ℝ) : ∀ a : ℝ, a ≤ l.foldl max a ∧ ∀ x ∈ l, x ≤ l.foldl max a := by
  induction l with
  | nil => intro a; simp
  | cons y l ih =>
    intro a
    obtain ⟨h1, h2⟩ := ih (max a y)
    refine ⟨le_trans (le_max_left _ _) h1, ?_⟩
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact le_trans (le_max_right _ _) h1
    · exact h2 x hx
theorem batchDelay_ge (I : RequestInput n) (e : ServiceEvent n) :
    0 ≤ batchDelay I e ∧ ∀ q ∈ e.batch, e.time - I.arrival q ≤ batchDelay I e := by
  unfold batchDelay
  obtain ⟨h1, h2⟩ := foldl_max_ge (e.batch.toList.map fun q => e.time - I.arrival q) 0
  refine ⟨h1, fun q hq => h2 _ ?_⟩
  simp only [List.mem_map, Finset.mem_toList]
  exact ⟨q, hq, rfl⟩
theorem follows_facts :
    ∀ (σ : Schedule n) (s : Fin n) (t : ℝ), follows s t σ →
      (∀ i < σ.length, (E σ i).walk ≠ []) ∧
      (σ ≠ [] → (E σ 0).walk.head? = some s) ∧
      (∀ i, i + 1 < σ.length → (E σ (i + 1)).walk.head? = (E σ i).walk.getLast?) ∧
      (∀ i j, i ≤ j → j < σ.length → t ≤ (E σ i).time ∧ (E σ i).time ≤ (E σ j).time) := by
  intro σ
  induction σ with
  | nil => intro s t _; simp
  | cons e rest ih =>
    intro s t h
    obtain ⟨ht, hh, hr⟩ := h
    have hne : e.walk ≠ [] := by
      intro h0; rw [h0] at hh; simp at hh
    obtain ⟨i1, i2, i3, i4⟩ := ih _ _ hr
    have hE0 : E (e :: rest) 0 = e := rfl
    have hEs : ∀ i, E (e :: rest) (i + 1) = E rest i := fun i => rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero => rw [hE0]; exact hne
      | succ i => rw [hEs]; exact i1 i (by simpa using hi)
    · intro _; rw [hE0]; exact hh
    · intro i hi
      cases i with
      | zero =>
        rw [hE0, hEs]
        have hr0 : rest ≠ [] := by intro h0; subst h0; simp at hi
        rw [i2 hr0]
        obtain ⟨xs, x, hx⟩ := List.eq_nil_or_concat e.walk |>.resolve_left hne
        rw [hx]; simp
      | succ i => rw [hEs, hEs]; exact i3 i (by simpa using hi)
    · intro i j hij hj
      cases i with
      | zero =>
        cases j with
        | zero => rw [hE0]; exact ⟨ht, le_rfl⟩
        | succ j =>
          rw [hE0, hEs]
          have := (i4 0 j (Nat.zero_le _) (by simpa using hj)).1
          exact ⟨ht, le_trans this (i4 0 j (Nat.zero_le _) (by simpa using hj)).2⟩
      | succ i =>
        cases j with
        | zero => omega
        | succ j =>
          rw [hEs, hEs]
          obtain ⟨a1, a2⟩ := i4 i j (by omega) (by simpa using hj)
          refine ⟨?_, a2⟩
          have hle : e.time ≤ (E rest i).time := by
            have := i4 0 i (Nat.zero_le _) (by simp at hj; omega)
            exact le_trans this.1 this.2
          exact le_trans ht hle
def WinOK [MetricSpace (Fin n)] (I : RequestInput n) (first : Bool) (lf : ℝ) (g : CertificateGroup) :
    Prop :=
  lf < g.right ∧ g.requests.Nonempty ∧
  (∀ q ∈ g.requests, (match q with | none => True | some r => r ∈ I.ids)) ∧
  (∀ q ∈ g.requests, (if first then lf ≤ groupArrival I q else lf < groupArrival I q) ∧
    groupArrival I q ≤ g.right) ∧
  0 ≤ g.value ∧ g.value ≤ g.right - lf ∧
  ENNReal.ofReal g.value ≤ SteinerCost (g.requests.image (groupLocation I))
def lftG (gs : List CertificateGroup) (left : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then left else (G gs (k - 1)).right
theorem wc_index [MetricSpace (Fin n)] (I : RequestInput n) :
    ∀ (gs : List CertificateGroup) (first : Bool) (left : ℝ),
      WindowConditions I first left gs → ∀ k < gs.length,
        WinOK I (first && k == 0) (lftG gs left k) (G gs k) := by
  intro gs
  induction gs with
  | nil => intro _ _ _ k hk; simp at hk
  | cons g rest ih =>
    intro first left h k hk
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
    cases k with
    | zero =>
      simp only [beq_self_eq_true, Bool.and_true]
      exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
    | succ k =>
      have := ih false g.right h8 k (by simpa using hk)
      simp only [Bool.false_and] at this
      have hb : (first && (k + 1 == 0)) = false := by simp
      rw [hb]
      have hl : lftG (g :: rest) left (k + 1) = lftG rest g.right k := by
        unfold lftG
        cases k with
        | zero => simp [G]
        | succ j => simp [G]
      rw [hl]
      exact this
theorem foldl_union_mem (q : ℕ) :
    ∀ (l : List (Finset ℕ)) (acc : Finset ℕ),
      q ∈ l.foldl (· ∪ ·) acc ↔ q ∈ acc ∨ ∃ b ∈ l, q ∈ b := by
  intro l
  induction l with
  | nil => intro acc; simp
  | cons b l ih =>
    intro acc
    rw [List.foldl_cons, ih]
    simp only [Finset.mem_union, List.mem_cons]
    constructor
    · rintro ((h | h) | ⟨c, hc, hq⟩)
      · exact Or.inl h
      · exact Or.inr ⟨b, Or.inl rfl, h⟩
      · exact Or.inr ⟨c, Or.inr hc, hq⟩
    · rintro (h | ⟨c, rfl | hc, hq⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr hq)
      · exact Or.inr ⟨c, hc, hq⟩
theorem mem_iff_E (τ : Schedule n) (e : ServiceEvent n) :
    e ∈ τ ↔ ∃ i < τ.length, E τ i = e := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, by unfold E; rw [List.getD_eq_getElem _ _ hi]⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, by unfold E; rw [List.getD_eq_getElem _ _ hi]⟩
theorem mem_iff_G (gs : List CertificateGroup) (g : CertificateGroup) :
    g ∈ gs ↔ ∃ k < gs.length, G gs k = g := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, by unfold G; rw [List.getD_eq_getElem _ _ hi]⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, by unfold G; rw [List.getD_eq_getElem _ _ hi]⟩
theorem E_disjoint (τ : Schedule n)
    (h : τ.Pairwise (fun e f => Disjoint e.batch f.batch)) {i j : ℕ} (hi : i < τ.length)
    (hj : j < τ.length) (hij : i ≠ j) : Disjoint (E τ i).batch (E τ j).batch := by
  rw [List.pairwise_iff_getElem] at h
  unfold E
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact h i j hi hj hlt
  · exact (h j i hj hi hlt).symm
theorem G_disjoint (gs : List CertificateGroup) (h : GroupDisjoint gs) {i j : ℕ}
    (hi : i < gs.length) (hj : j < gs.length) (hij : i ≠ j) :
    Disjoint (G gs i).requests (G gs j).requests := by
  unfold GroupDisjoint at h
  rw [List.pairwise_iff_getElem] at h
  unfold G
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact h i j hi hj hlt
  · exact (h j i hj hi hlt).symm
theorem mem_realGroupIds (gs : List CertificateGroup) (q : ℕ) :
    q ∈ realGroupIds gs ↔ ∃ k < gs.length, some q ∈ (G gs k).requests := by
  unfold realGroupIds
  simp only [List.mem_toFinset, List.mem_flatMap, List.mem_filterMap, Finset.mem_toList, id]
  constructor
  · rintro ⟨g, hg, o, ho, rfl⟩
    obtain ⟨k, hk, rfl⟩ := (mem_iff_G gs g).1 hg
    exact ⟨k, hk, ho⟩
  · rintro ⟨k, hk, hq⟩
    exact ⟨G gs k, (mem_iff_G gs _).2 ⟨k, hk, rfl⟩, some q, hq, rfl⟩
def Setup [MetricSpace (Fin n)] (I : RequestInput n) (gs : List CertificateGroup) (τ : Schedule n) :
    Prop :=
  ValidFamily I gs ∧ realGroupIds gs = I.ids ∧ Feasible I τ ∧ Normalized I τ
section Ctx
variable [MetricSpace (Fin n)] {I : RequestInput n} {gs : List CertificateGroup} {τ : Schedule n}
theorem win (hS : Setup I gs τ) {k : ℕ} (hk : k < gs.length) :
    WinOK I (k == 0) (lftG gs 0 k) (G gs k) := by
  have := wc_index I gs true 0 hS.1.2 k hk
  simpa using this
theorem lft_succ (k : ℕ) : lftG gs 0 (k + 1) = (G gs k).right := by
  simp [lftG]
theorem lft_nonneg (hS : Setup I gs τ) : ∀ k < gs.length, 0 ≤ lftG gs 0 k := by
  intro k
  induction k with
  | zero => intro _; simp [lftG]
  | succ k ih =>
    intro hk
    rw [lft_succ]
    have h1 := (win hS (k := k) (by omega)).1
    linarith [ih (by omega)]
theorem right_lt_succ (hS : Setup I gs τ) {k : ℕ} (hk : k + 1 < gs.length) :
    (G gs k).right < (G gs (k + 1)).right := by
  have := (win hS hk).1
  rwa [lft_succ] at this
theorem right_le_lft (hS : Setup I gs τ) {k k' : ℕ} (hkk : k < k') (hk' : k' < gs.length) :
    (G gs k).right ≤ lftG gs 0 k' := by
  obtain ⟨j, rfl⟩ : ∃ j, k' = k + 1 + j := ⟨k' - (k + 1), by omega⟩
  induction j with
  | zero => rw [lft_succ]
  | succ j ih =>
    have h1 := ih (by omega) (by omega)
    have h2 : k + 1 + (j + 1) = (k + 1 + j) + 1 := by omega
    rw [h2, lft_succ]
    rw [show k + 1 + j = (k + j) + 1 by omega, lft_succ] at h1
    have := right_lt_succ hS (k := k + j) (by omega)
    rw [show k + j + 1 = k + 1 + j by omega] at this
    linarith
theorem arr_le_right (hS : Setup I gs τ) {k : ℕ} (hk : k < gs.length) {x : ℕ}
    (hx : some x ∈ (G gs k).requests) : I.arrival x ≤ (G gs k).right :=
  ((win hS hk).2.2.2.1 _ hx).2
theorem lft_lt_arr (hS : Setup I gs τ) {k : ℕ} (hk : k < gs.length) (hk0 : k ≠ 0) {q : Option ℕ}
    (hx : q ∈ (G gs k).requests) : lftG gs 0 k < groupArrival I q := by
  have := ((win hS hk).2.2.2.1 _ hx).1
  have hb : (k == 0) = false := by simpa using hk0
  rw [hb] at this
  simpa using this
theorem dummy_zero (hS : Setup I gs τ) {k : ℕ} (hk : k < gs.length)
    (h : none ∈ (G gs k).requests) : k = 0 := by
  by_contra hk0
  have h1 := lft_lt_arr hS hk hk0 h
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [lft_succ] at h1
  have h2 := (win hS (k := j) (by omega)).1
  have h3 := lft_nonneg hS j (by omega)
  simp [groupArrival] at h1
  linarith
theorem arr_lt (hS : Setup I gs τ) {k k' : ℕ} (hkk : k < k') (hk' : k' < gs.length) {x y : ℕ}
    (hx : some x ∈ (G gs k).requests) (hy : some y ∈ (G gs k').requests) :
    I.arrival x < I.arrival y := by
  have h1 := arr_le_right hS (by omega) hx
  have h2 := right_le_lft hS hkk hk'
  have h3 := lft_lt_arr hS hk' (by omega) hy
  simp [groupArrival] at h3
  linarith
theorem real_ids (hS : Setup I gs τ) {k : ℕ} (hk : k < gs.length) {x : ℕ}
    (hx : some x ∈ (G gs k).requests) : x ∈ I.ids := by
  have := (win hS hk).2.2.1 _ hx
  simpa using this
noncomputable def grp (gs : List CertificateGroup) (q : ℕ) : ℕ := by
  classical
  exact if h : ∃ k, k < gs.length ∧ some q ∈ (G gs k).requests then Nat.find h else 0
theorem grp_eq (hS : Setup I gs τ) {k : ℕ} (hk : k < gs.length) {q : ℕ}
    (hq : some q ∈ (G gs k).requests) : grp gs q = k := by
  classical
  have hex : ∃ k, k < gs.length ∧ some q ∈ (G gs k).requests := ⟨k, hk, hq⟩
  unfold grp
  rw [dif_pos hex]
  have hs := Nat.find_spec hex
  by_contra hne
  exact Finset.disjoint_left.1 (G_disjoint gs hS.1.1 hs.1 hk hne) hs.2 hq
theorem grp_spec (hS : Setup I gs τ) {q : ℕ} (hq : q ∈ I.ids) :
    grp gs q < gs.length ∧ some q ∈ (G gs (grp gs q)).requests := by
  rw [← hS.2.1, mem_realGroupIds] at hq
  obtain ⟨k, hk, hq⟩ := hq
  rw [grp_eq hS hk hq]
  exact ⟨hk, hq⟩
theorem batch_facts (hS : Setup I gs τ) {i : ℕ} (hi : i < τ.length) {q : ℕ}
    (hq : q ∈ (E τ i).batch) :
    q ∈ I.ids ∧ I.arrival q ≤ (E τ i).time ∧ I.location q ∈ (E τ i).walk :=
  hS.2.2.1.2.1 _ (E_mem τ hi) q hq
theorem exists_event (hS : Setup I gs τ) {q : ℕ} (hq : q ∈ I.ids) :
    ∃ i, i < τ.length ∧ q ∈ (E τ i).batch := by
  have h := hS.2.2.1.2.2.2
  rw [← h, foldl_union_mem] at hq
  rcases hq with hq | ⟨b, hb, hq⟩
  · simp at hq
  · rw [List.mem_map] at hb
    obtain ⟨e, he, rfl⟩ := hb
    obtain ⟨i, hi, rfl⟩ := (mem_iff_E τ e).1 he
    exact ⟨i, hi, hq⟩
noncomputable def ev (τ : Schedule n) (q : ℕ) : ℕ := by
  classical
  exact if h : ∃ i, i < τ.length ∧ q ∈ (E τ i).batch then Nat.find h else 0
theorem ev_eq (hS : Setup I gs τ) {i : ℕ} (hi : i < τ.length) {q : ℕ}
    (hq : q ∈ (E τ i).batch) : ev τ q = i := by
  classical
  have hex : ∃ i, i < τ.length ∧ q ∈ (E τ i).batch := ⟨i, hi, hq⟩
  unfold ev
  rw [dif_pos hex]
  have hs := Nat.find_spec hex
  by_contra hne
  exact Finset.disjoint_left.1 (E_disjoint τ hS.2.2.1.2.2.1 hs.1 hi hne) hs.2 hq
theorem ev_spec (hS : Setup I gs τ) {q : ℕ} (hq : q ∈ I.ids) :
    ev τ q < τ.length ∧ q ∈ (E τ (ev τ q)).batch := by
  obtain ⟨i, hi, hqi⟩ := exists_event hS hq
  rw [ev_eq hS hi hqi]
  exact ⟨hi, hqi⟩
theorem time_mono (hS : Setup I gs τ) {i j : ℕ} (hij : i ≤ j) (hj : j < τ.length) :
    (E τ i).time ≤ (E τ j).time :=
  ((follows_facts τ I.start 0 hS.2.2.1.1).2.2.2 i j hij hj).2
theorem order_P1 (hS : Setup I gs τ) {i j : ℕ} (hij : i < j) (hj : j < τ.length) {x y : ℕ}
    (hx : x ∈ (E τ i).batch) (hy : y ∈ (E τ j).batch) : I.arrival x < I.arrival y := by
  by_contra hcon
  push Not at hcon
  have hi : i < τ.length := by omega
  have hNi := hS.2.2.2 _ (E_mem τ hi) ⟨x, hx⟩
  have hNj := hS.2.2.2 _ (E_mem τ hj) ⟨y, hy⟩
  obtain ⟨x0, hx0, ht0⟩ := hNi.1
  have hyids := (batch_facts hS hj hy).1
  have hx0ids := (batch_facts hS hi hx0).1
  have hdisj := E_disjoint τ hS.2.2.1.2.2.1 hi hj (by omega)
  have htm := time_mono hS (le_of_lt hij) hj
  by_cases hc : I.arrival y ≤ I.arrival x0
  · have : x0 ∈ (E τ j).batch := hNj.2.2 y hy x0 hx0ids hc (by linarith)
    exact Finset.disjoint_left.1 hdisj hx0 this
  · push Not at hc
    have hxt := hNi.2.1 x hx
    have : y ∈ (E τ i).batch := hNi.2.2 x0 hx0 y hyids (le_of_lt hc) (by linarith)
    exact Finset.disjoint_left.1 hdisj this hy
theorem ev_order (hS : Setup I gs τ) {k k' : ℕ} (hkk : k < k') (hk' : k' < gs.length) {x y : ℕ}
    (hx : some x ∈ (G gs k).requests) (hy : some y ∈ (G gs k').requests) :
    ev τ x ≤ ev τ y := by
  by_contra hcon
  push Not at hcon
  have hxi := real_ids hS (by omega) hx
  have hyi := real_ids hS hk' hy
  have h1 := order_P1 hS hcon (ev_spec hS hxi).1 (ev_spec hS hyi).2 (ev_spec hS hxi).2
  have h2 := arr_lt hS hkk hk' hx hy
  linarith
theorem val_nonneg (hS : Setup I gs τ) {k : ℕ} (hk : k < gs.length) : 0 ≤ (G gs k).value :=
  (win hS hk).2.2.2.2.1
theorem val_le (hS : Setup I gs τ) {k : ℕ} (hk : k < gs.length) :
    (G gs k).value ≤ (G gs k).right - lftG gs 0 k :=
  (win hS hk).2.2.2.2.2.1
theorem telescope (hS : Setup I gs τ) {a b : ℕ} (hab : a < b) (hb : b ≤ gs.length) :
    ∑ k ∈ Finset.Ioo a b, ((G gs k).right - lftG gs 0 k) = (G gs (b - 1)).right - (G gs a).right := by
  have h1 : Finset.Ioo a b = Finset.Ico (a + 1) b := by ext x; simp only [Finset.mem_Ioo, Finset.mem_Ico]; omega
  rw [h1, Finset.sum_Ico_eq_sum_range]
  have h2 : ∀ j ∈ Finset.range (b - (a + 1)),
      (G gs (a + 1 + j)).right - lftG gs 0 (a + 1 + j) =
        (G gs (a + (j + 1))).right - (G gs (a + j)).right := by
    intro j _
    rw [show a + 1 + j = (a + j) + 1 by omega, lft_succ, show a + j + 1 = a + (j + 1) by omega]
  rw [Finset.sum_congr rfl h2]
  rw [Finset.sum_range_sub (fun j => (G gs (a + j)).right)]
  simp only [add_zero]
  rw [show a + (b - (a + 1)) = b - 1 by omega]
noncomputable def IntSet (gs : List CertificateGroup) (τ : Schedule n) (i : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range gs.length).filter
    (fun k => ∃ x ∈ (E τ i).batch, ∃ y ∈ (E τ i).batch, grp gs x < k ∧ k < grp gs y)
theorem delay_event (hS : Setup I gs τ) {i : ℕ} (hi : i < τ.length) :
    ∑ k ∈ IntSet gs τ i, (G gs k).value ≤ batchDelay I (E τ i) := by
  classical
  have hD := batchDelay_ge I (E τ i)
  by_cases hne : (E τ i).batch.Nonempty
  · obtain ⟨x0, hx0, hmin⟩ := Finset.exists_min_image (E τ i).batch (grp gs) hne
    obtain ⟨y0, hy0, hmax⟩ := Finset.exists_max_image (E τ i).batch (grp gs) hne
    have hx0i := (batch_facts hS hi hx0).1
    have hy0i := (batch_facts hS hi hy0).1
    obtain ⟨ha, hxa⟩ := grp_spec hS hx0i
    obtain ⟨hb, hyb⟩ := grp_spec hS hy0i
    set a := grp gs x0
    set b := grp gs y0
    have hsub : IntSet gs τ i ⊆ Finset.Ioo a b := by
      intro k hk
      unfold IntSet at hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      obtain ⟨-, x, hx, y, hy, h1, h2⟩ := hk
      have := hmin x hx
      have := hmax y hy
      simp only [Finset.mem_Ioo]
      omega
    have hnn : ∀ k ∈ Finset.Ioo a b, 0 ≤ (G gs k).value := by
      intro k hk; simp at hk; exact val_nonneg hS (by omega)
    calc ∑ k ∈ IntSet gs τ i, (G gs k).value ≤ ∑ k ∈ Finset.Ioo a b, (G gs k).value :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k hk _ => hnn k hk)
      _ ≤ batchDelay I (E τ i) := by
        by_cases hab : a < b
        · calc ∑ k ∈ Finset.Ioo a b, (G gs k).value
              ≤ ∑ k ∈ Finset.Ioo a b, ((G gs k).right - lftG gs 0 k) := by
                apply Finset.sum_le_sum
                intro k hk; simp at hk; exact val_le hS (by omega)
            _ = (G gs (b - 1)).right - (G gs a).right := telescope hS hab (by omega)
            _ ≤ batchDelay I (E τ i) := by
                have e1 := arr_le_right hS ha hxa
                have e2 := lft_lt_arr hS hb (by omega) hyb
                rw [show b = (b - 1) + 1 by omega, lft_succ] at e2
                simp only [groupArrival] at e2
                have e3 := (batch_facts hS hi hy0).2.1
                have e4 := hD.2 x0 hx0
                linarith
        · rw [Finset.Ioo_eq_empty (by omega)]
          simpa using hD.1
  · have : IntSet gs τ i = ∅ := by
      unfold IntSet
      apply Finset.filter_false_of_mem
      intro k _ ⟨x, hx, _⟩
      exact hne ⟨x, hx⟩
    rw [this]; simpa using hD.1
noncomputable def Interior (gs : List CertificateGroup) (τ : Schedule n) : Finset ℕ := by
  classical
  exact (Finset.range gs.length).filter (fun k => ∃ i < τ.length, k ∈ IntSet gs τ i)
theorem interior_le (hS : Setup I gs τ) :
    ∑ k ∈ Interior gs τ, (G gs k).value ≤ delay I τ := by
  classical
  have hdel : delay I τ = ∑ i ∈ Finset.range τ.length, batchDelay I (E τ i) :=
    sum_map_eq_range dE (batchDelay I) τ
  rw [hdel]
  have hnnI : ∀ i, ∀ k ∈ IntSet gs τ i, 0 ≤ (G gs k).value := by
    intro i k hk
    unfold IntSet at hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    exact val_nonneg hS hk.1
  calc ∑ k ∈ Interior gs τ, (G gs k).value
      ≤ ∑ k ∈ Interior gs τ, ∑ i ∈ Finset.range τ.length,
          (if k ∈ IntSet gs τ i then (G gs k).value else 0) := by
        apply Finset.sum_le_sum
        intro k hk
        unfold Interior at hk
        simp only [Finset.mem_filter, Finset.mem_range] at hk
        obtain ⟨hkm, i, hi, hki⟩ := hk
        have := Finset.single_le_sum (f := fun i => if k ∈ IntSet gs τ i then (G gs k).value else 0)
          (s := Finset.range τ.length) (fun j _ => by
            split_ifs
            · exact val_nonneg hS hkm
            · exact le_rfl) (Finset.mem_range.2 hi)
        simpa [hki] using this
    _ = ∑ i ∈ Finset.range τ.length, ∑ k ∈ Interior gs τ,
          (if k ∈ IntSet gs τ i then (G gs k).value else 0) := Finset.sum_comm
    _ ≤ ∑ i ∈ Finset.range τ.length, batchDelay I (E τ i) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [Finset.sum_ite_mem]
        refine le_trans ?_ (delay_event hS (Finset.mem_range.1 hi))
        exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
          (fun k hk _ => hnnI i k hk)
noncomputable def realSet (I : RequestInput n) (gs : List CertificateGroup) (k : ℕ) : Finset ℕ := by
  classical
  exact I.ids.filter (fun q => some q ∈ (G gs k).requests)
noncomputable def lE (I : RequestInput n) (gs : List CertificateGroup) (τ : Schedule n) (k : ℕ) : ℕ :=
  (realSet I gs k).sup (ev τ)
noncomputable def fE (I : RequestInput n) (gs : List CertificateGroup) (τ : Schedule n) (k : ℕ) : ℕ := by
  classical
  exact if none ∈ (G gs k).requests then 0 else
    if h : (realSet I gs k).Nonempty then ((realSet I gs k).image (ev τ)).min' (h.image _) else 0
theorem mem_realSet {k : ℕ} {z : ℕ} : z ∈ realSet I gs k ↔ z ∈ I.ids ∧ some z ∈ (G gs k).requests := by
  classical
  unfold realSet; simp
theorem le_lE {k z : ℕ} (hz : z ∈ realSet I gs k) : ev τ z ≤ lE I gs τ k :=
  Finset.le_sup (f := ev τ) hz
theorem lE_attained {k : ℕ} (h : (realSet I gs k).Nonempty) :
    ∃ y ∈ realSet I gs k, lE I gs τ k = ev τ y :=
  Finset.exists_mem_eq_sup _ h _
theorem fE_le {k z : ℕ} (hz : z ∈ realSet I gs k) : fE I gs τ k ≤ ev τ z := by
  classical
  unfold fE
  split_ifs with h1 h2
  · exact Nat.zero_le _
  · exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hz)
  · exact absurd ⟨z, hz⟩ h2
theorem fE_attained {k : ℕ} (hd : none ∉ (G gs k).requests) (h : (realSet I gs k).Nonempty) :
    ∃ x ∈ realSet I gs k, fE I gs τ k = ev τ x := by
  classical
  unfold fE
  rw [if_neg hd, dif_pos h]
  obtain ⟨x, hx, hxe⟩ := Finset.mem_image.1 (Finset.min'_mem _ (h.image (ev τ)))
  exact ⟨x, hx, hxe.symm⟩
theorem lE_lt (hS : Setup I gs τ) {k : ℕ} (h : (realSet I gs k).Nonempty) :
    lE I gs τ k < τ.length := by
  obtain ⟨y, hy, he⟩ := lE_attained (τ := τ) h
  rw [he]; exact (ev_spec hS (mem_realSet.1 hy).1).1
noncomputable def joinW (τ : Schedule n) (a len : ℕ) : List (Fin n) :=
  ((List.range' a len).map (fun i => (E τ i).walk)).flatten
theorem joinW_spec (hS : Setup I gs τ) (a : ℕ) :
    ∀ len, a + len < τ.length →
      joinW τ a (len + 1) ≠ [] ∧ (joinW τ a (len + 1)).getLast? = (E τ (a + len)).walk.getLast? ∧
      walkLength (joinW τ a (len + 1)) =
        ∑ i ∈ Finset.Ico a (a + len + 1), walkLength (E τ i).walk := by
  have hf := follows_facts τ I.start 0 hS.2.2.1.1
  intro len
  induction len with
  | zero =>
    intro h
    have hne := hf.1 a (by omega)
    have hj : joinW τ a (0 + 1) = (E τ a).walk := by simp [joinW]
    rw [hj]
    refine ⟨hne, rfl, ?_⟩
    rw [show a + 0 + 1 = a + 1 by omega, Nat.Ico_succ_singleton, Finset.sum_singleton]
  | succ len ih =>
    intro h
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    have hsplit : joinW τ a (len + 1 + 1) = joinW τ a (len + 1) ++ (E τ (a + (len + 1))).walk := by
      unfold joinW
      rw [List.range'_concat]
      simp
    have hne := hf.1 (a + (len + 1)) (by omega)
    have hc : (E τ (a + (len + 1))).walk.head? = (joinW τ a (len + 1)).getLast? := by
      rw [h2]
      have := hf.2.2.1 (a + len) (by omega)
      rwa [show a + len + 1 = a + (len + 1) by omega] at this
    rw [hsplit]
    refine ⟨by simp [h1], ?_, ?_⟩
    · rw [List.getLast?_append]
      obtain ⟨w, x, hw⟩ := List.eq_nil_or_concat (E τ (a + (len + 1))).walk |>.resolve_left hne
      rw [hw]; simp
    · rw [walkLength_append_eq _ _ h1 hne hc, h3]
      have e1 : a + (len + 1) + 1 = (a + len + 1) + 1 := by omega
      conv_rhs => rw [e1, Finset.sum_Ico_succ_top (show a ≤ a + len + 1 by omega)]
      rw [show a + len + 1 = a + (len + 1) by omega]
theorem mem_joinW {a len i : ℕ} (hi1 : a ≤ i) (hi2 : i < a + len) {x : Fin n}
    (hx : x ∈ (E τ i).walk) : x ∈ joinW τ a len := by
  unfold joinW
  rw [List.mem_flatten]
  refine ⟨(E τ i).walk, ?_, hx⟩
  rw [List.mem_map]
  exact ⟨i, by rw [List.mem_range'_1]; omega, rfl⟩
theorem fE_le_lE {k : ℕ} (h : (realSet I gs k).Nonempty) : fE I gs τ k ≤ lE I gs τ k := by
  obtain ⟨z, hz⟩ := h
  exact le_trans (fE_le hz) (le_lE hz)
theorem charge_walk (hS : Setup I gs τ) {k : ℕ} (hk : k < gs.length)
    (h : (realSet I gs k).Nonempty) :
    (G gs k).value ≤ ∑ i ∈ Finset.Icc (fE I gs τ k) (lE I gs τ k), walkLength (E τ i).walk := by
  set a := fE I gs τ k
  set b := lE I gs τ k
  have hab : a ≤ b := fE_le_lE h
  have hbr : b < τ.length := lE_lt hS h
  obtain ⟨hne, -, hlen⟩ := joinW_spec hS a (b - a) (by omega)
  rw [show a + (b - a) + 1 = b + 1 by omega] at hlen
  have hIcc : Finset.Icc a b = Finset.Ico a (b + 1) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [hIcc, ← hlen]
  have hst := steiner_le_walkLength ((G gs k).requests.image (groupLocation I))
    (joinW τ a (b - a + 1)) hne (by
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨q, hq, rfl⟩ := hx
      cases q with
      | none =>
        have hk0 := dummy_zero hS hk hq
        have ha0 : a = 0 := by
          show fE I gs τ k = 0
          unfold fE; rw [if_pos hq]
        have hr : τ ≠ [] := by intro h0; rw [h0] at hbr; simp at hbr
        have hhead := (follows_facts τ I.start 0 hS.2.2.1.1).2.1 hr
        have hmem : I.start ∈ (E τ 0).walk := List.mem_of_mem_head? hhead
        exact mem_joinW (i := 0) (by omega) (by omega) hmem
      | some z =>
        have hz : z ∈ realSet I gs k := mem_realSet.2 ⟨real_ids hS hk hq, hq⟩
        have hzi := (mem_realSet.1 hz).1
        obtain ⟨hev, hzb⟩ := ev_spec hS hzi
        have hloc := (batch_facts hS hev hzb).2.2
        exact mem_joinW (fE_le hz) (by have := le_lE (τ := τ) hz; omega) hloc)
  have hv := (win hS hk).2.2.2.2.2.2
  have := le_trans hv hst
  exact (ENNReal.ofReal_le_ofReal_iff (walkLength_nonneg _)).1 this
noncomputable def NI (I : RequestInput n) (gs : List CertificateGroup) (τ : Schedule n) : Finset ℕ := by
  classical
  exact ((Finset.range gs.length).filter (fun k => ¬ ∃ i < τ.length, k ∈ IntSet gs τ i)).filter
    (fun k => (realSet I gs k).Nonempty)
theorem card_le_two (S : Finset ℕ) (h : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → False) :
    S.card ≤ 2 := by
  by_contra hc
  push Not at hc
  obtain ⟨a, b, c, ha, hb, hc', hab, hac, hbc⟩ := Finset.two_lt_card_iff.1 hc
  rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hac with h2 | h2 <;>
    rcases lt_or_gt_of_ne hbc with h3 | h3
  all_goals first
    | exact h _ ha _ hb _ hc' (by omega) (by omega)
    | exact h _ ha _ hc' _ hb (by omega) (by omega)
    | exact h _ hb _ ha _ hc' (by omega) (by omega)
    | exact h _ hb _ hc' _ ha (by omega) (by omega)
    | exact h _ hc' _ ha _ hb (by omega) (by omega)
    | exact h _ hc' _ hb _ ha (by omega) (by omega)
    | omega
theorem multiplicity (hS : Setup I gs τ) {i : ℕ} (hi : i < τ.length) :
    ((NI I gs τ).filter (fun k => fE I gs τ k ≤ i ∧ i ≤ lE I gs τ k)).card ≤ 2 := by
  classical
  apply card_le_two
  intro k1 hk1 k hk k2 hk2 h1 h2
  simp only [NI, Finset.mem_filter, Finset.mem_range] at hk1 hk hk2
  obtain ⟨⟨⟨hk1m, -⟩, hk1r⟩, -, hk1l⟩ := hk1
  obtain ⟨⟨⟨hkm, hkI⟩, hkr⟩, hkf, hkl⟩ := hk
  obtain ⟨⟨⟨hk2m, -⟩, hk2r⟩, hk2f, -⟩ := hk2
  have hkd : none ∉ (G gs k).requests := fun h => by have := dummy_zero hS hkm h; omega
  have hk2d : none ∉ (G gs k2).requests := fun h => by have := dummy_zero hS hk2m h; omega
  obtain ⟨y1, hy1, hy1e⟩ := lE_attained (τ := τ) hk1r
  obtain ⟨x, hx, hxe⟩ := fE_attained (τ := τ) hkd hkr
  obtain ⟨y, hy, hye⟩ := lE_attained (τ := τ) hkr
  obtain ⟨x2, hx2, hx2e⟩ := fE_attained (τ := τ) hk2d hk2r
  have o1 := ev_order (τ := τ) hS h1 hkm (mem_realSet.1 hy1).2 (mem_realSet.1 hx).2
  have o2 := ev_order (τ := τ) hS h2 hk2m (mem_realSet.1 hy).2 (mem_realSet.1 hx2).2
  have e1 : ev τ y1 = i := by omega
  have e2 : ev τ x2 = i := by omega
  have b1 := (ev_spec hS (mem_realSet.1 hy1).1).2
  have b2 := (ev_spec hS (mem_realSet.1 hx2).1).2
  rw [e1] at b1
  rw [e2] at b2
  apply hkI
  refine ⟨i, hi, ?_⟩
  simp only [IntSet, Finset.mem_filter, Finset.mem_range]
  refine ⟨hkm, y1, b1, x2, b2, ?_, ?_⟩
  · rw [grp_eq hS hk1m (mem_realSet.1 hy1).2]; exact h1
  · rw [grp_eq hS hk2m (mem_realSet.1 hx2).2]; exact h2
theorem ni_le (hS : Setup I gs τ) :
    ∑ k ∈ NI I gs τ, (G gs k).value ≤ 2 * movement τ := by
  classical
  have hmov : movement τ = ∑ i ∈ Finset.range τ.length, walkLength (E τ i).walk :=
    sum_map_eq_range dE (fun e => walkLength e.walk) τ
  rw [hmov, Finset.mul_sum]
  calc ∑ k ∈ NI I gs τ, (G gs k).value
      ≤ ∑ k ∈ NI I gs τ, ∑ i ∈ Finset.range τ.length,
          (if fE I gs τ k ≤ i ∧ i ≤ lE I gs τ k then walkLength (E τ i).walk else 0) := by
        apply Finset.sum_le_sum
        intro k hk
        simp only [NI, Finset.mem_filter, Finset.mem_range] at hk
        obtain ⟨⟨hkm, -⟩, hkr⟩ := hk
        refine le_trans (charge_walk hS hkm hkr) (le_of_eq ?_)
        rw [← Finset.sum_filter]
        apply Finset.sum_congr _ (fun _ _ => rfl)
        have := lE_lt hS hkr
        ext x; simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]; omega
    _ = ∑ i ∈ Finset.range τ.length, ∑ k ∈ NI I gs τ,
          (if fE I gs τ k ≤ i ∧ i ≤ lE I gs τ k then walkLength (E τ i).walk else 0) :=
        Finset.sum_comm
    _ ≤ ∑ i ∈ Finset.range τ.length, 2 * walkLength (E τ i).walk := by
        apply Finset.sum_le_sum
        intro i hi
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hc := multiplicity hS (Finset.mem_range.1 hi)
        have hc' : ((((NI I gs τ).filter (fun k => fE I gs τ k ≤ i ∧ i ≤ lE I gs τ k)).card : ℕ) : ℝ)
            ≤ 2 := by exact_mod_cast hc
        exact mul_le_mul_of_nonneg_right hc' (walkLength_nonneg _)
theorem rest_le (hS : Setup I gs τ) {k : ℕ} (hk : k < gs.length)
    (h : ¬ (realSet I gs k).Nonempty) : (G gs k).value ≤ 0 := by
  have hst := steiner_le_walkLength ((G gs k).requests.image (groupLocation I)) [I.start]
    (by simp) (by
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨q, hq, rfl⟩ := hx
      cases q with
      | none => simp [groupLocation]
      | some z =>
        exact absurd ⟨z, mem_realSet.2 ⟨real_ids hS hk hq, hq⟩⟩ h)
  have hv := (win hS hk).2.2.2.2.2.2
  have := le_trans hv hst
  rw [walkLength_single] at this
  exact (ENNReal.ofReal_le_ofReal_iff le_rfl).1 this
theorem main_bound (hS : Setup I gs τ) :
    certificateSum gs ≤ delay I τ + 2 * movement τ := by
  classical
  have hcs : certificateSum gs = ∑ k ∈ Finset.range gs.length, (G gs k).value :=
    sum_map_eq_range dG CertificateGroup.value gs
  rw [hcs]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range gs.length)
    (fun k => ∃ i < τ.length, k ∈ IntSet gs τ i)]
  rw [← Finset.sum_filter_add_sum_filter_not
    ((Finset.range gs.length).filter (fun k => ¬ ∃ i < τ.length, k ∈ IntSet gs τ i))
    (fun k => (realSet I gs k).Nonempty)]
  have h1 : ∑ k ∈ (Finset.range gs.length).filter (fun k => ∃ i < τ.length, k ∈ IntSet gs τ i),
      (G gs k).value ≤ delay I τ := by
    have := interior_le hS
    unfold Interior at this
    convert this using 2
  have h2 : ∑ k ∈ ((Finset.range gs.length).filter
      (fun k => ¬ ∃ i < τ.length, k ∈ IntSet gs τ i)).filter (fun k => (realSet I gs k).Nonempty),
      (G gs k).value ≤ 2 * movement τ := by
    have := ni_le hS
    unfold NI at this
    convert this using 2
  have h3 : ∑ k ∈ ((Finset.range gs.length).filter
      (fun k => ¬ ∃ i < τ.length, k ∈ IntSet gs τ i)).filter (fun k => ¬ (realSet I gs k).Nonempty),
      (G gs k).value ≤ 0 := by
    apply Finset.sum_nonpos
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    exact rest_le hS hk.1.1 hk.2
  linarith
end Ctx
end BMSChargeC
theorem solution {n : ℕ} [MetricSpace (Fin n)] (I : RequestInput n)
    (gs : List CertificateGroup) (hw : ValidFamily I gs) (hcover : realGroupIds gs = I.ids)
    (τ : Schedule n) (hτ : Feasible I τ) (hN : Normalized I τ) :
    certificateSum gs ≤ delay I τ + 2 * movement τ :=
  BMSChargeC.main_bound ⟨hw, hcover, hτ, hN⟩
