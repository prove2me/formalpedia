-- Prove2me | solution 1 for CardinalMatching.lemma_23
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-12T01:18:26.316843+00:00
-- url     : https://prove2.me/submissions/49005466-8526-416e-9582-bc6500b62bf0

import Theorems.hex_03.hex_15.Thm_CardinalMatching_lemma_13
import Theorems.hex_02.hex_48.Thm_CardinalMatching_lemma_17
import Theorems.hex_93.hex_c5.Thm_CardinalMatching_lemma_18

open CardinalMatching Finset

set_option maxHeartbeats 1000000

private lemma stepZero {e a b : ℝ} (he : 0 < e) : stepValue e a b 0 = a := by
  unfold stepValue
  split
  · split <;> simp
  · rename_i h
    unfold stepCount at h
    rw [Nat.lt_ceil, Nat.cast_zero] at h
    by_contra hne
    exact h (div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) he)

private lemma stepBound {e a b : ℝ} {l : ℕ} (he : 0 < e) (hl : l < stepCount e a b) :
    (a ≤ b → 0 < stepValue e a b (l+1) - stepValue e a b l ∧
        stepValue e a b (l+1) - stepValue e a b l ≤ e) ∧
    (¬a ≤ b → 0 < stepValue e a b l - stepValue e a b (l+1) ∧
        stepValue e a b l - stepValue e a b (l+1) ≤ e) := by
  have lo := (lt_div_iff₀ he).mp (Nat.lt_ceil.mp hl)
  unfold stepValue
  rw [if_pos hl]
  split
  · constructor <;> intro h <;> simp [h] <;> constructor <;> linarith
  · rename_i h
    have hi : |b-a| ≤ (↑(l+1 : ℕ) : ℝ)*e := by
      rw [← div_le_iff₀ he]
      exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_of_not_gt h))
    push_cast at hi
    constructor
    · intro hab
      rw [if_pos hab]
      rw [abs_of_nonneg (sub_nonneg.mpr hab)] at lo hi
      constructor <;> linarith
    · intro hab
      rw [if_neg hab]
      rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hab))] at lo hi
      constructor <;> linarith

private lemma telescope {N : ℕ} {M : ℝ} (B Z : ℕ → ℝ)
    (h : ∀ i < N, |B i - B (i+1)| ≤ M * (Z (i+1) - Z i)) (i j : ℕ)
    (hij : i ≤ j) (hj : j ≤ N) : |B i - B j| ≤ M * (Z j - Z i) := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
    exact (abs_sub_le _ (B j) _).trans (by linarith [ih (by omega), h j hj])

section Path

variable {n : ℕ} (σ : Equiv.Perm (Fin n)) (e : ℝ) (a b : Fin n → ℝ)

private def corner (m : ℕ) (t : Fin n) : ℝ :=
  if (σ.symm t).val < m then b t else a t

private noncomputable def waypoint (m : Fin n) (l : ℕ) (t : Fin n) : ℝ :=
  if σ.symm t < m then b t
  else if σ.symm t = m then stepValue e (a t) (b t) l else a t

private noncomputable def steps (m : Fin n) := stepCount e (a (σ m)) (b (σ m))

private noncomputable def leg (m : Fin n) :=
  (List.range (steps σ e a b m)).map (fun l => waypoint σ e a b m (l+1))

private noncomputable def route (m : ℕ) :=
  ((List.finRange n).take m).flatMap (leg σ e a b)

private lemma routeSucc {k : ℕ} (hk : k < n) :
    route σ e a b (k+1) = route σ e a b k ++ leg σ e a b ⟨k,hk⟩ := by
  unfold route
  rw [List.take_succ_eq_append_getElem (by simpa using hk)]
  simp

private lemma waypointStart (he : 0 < e) (m : Fin n) :
    waypoint σ e a b m 0 = corner σ a b m.val := by
  funext t
  simp only [waypoint, corner, stepZero he, Fin.lt_def, ite_self]

private lemma waypointEnd (m : Fin n) :
    waypoint σ e a b m (steps σ e a b m) = corner σ a b (m.val+1) := by
  funext t
  by_cases ht : σ.symm t = m
  · subst m
    simp [waypoint, corner, steps, stepValue]
  · simp only [waypoint, if_neg ht, corner, Fin.lt_def]
    have hn : (σ.symm t).val ≠ m.val := fun h => ht (Fin.ext h)
    simp only [show (σ.symm t).val < m.val + 1 ↔ (σ.symm t).val < m.val by omega]

private lemma routeLast (he : 0 < e) (k : ℕ) (hk : k ≤ n) :
    (a :: route σ e a b k).getLast? = some (corner σ a b k) := by
  induction k with
  | zero => simp [route, show corner σ a b 0 = a by funext t; simp [corner]]
  | succ k ih =>
    let m : Fin n := ⟨k,hk⟩
    rw [routeSucc σ e a b hk, ← List.cons_append, List.getLast?_append, ih (by omega)]
    change (leg σ e a b m).getLast?.or (some (corner σ a b m.val)) =
      some (corner σ a b (m.val+1))
    rw [← waypointEnd σ e a b m, ← waypointStart σ e a b he m]
    unfold leg
    cases steps σ e a b m with
    | zero => simp
    | succ l => simp [List.range_succ]

private lemma routeFull :
    (route σ e a b n).dropLast = interpChain σ e a b := by
  unfold route
  rw [List.take_of_length_le (by simp)]
  rfl

private lemma routeDomain {D : (Fin n → ℝ) → Prop}
    (he : 0 < e) (_ha : D a) (hb : D b) (hc : ∀ v ∈ interpChain σ e a b, D v)
    (v : Fin n → ℝ) (hv : v ∈ route σ e a b n) : D v := by
  have last := routeLast σ e a b he n le_rfl
  have hc' : corner σ a b n = b := by
    funext j
    exact if_pos (σ.symm j).isLt
  rw [hc'] at last
  cases h : route σ e a b n with
  | nil => simp [h] at hv
  | cons z zs =>
    rw [h, List.getLast?_cons_of_ne_nil (by simp)] at last
    obtain ⟨s, hs⟩ := List.getLast?_eq_some_iff.mp last
    rw [h,hs,List.mem_append] at hv
    rcases hv with hv|hv
    · apply hc
      rw [← routeFull, h, hs, List.dropLast_append_cons]
      simp [hv]
    · simpa [List.mem_singleton.mp hv] using hb


private lemma pathBound {D : (Fin n → ℝ) → Prop}
    (B : (Fin n → ℝ) → ℝ) (S : (Fin n → ℝ) → Fin n → ℝ) (M : ℝ)
    (he : 0 < e) (hM : 0 ≤ M) (ha : D a) (hb : D b) (hc : ∀ v ∈ interpChain σ e a b, D v)
    (hs : ∀ v, D v → ∀ j, 0 ≤ S v j ∧ S v j ≤ 1)
    (hadj : ∀ v w, D v → D w → ∀ j, (∀ t, t ≠ j → v t = w t) →
      0 < w j - v j → w j - v j ≤ e → |B v - B w| ≤ M * (S w j - S v j)) :
    |B a - B b| ≤ n * M ∧
      ∀ v ∈ interpChain σ e a b, |B a - B v| + |B v - B b| ≤ n * M := by
  have legD (m : Fin n) (v) (hv : v ∈ leg σ e a b m) : D v := by
    apply routeDomain σ e a b he ha hb hc
    unfold route
    rw [List.take_of_length_le (by simp)]
    exact List.mem_flatMap.mpr ⟨m, List.mem_finRange m, hv⟩
  have pointD (m : Fin n) (l : ℕ) (hl : l ≤ steps σ e a b m) :
      D (waypoint σ e a b m l) := by
    cases l with
    | zero =>
      rw [waypointStart σ e a b he]
      have hv := List.mem_of_getLast? (routeLast σ e a b he m.val m.isLt.le)
      rcases List.mem_cons.mp hv with hv|hv
      · exact hv.symm ▸ ha
      obtain ⟨m', -, h'⟩ := List.mem_flatMap.mp hv
      exact legD m' _ h'
    | succ l => exact legD m _ (List.mem_map.mpr ⟨l, List.mem_range.mpr hl, rfl⟩)
  have oneleg (m : Fin n) :
      let c := corner σ a b m.val
      let d := corner σ a b (m.val+1)
      |B c - B d| ≤ M ∧ ∀ v ∈ leg σ e a b m, |B c - B v| + |B v - B d| ≤ M := by
    let W := waypoint σ e a b m
    let j := σ m
    let N := steps σ e a b m
    let Z := fun l => if a j ≤ b j then S (W l) j else 1 - S (W l) j
    have hZ (l) (hl : l ≤ N) : 0 ≤ Z l ∧ Z l ≤ 1 := by
      obtain ⟨h1,h2⟩ := hs _ (pointD m l hl) j
      change 0 ≤ S (W l) j at h1
      change S (W l) j ≤ 1 at h2
      unfold Z
      split <;> constructor <;> linarith
    have hstep (l) (hl : l < N) :
        |B (W l) - B (W (l+1))| ≤ M * (Z (l+1) - Z l) := by
      have same (t : Fin n) (ht : t ≠ j) : W l t = W (l+1) t := by
        have hne : σ.symm t ≠ m := fun h => ht (by change t = σ m; rw [← h, Equiv.apply_symm_apply])
        simp [W, waypoint, hne]
      have step (t) : W t j = stepValue e (a j) (b j) t := by simp [W, waypoint, j]
      have hdelta := stepBound (a := a j) (b := b j) (l := l) he hl
      rw [← step, ← step] at hdelta
      by_cases hab : a j ≤ b j
      · simp only [Z, if_pos hab]
        exact hadj _ _ (pointD m l hl.le) (pointD m (l+1) hl)
          j same (hdelta.1 hab).1 (hdelta.1 hab).2
      · simp only [Z, if_neg hab, sub_sub_sub_cancel_left]
        rw [abs_sub_comm]
        exact hadj _ _ (pointD m (l+1) hl) (pointD m l hl.le)
          j (fun t h => (same t h).symm) (hdelta.2 hab).1 (hdelta.2 hab).2
    have hfull : M * (Z N - Z 0) ≤ M :=
      mul_le_of_le_one_right hM (by linarith [(hZ N le_rfl).2, (hZ 0 (Nat.zero_le N)).1])
    have htel := telescope (N := N) (M := M) (fun t => B (W t)) Z hstep
    dsimp only
    rw [← waypointStart σ e a b he m, ← waypointEnd σ e a b m]
    refine ⟨(htel 0 N (Nat.zero_le _) le_rfl).trans hfull, ?_⟩
    intro v hv
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hv
    have hl' : l+1 ≤ N := List.mem_range.mp hl
    exact (add_le_add (htel 0 (l+1) (Nat.zero_le _) hl') (htel (l+1) N hl' le_rfl)).trans
      (by linarith)
  have main (k : ℕ) (hk : k ≤ n) :
      |B a - B (corner σ a b k)| ≤ k * M ∧
      ∀ v ∈ route σ e a b k, |B a - B v| + |B v - B (corner σ a b k)| ≤ k * M := by
    induction k with
    | zero => simp [route, show corner σ a b 0 = a by funext t; simp [corner]]
    | succ k ih =>
      obtain ⟨h1,h2⟩ := ih (by omega)
      obtain ⟨h3,h4⟩ := oneleg ⟨k,hk⟩
      rw [routeSucc σ e a b hk]
      push_cast
      constructor
      · exact (abs_sub_le _ (B (corner σ a b k)) _).trans
          ((add_le_add h1 h3).trans (by apply le_of_eq; ring))
      intro v hv
      rcases List.mem_append.mp hv with hv|hv
      · have h := h2 v hv
        change |B (corner σ a b k) - B (corner σ a b (k+1))| ≤ M at h3
        linarith [abs_sub_le (B v) (B (corner σ a b k)) (B (corner σ a b (k+1)))]
      · have h := h4 v hv
        change |B (corner σ a b k) - B v| + |B v - B (corner σ a b (k+1))| ≤ M at h
        linarith [abs_sub_le (B a) (B (corner σ a b k)) (B v)]
  have ht := main n le_rfl
  have hend : corner σ a b n = b := funext fun j => if_pos (σ.symm j).isLt
  rw [hend] at ht
  rw [← routeFull]
  exact ⟨ht.1, fun v hv => ht.2 v (List.dropLast_subset _ hv)⟩

end Path


section Market

variable {n : ℕ} (P : ModParams n) (x : P.Agent → P.Good → ℝ) (α : P.Agent → ℝ)
    (p : P.Good → ℝ) (q : P.Agent → ℝ)

private def Represents (v : Fin n → ℝ) (i : P.Agent) : Prop :=
  ¬ P.IsDummy i ∧ (∀ j c, P.util i (.inl (j,c)) = v j) ∧ ∀ z, P.util i (.inr z) = 2

private noncomputable def value (i k : P.Agent) : ℝ := ∑ g, P.util i g * x k g
private noncomputable def qty (i : P.Agent) (j : Fin n) : ℝ := ∑ c, x i (.inl (j,c))

private lemma crossBudget (hC : P.IsStep2Context x α p q) (i k : P.Agent) :
    P.budget x α q i - P.budget x α q k ≤ α i * (value P x i i - value P x i k) := by
  have hfeas := hC.2.2.2.2.2.2.1.1
  have hbound : α i * value P x i k ≤ q i + P.budget x α q k := by
    calc
      _ = ∑ g, α i * P.util i g * x k g := by unfold value; rw [mul_sum]; simp [mul_assoc]
      _ ≤ ∑ g, (q i + p g) * x k g :=
        sum_le_sum fun g _ => mul_le_mul_of_nonneg_right (hfeas i g) (hC.2.1.2.2 k g)
      _ = q i + ∑ g, p g * x k g := by
        simp only [add_mul, sum_add_distrib, ← mul_sum, hC.2.1.1 k, mul_one]
      _ ≤ _ := add_le_add_right (lemma_13 P x α p q hC k).2.2.2.1 _
  change α i * value P x i i - q i - P.budget x α q k ≤ _
  linarith

private lemma moveValue {i i' : P.Agent} {v w : Fin n → ℝ} (hi : Represents P v i)
    (hi' : Represents P w i') (j : Fin n) (hsame : ∀ t, t ≠ j → v t = w t) (k : P.Agent) :
    value P x i' k - value P x i k = (w j - v j) * qty P x k j := by
  unfold value qty
  rw [← sum_sub_distrib, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [hi.2.1, hi'.2.1, hi.2.2, hi'.2.2, sub_self, sum_const_zero, add_zero]
  rw [sum_eq_single j]
  · simp only [← sub_mul, ← mul_sum]
  · intro t _ ht
    simp [hsame t ht]
  · simp

private lemma adjacent (hC : P.IsStep2Context x α p q) (hR : P.IsRescaled x α q)
    (hn : 2 ≤ n) {v w : Fin n → ℝ} {i i' : P.Agent}
    (hi : Represents P v i) (hi' : Represents P w i') (j : Fin n)
    (hsame : ∀ t, t ≠ j → v t = w t) (hd : 0 < w j - v j) (hd' : w j - v j ≤ P.ε) :
    |P.budget x α q i - P.budget x α q i'| ≤
      (5 * (n:ℝ)^2 * P.ε) * (qty P x i' j - qty P x i j) := by
  let a := value P x i i - value P x i i'
  let b := value P x i' i' - value P x i' i
  have ha : 0 ≤ a := sub_nonneg.mpr (hC.2.2.1 i i')
  have hb : 0 ≤ b := sub_nonneg.mpr (hC.2.2.1 i' i)
  have htotal : a + b = (w j - v j) * (qty P x i' j - qty P x i j) := by
    unfold a b
    linarith [moveValue P x hi hi' j hsame i, moveValue P x hi hi' j hsame i']
  have hq : 0 ≤ qty P x i' j - qty P x i j :=
    nonneg_of_mul_nonneg_right (htotal ▸ add_nonneg ha hb) hd
  have hsum : 5 * (n:ℝ)^2 * (a+b) ≤
      (5 * (n:ℝ)^2 * P.ε) * (qty P x i' j - qty P x i j) := by
    rw [htotal, mul_assoc (5 * (n:ℝ)^2) P.ε]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd' hq) (by positivity)
  refine le_trans (abs_sub_le_iff.mpr ⟨?_, ?_⟩) hsum
  · exact (crossBudget P x α p q hC i i').trans
      (mul_le_mul (lemma_18 P x α p q hC hR hn i hi.1)
        (le_add_of_nonneg_right hb) ha (by positivity))
  · exact (crossBudget P x α p q hC i' i).trans
      (mul_le_mul (lemma_18 P x α p q hC hR hn i' hi'.1)
        (le_add_of_nonneg_left ha) hb (by positivity))

end Market


theorem solution {n : ℕ} (P : ModParams n) (x : P.Agent → P.Good → ℝ) (α : P.Agent → ℝ)
    (p : P.Good → ℝ) (q : P.Agent → ℝ) (hC : P.IsStep2Context x α p q)
    (hR : P.IsRescaled x α q) (i i' : P.Agent) (hi : ¬ P.IsDummy i) (hi' : ¬ P.IsDummy i') :
    |P.budget x α q i - P.budget x α q i'| ≤ 5 * P.ε * (n : ℝ) ^ 4 := by
  classical
  let D := fun v => ∃ a, Represents P v a
  let A := fun v => if h : D v then Classical.choose h else i
  let B := fun v => P.budget x α q (A v)
  let S := fun v => qty P x (A v)
  let M := 5 * (n:ℝ)^2 * P.ε
  have he := hC.1.2.2.2.2.1
  have hM : 0 ≤ M := by unfold M; positivity
  have hn : (1:ℝ) ≤ n := by exact_mod_cast hC.1.1
  have rep (v) (h : D v) : Represents P v (A v) := by
    unfold A
    rw [dif_pos h]
    exact Classical.choose_spec h
  have hB (v) (a) (ha : Represents P v a) : P.budget x α q a = B v := by
    have h := rep v ⟨a, ha⟩
    apply lemma_17 P x α p q hC
    rintro (⟨j,c⟩ | z)
    · rw [ha.2.1, h.2.1]
    · rw [ha.2.2, h.2.2]
  have hs (v) (_ : D v) (j) : 0 ≤ S v j ∧ S v j ≤ 1 := by
    have hx := hC.2.1.2.2 (A v)
    have hr := hC.2.1.1 (A v)
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at hr
    refine ⟨sum_nonneg fun c _ => hx _, ?_⟩
    rw [← hr]
    exact (single_le_sum (f := fun t => ∑ c, x (A v) (.inl (t,c)))
      (fun t _ => sum_nonneg fun c _ => hx _) (mem_univ j)).trans
      (le_add_of_nonneg_right (sum_nonneg fun _ _ => hx _))
  have hD (j : Fin n) : D (P.u j) :=
    ⟨.inl (j, ⟨0,hC.1.2.2.1⟩), by simp [Represents, ModParams.IsDummy, ModParams.util]⟩
  have hI (l : Fin P.interp.length) :
      Represents P (P.interp.get l) (.inr (.inl l)) := by
    simp [Represents, ModParams.IsDummy, ModParams.util]
  let L := fun j k => if P.rev j k then interpChain (P.ord j k) P.ε (P.u k) (P.u j)
                       else interpChain (P.ord j k) P.ε (P.u j) (P.u k)
  have link (j k : Fin n) (hjk : j < k) :
      |B (P.u j) - B (P.u k)| ≤ n * M ∧
      ∀ v ∈ L j k, |B (P.u j) - B v| + |B v - B (P.u k)| ≤ n * M := by
    have dom (v) (hv : v ∈ L j k) : D v := by
      have h : v ∈ P.interp := List.mem_flatMap.mpr
        ⟨j, List.mem_finRange _, List.mem_flatMap.mpr
          ⟨k, List.mem_filter.mpr ⟨List.mem_finRange _, by simp [hjk]⟩, hv⟩⟩
      obtain ⟨l,rfl⟩ := List.mem_iff_get.mp h
      exact ⟨_, hI l⟩
    have hn2 : 2 ≤ n := by omega
    have adj := fun v w (hv : D v) (hw : D w) =>
      adjacent P x α p q hC hR hn2 (rep v hv) (rep w hw)
    unfold L at dom ⊢
    by_cases h : P.rev j k = true
    · rw [if_pos h] at dom ⊢
      obtain ⟨h1,h2⟩ := pathBound (P.ord j k) P.ε (P.u k) (P.u j) B S M
        he hM (hD k) (hD j) dom hs adj
      refine ⟨(abs_sub_comm _ _).trans_le h1, ?_⟩
      intro v hv
      rw [add_comm, abs_sub_comm (B v), abs_sub_comm (B (P.u j))]
      exact h2 v hv
    · rw [if_neg h] at dom ⊢
      exact pathBound (P.ord j k) P.ε (P.u j) (P.u k) B S M
        he hM (hD j) (hD k) dom hs adj
  have originals (j k : Fin n) : |B (P.u j) - B (P.u k)| ≤ n * M := by
    rcases lt_trichotomy j k with h|h|h
    · exact (link j k h).1
    · rw [h, sub_self, abs_zero]
      positivity
    · rw [abs_sub_comm]; exact (link k j h).1
  have near (a : P.Agent) (ha : ¬ P.IsDummy a) :
      ∃ j, |P.budget x α q a - B (P.u j)| ≤ ((n:ℝ)^2 - n) * M / 2 := by
    rcases a with ⟨j,c⟩|(l|d)
    · refine ⟨j, ?_⟩
      rw [hB (P.u j) (.inl (j,c)) (by simp [Represents, ModParams.IsDummy, ModParams.util]),
        sub_self, abs_zero]
      have h : 0 ≤ (n:ℝ)^2 - n := by nlinarith
      positivity
    · rw [hB _ _ (hI l)]
      have hv : P.interp.get l ∈ P.interp := List.get_mem _ _
      unfold ModParams.interp interpVectors at hv
      obtain ⟨j, -, hv⟩ := List.mem_flatMap.mp hv
      obtain ⟨k,hk,hv⟩ := List.mem_flatMap.mp hv
      have hjk : j < k := by simpa using (List.mem_filter.mp hk).2
      have h2 : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
      have hle := (link j k hjk).2 (P.interp.get l) hv
      rw [abs_sub_comm (B (P.u j))] at hle
      have hh : (n:ℝ) * M ≤ ((n:ℝ)^2 - n) * M :=
        mul_le_mul_of_nonneg_right (by nlinarith) hM
      by_cases h : |B (P.interp.get l) - B (P.u j)| ≤ ((n:ℝ)^2 - n) * M / 2
      · exact ⟨j,h⟩
      · exact ⟨k, by linarith⟩
    · exact False.elim (ha trivial)
  obtain ⟨j,hj⟩ := near i hi
  obtain ⟨k,hk⟩ := near i' hi'
  rw [abs_sub_comm] at hk
  calc
    _ ≤ |P.budget x α q i - B (P.u j)| + |B (P.u j) - P.budget x α q i'| :=
      abs_sub_le _ _ _
    _ ≤ ((n:ℝ)^2 - n) * M / 2 + (n * M + ((n:ℝ)^2 - n) * M / 2) :=
      add_le_add hj ((abs_sub_le _ (B (P.u k)) _).trans (add_le_add (originals j k) hk))
    _ = _ := by unfold M; ring

