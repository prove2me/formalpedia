-- Prove2me | solution 1 for OnlineListLabeling.observation8_symmetric
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-03T22:48:57.275983+00:00
-- url     : https://prove2.me/submissions/d8f9dbc8-b03b-4612-a160-099e02b0ca10

import Definitions.hex_82.hex_e1.Def_OnlineListLabeling_ZenoEmbedding

open OnlineListLabeling
open scoped ENNReal

private def extendPermutation {n : ℕ} (r s : Fin (n + 1)) (e : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n + 1)) :=
  (finSuccEquiv' r).trans (e.optionCongr.trans (finSuccEquiv' s).symm)

private theorem extendPermutation_at {n : ℕ} (r s : Fin (n + 1)) (e : Equiv.Perm (Fin n)) :
    extendPermutation r s e r = s := by
  simp [extendPermutation]

private theorem extendPermutation_succAbove {n : ℕ} (r s : Fin (n + 1))
    (e : Equiv.Perm (Fin n)) (i : Fin n) :
    extendPermutation r s e (r.succAbove i) = s.succAbove (e i) := by
  simp [extendPermutation]

private noncomputable def extendPermutationEquiv {n : ℕ} (r : Fin (n + 1)) :
    Fin (n + 1) × Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin (n + 1)) :=
  Equiv.ofBijective (fun (s, e) => extendPermutation r s e) (by
    constructor
    · rintro ⟨s, e⟩ ⟨s', e'⟩ h
      have hs : s = s' := by simpa only [extendPermutation_at] using congrArg (fun p => p r) h
      subst s'
      congr 1
      ext1 i
      have hi := congrArg (fun p => p (r.succAbove i)) h
      simp only [extendPermutation_succAbove] at hi
      exact (Fin.strictMono_succAbove s).injective hi
    · intro p
      let s := p r
      let u : Equiv.Perm (Option (Fin n)) :=
        (finSuccEquiv' r).symm.trans (p.trans (finSuccEquiv' s))
      have hu : u none = none := by simp [u, s]
      have hrestore : (Equiv.removeNone u).optionCongr = u := by
        rw [map_equiv_removeNone, hu, Equiv.swap_self]
        exact one_mul _
      refine ⟨(s, Equiv.removeNone u), ?_⟩
      change extendPermutation r s (Equiv.removeNone u) = p
      unfold extendPermutation
      rw [hrestore]
      ext i
      simp [u])

private noncomputable def priorityTableEquiv {m n : ℕ} (r : Fin (n + 1)) :
    PriorityTable m (n + 1) ≃ (Fin (Nat.log2 m + 1) → Fin (n + 1)) × PriorityTable m n :=
  (Equiv.piCongrRight (fun _ => (extendPermutationEquiv r).symm)).trans
    (Equiv.arrowProdEquivProdArrow _ _ _)

private noncomputable def eraseTable {m n : ℕ} (r : Fin (n + 1)) (t : PriorityTable m (n + 1)) :
    PriorityTable m n := (priorityTableEquiv r t).2

private theorem erasedPriority {m n : ℕ} (r : Fin (n + 1)) (t : PriorityTable m (n + 1))
    (l : Fin (Nat.log2 m + 1)) (i : Fin n) :
    t l (r.succAbove i) = ((priorityTableEquiv r t).1 l).succAbove (eraseTable r t l i) := by
  let p := (extendPermutationEquiv r).symm (t l)
  have hp := congrArg (fun (e : Equiv.Perm (Fin (n + 1))) => e (r.succAbove i))
    ((extendPermutationEquiv r).apply_symm_apply (t l))
  change extendPermutation r p.1 p.2 (r.succAbove i) = t l (r.succAbove i) at hp
  rw [extendPermutation_succAbove] at hp
  exact hp.symm

private theorem uniformMapEquiv {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (e : α ≃ β) :
    (PMF.uniformOfFintype α).map e = PMF.uniformOfFintype β := by
  classical
  apply PMF.ext
  intro b
  simp only [PMF.map_apply, tsum_fintype, PMF.uniformOfFintype_apply]
  simp [show ∀ a, b = e a ↔ a = e.symm b by intro a; simp [e.eq_symm_apply, eq_comm],
    Fintype.card_congr e]

private theorem uniformMapSnd {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] :
    (PMF.uniformOfFintype (α × β)).map Prod.snd = PMF.uniformOfFintype β := by
  classical
  apply PMF.ext
  intro b
  simp only [PMF.map_apply, tsum_fintype, PMF.uniformOfFintype_apply, Fintype.card_prod,
    Nat.cast_mul, Fintype.sum_prod_type]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  have ha : (Fintype.card α : ℝ≥0∞) ≠ 0 := by positivity
  have hfinite : (Fintype.card α : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [ENNReal.mul_inv (Or.inl ha) (Or.inl hfinite), ENNReal.mul_inv_cancel_left ha hfinite]

private theorem eraseTableUniform {m n : ℕ} (r : Fin (n + 1)) :
    (PMF.uniformOfFintype (PriorityTable m (n + 1))).map (eraseTable r) =
      PMF.uniformOfFintype (PriorityTable m n) := by
  change (PMF.uniformOfFintype (PriorityTable m (n + 1))).map
    (Prod.snd ∘ priorityTableEquiv r) = _
  rw [← PMF.map_comp, uniformMapEquiv, uniformMapSnd]

private def restrictedPriority {m n : ℕ} (r : Fin (n + 1)) (t : PriorityTable m (n + 1)) :
    Priority :=
  fun level j =>
    if hj : j < n then PriorityTable.priority t level (r.succAbove ⟨j, hj⟩).val else 0

private theorem erasePriorityLt {m n : ℕ} (r : Fin (n + 1)) (t : PriorityTable m (n + 1))
    {level i j : ℕ} (hl : level < Nat.log2 m + 1) (hi : i < n) (hj : j < n) :
    restrictedPriority r t level i < restrictedPriority r t level j ↔
      PriorityTable.priority (eraseTable r t) level i < PriorityTable.priority (eraseTable r t) level j := by
  simp only [restrictedPriority, dif_pos hi, dif_pos hj, PriorityTable.priority, dif_pos hl,
    dif_pos (Fin.isLt (r.succAbove ⟨i, hi⟩)), dif_pos (Fin.isLt (r.succAbove ⟨j, hj⟩))]
  change (t ⟨level, hl⟩ (r.succAbove ⟨i, hi⟩)).val < (t ⟨level, hl⟩ (r.succAbove ⟨j, hj⟩)).val ↔ _
  rw [erasedPriority r t ⟨level, hl⟩ ⟨i, hi⟩, erasedPriority r t ⟨level, hl⟩ ⟨j, hj⟩]
  exact (Fin.strictMono_succAbove _).lt_iff_lt

private theorem candidateLtCount {s : Subproblem} {n j : ℕ} {ε : ℝ}
    (hj : j ∈ s.candidates n ε) : j < s.count := by
  unfold Subproblem.candidates at hj
  exact List.mem_range.mp (List.mem_filter.mp hj).1

private theorem foldPreserves {P : ℕ → Prop} (score : ℕ → ℕ) :
    ∀ (xs : List ℕ) (best : ℕ), P best → (∀ j ∈ xs, P j) →
      P (xs.foldl (fun a j => if score j < score a then j else a) best) := by
  intro xs
  induction xs with
  | nil => intro _ h _; exact h
  | cons j js ih =>
      intro best hbest hjs
      rw [List.foldl_cons]
      apply ih
      · split
        · exact hjs j (by simp)
        · exact hbest
      · exact fun i hi => hjs i (List.mem_cons_of_mem _ hi)

private theorem pivotMem (s : Subproblem) (n : ℕ) (ε : ℝ) (priority : Priority)
    (h : ¬ (s.candidates n ε).length ≤ 4) :
    let cs := s.candidates n ε
    let score := fun j => priority s.level (s.firstRank + j)
    cs.foldl (fun best j => if score j < score best then j else best) (cs.headD 0) ∈ cs := by
  dsimp only
  apply foldPreserves
  · cases hcs : s.candidates n ε with
    | nil => simp [hcs] at h
    | cons x xs => simp
  · exact fun _ hx => hx

private theorem candidatesLengthLe (s : Subproblem) (n : ℕ) (ε : ℝ) :
    (s.candidates n ε).length ≤ s.count := by
  unfold Subproblem.candidates
  simpa using List.length_filter_le _ (List.range s.count)

private theorem splitCountsFit (m n : ℕ) (ε : ℝ) (hn : 2 ≤ n)
    (hcap : (1 + ε) * (n : ℝ) ≤ m) (s : Subproblem) (j : ℕ) (hj : j ∈ s.candidates n ε) :
    j + 1 ≤ m / 2 ^ (s.level + 1) ∧ s.count - (j + 1) ≤ m / 2 ^ (s.level + 1) := by
  let D : ℝ := (n : ℝ) / 2 ^ s.level
  let α : ℝ := s.slack n ε
  let k := j + 1
  have hk : k ≤ s.count := candidateLtCount hj
  have hnpos : 0 < n := by omega
  have hD : 0 < D := by dsimp [D]; positivity
  have hlog : 1 ≤ logCost n := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2)
      (show (2 : ℝ) ≤ n by exact_mod_cast hn)
    rwa [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at h
  have hL : 1 ≤ Real.sqrt (logCost n) := Real.le_sqrt_of_sq_le (by simpa using hlog)
  have hLpos : 0 < Real.sqrt (logCost n) := by linarith
  unfold Subproblem.candidates at hj
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hj
  have hwindow : |(k : ℝ) - (s.count : ℝ) / 2| ≤ D * α / Real.sqrt (logCost n) := by
    apply abs_le.mpr
    push_cast [k]
    constructor <;> linarith only [hj.2.1, hj.2.2]
  have hα : 0 ≤ α := by
    by_contra! hneg
    have hrad := div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hD hneg) hLpos
    exact (not_lt_of_ge ((abs_nonneg _).trans hwindow)) hrad
  have hradius : |(k : ℝ) - (s.count : ℝ) / 2| ≤ D * α :=
    hwindow.trans (div_le_self (mul_nonneg hD.le hα) hL)
  have hcount : (s.count : ℝ) = D * s.density n := by
    change (s.count : ℝ) = D * ((s.count : ℝ) / D)
    field_simp
  have hmargin : α = ε / 2 - |s.density n - 1| := rfl
  have hc : (s.count : ℝ) / 2 + D * α ≤ (1 + ε) * (D / 2) := by
    rw [hcount, hmargin]
    nlinarith [mul_nonneg hD.le (abs_nonneg (s.density n - 1)),
      mul_le_mul_of_nonneg_left (le_abs_self (s.density n - 1)) hD.le]
  have hfinish (b : ℕ) (hb : (b : ℝ) ≤ (1 + ε) * (D / 2)) :
      b ≤ m / 2 ^ (s.level + 1) := by
    have hden : (n : ℝ) / 2 ^ (s.level + 1) = D / 2 := by rw [pow_succ, div_div]
    rw [← hden, ← mul_div_assoc] at hb
    have hb' := (le_div_iff₀ (show 0 < (2 : ℝ) ^ (s.level + 1) by positivity)).1 hb
    exact (Nat.le_div_iff_mul_le (by positivity)).2 (by exact_mod_cast hb'.trans hcap)
  refine ⟨hfinish k ?_, hfinish (s.count - k) ?_⟩
  · linarith [(abs_le.mp hradius).2]
  · rw [Nat.cast_sub hk]
    linarith [(abs_le.mp hradius).1]

private def ValidSlots (t : ZenoTree) : Prop :=
  (∀ j < t.root.count, t.root.firstSlot ≤ t.slot j ∧ t.slot j < t.root.firstSlot + t.root.width) ∧
    StrictMonoOn t.slot (Set.Iio t.root.count)

private theorem validLeaf (s : Subproblem) (hfit : s.count ≤ s.width) :
    ValidSlots (.leaf s) := by
  constructor
  · intro j hj
    change s.firstSlot ≤ s.firstSlot + j * s.width / s.count ∧
      s.firstSlot + j * s.width / s.count < s.firstSlot + s.width
    refine ⟨Nat.le_add_right _ _, Nat.add_lt_add_left ?_ _⟩
    have hw : 0 < s.width := lt_of_lt_of_le (Nat.zero_lt_of_lt hj) hfit
    have h := Nat.mul_lt_mul_of_pos_right hj hw
    exact (Nat.div_lt_iff_lt_mul (Nat.zero_lt_of_lt hj)).2 (by simpa only [Nat.mul_comm] using h)
  · intro i hi j hj hij
    have hj' : j < s.count := hj
    have hcount := Nat.zero_lt_of_lt hj'
    change s.firstSlot + i * s.width / s.count < s.firstSlot + j * s.width / s.count
    apply Nat.add_lt_add_left
    apply (Nat.le_div_iff_mul_le hcount).2
    calc
      (i * s.width / s.count + 1) * s.count ≤ i * s.width + s.count := by
        rw [Nat.add_mul, one_mul]
        exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
      _ ≤ (i + 1) * s.width := by rw [Nat.add_mul, one_mul]; omega
      _ ≤ j * s.width := Nat.mul_le_mul_right _ hij

private theorem buildRoot (n : ℕ) (ε : ℝ) (priority : Priority) (fuel : ℕ)
    (s : Subproblem) : (buildZenoTree n ε priority fuel s).root = s := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
      rw [buildZenoTree]
      split <;> rfl

private theorem validBranch (s : Subproblem) (k w : ℕ) (l r : ZenoTree)
    (hl : ValidSlots l) (hr : ValidSlots r) (hk : k ≤ s.count) (hw : w ≤ s.width)
    (hlCount : l.root.count = k) (hrCount : r.root.count = s.count - k)
    (hlFirst : l.root.firstSlot = s.firstSlot) (hrFirst : r.root.firstSlot = s.firstSlot + w)
    (hlWidth : l.root.width = w) (hrWidth : r.root.width = s.width - w) :
    ValidSlots (.branch s k l r) := by
  have hleft (j) (hj : j < k) : s.firstSlot ≤ l.slot j ∧ l.slot j < s.firstSlot + w := by
    simpa only [hlFirst, hlWidth] using hl.1 j (by rwa [hlCount])
  have hright (j) (hj : j < s.count - k) :
      s.firstSlot + w ≤ r.slot j ∧ r.slot j < s.firstSlot + s.width := by
    have h := hr.1 j (by rwa [hrCount])
    rw [hrFirst, hrWidth] at h
    omega
  constructor
  · intro j hj
    have hj' : j < s.count := hj
    change s.firstSlot ≤ (if j < k then l.slot j else r.slot (j - k)) ∧
      (if j < k then l.slot j else r.slot (j - k)) < s.firstSlot + s.width
    by_cases h : j < k
    · rw [if_pos h]
      have := hleft j h
      omega
    · rw [if_neg h]
      have := hright (j - k) (by omega)
      omega
  · intro i hi j hj hij
    have hj' : j < s.count := hj
    change (if i < k then l.slot i else r.slot (i - k)) <
      (if j < k then l.slot j else r.slot (j - k))
    by_cases h : j < k
    · rw [if_pos (hij.trans h), if_pos h]
      exact hl.2 (by show i < l.root.count; omega) (by show j < l.root.count; omega) hij
    · rw [if_neg h]
      by_cases hi' : i < k
      · rw [if_pos hi']
        exact (hleft i hi').2.trans_le (hright (j - k) (by omega)).1
      · rw [if_neg hi']
        exact hr.2 (by show i - k < r.root.count; omega)
          (by show j - k < r.root.count; omega) (by omega)

private theorem buildValid (m n : ℕ) (ε : ℝ) (p : Priority)
    (hcap : (1 + ε) * (n : ℝ) ≤ m) :
    ∀ (fuel : ℕ) (s : Subproblem), s.firstRank + s.count ≤ n →
      m / 2 ^ s.level ≤ s.width → s.count ≤ s.width →
      ValidSlots (buildZenoTree n ε p fuel s) := by
  intro fuel
  induction fuel with
  | zero => exact fun s _ _ hfit => validLeaf s hfit
  | succ fuel ih =>
      intro s hrank hwidth hfit
      let cs := s.candidates n ε
      let score := fun j => p s.level (s.firstRank + j)
      let j := cs.foldl (fun best j => if score j < score best then j else best) (cs.headD 0)
      let k := j + 1
      let w := s.width / 2
      let sl : Subproblem := ⟨s.level + 1, s.firstRank, k, s.firstSlot, w⟩
      let sr : Subproblem := ⟨s.level + 1, s.firstRank + k, s.count - k,
        s.firstSlot + w, s.width - w⟩
      let l := buildZenoTree n ε p fuel sl
      let r := buildZenoTree n ε p fuel sr
      change ValidSlots (if cs.length ≤ 4 then .leaf s else .branch s k l r)
      by_cases hstop : cs.length ≤ 4
      · rw [if_pos hstop]
        exact validLeaf s hfit
      · rw [if_neg hstop]
        have hj : j ∈ cs := pivotMem s n ε p hstop
        have hk : k ≤ s.count := candidateLtCount hj
        have hcs := candidatesLengthLe s n ε
        have hn : 2 ≤ n := by change ¬ cs.length ≤ 4 at hstop; change cs.length ≤ s.count at hcs; omega
        obtain ⟨hlfit, hrfit⟩ := splitCountsFit m n ε hn hcap s j hj
        have hw : m / 2 ^ (s.level + 1) ≤ w := by
          rw [pow_succ, ← Nat.div_div_eq_div_mul]
          exact Nat.div_le_div_right hwidth
        have hwright : w ≤ s.width - w := by dsimp [w]; omega
        have hleft : ValidSlots l :=
          ih sl (by change s.firstRank + k ≤ n; omega) hw (hlfit.trans hw)
        have hright : ValidSlots r :=
          ih sr (by change s.firstRank + k + (s.count - k) ≤ n; omega)
            (hw.trans hwright) (hrfit.trans (hw.trans hwright))
        have hl : l.root = sl := buildRoot n ε p fuel sl
        have hr : r.root = sr := buildRoot n ε p fuel sr
        exact validBranch s k w l r hleft hright hk (by dsimp [w]; omega)
          (by rw [hl]) (by rw [hr]) (by rw [hl]) (by rw [hr]) (by rw [hl]) (by rw [hr])

private noncomputable def canonicalLayout (m n : ℕ) (ε : ℝ) (p : Priority) (hε : 0 < ε)
    (hcap : (1 + ε) * (n : ℝ) ≤ m) : Layout m n := by
  let t := zenoTree m n ε p
  let s : Subproblem := ⟨0, 0, n, 0, m⟩
  have hn : n ≤ m := by
    have h : (n : ℝ) ≤ m := by nlinarith [mul_nonneg hε.le (Nat.cast_nonneg n)]
    exact_mod_cast h
  have hv : ValidSlots t := buildValid m n ε p hcap _ s (by simp [s]) (by simp [s]) hn
  have hroot : t.root = s := buildRoot n ε p _ s
  refine OrderEmbedding.ofStrictMono (fun j => ⟨t.slot j.val, ?_⟩) ?_
  · have hj : j.val < t.root.count := by rw [hroot]; exact j.isLt
    simpa [hroot, s] using (hv.1 j.val hj).2
  · intro i j hij
    exact hv.2 (by show i.val < t.root.count; rw [hroot]; exact i.isLt)
      (by show j.val < t.root.count; rw [hroot]; exact j.isLt) hij

private theorem foldCompareCongr (f g : ℕ → ℕ) (P : ℕ → Prop)
    (hcmp : ∀ i j, P i → P j → (f i < f j ↔ g i < g j)) :
    ∀ (xs : List ℕ) (best : ℕ), P best → (∀ x ∈ xs, P x) →
      xs.foldl (fun a x => if f x < f a then x else a) best =
        xs.foldl (fun a x => if g x < g a then x else a) best := by
  intro xs
  induction xs with
  | nil => intros; rfl
  | cons x xs ih =>
      intro best hbest hxs
      have hx := hxs x (by simp)
      have ht : ∀ y ∈ xs, P y := fun y hy => hxs y (List.mem_cons_of_mem _ hy)
      rw [List.foldl_cons, List.foldl_cons]
      have hc := hcmp x best hx hbest
      by_cases h : f x < f best
      · rw [if_pos h, if_pos (hc.mp h)]
        exact ih x hx ht
      · rw [if_neg h, if_neg (fun h' => h (hc.mpr h'))]
        exact ih best hbest ht

private theorem buildPriorityCongr (n L : ℕ) (ε : ℝ) (p p' : Priority)
    (hcmp : ∀ l < L, ∀ i < n, ∀ j < n, p l i < p l j ↔ p' l i < p' l j) :
    ∀ (fuel : ℕ) (s : Subproblem), s.level + fuel ≤ L → s.firstRank + s.count ≤ n →
      buildZenoTree n ε p fuel s = buildZenoTree n ε p' fuel s := by
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ fuel ih =>
      intro s hlevel hrank
      let cs := s.candidates n ε
      let score := fun j => p s.level (s.firstRank + j)
      let score' := fun j => p' s.level (s.firstRank + j)
      let step := fun (f : ℕ → ℕ) a j => if f j < f a then j else a
      let root := fun (pr : Priority) (j : ℕ) =>
        let k := j + 1
        let w := s.width / 2
        let sl : Subproblem := ⟨s.level + 1, s.firstRank, k, s.firstSlot, w⟩
        let sr : Subproblem := ⟨s.level + 1, s.firstRank + k, s.count - k,
          s.firstSlot + w, s.width - w⟩
        ZenoTree.branch s k (buildZenoTree n ε pr fuel sl) (buildZenoTree n ε pr fuel sr)
      change (if cs.length ≤ 4 then .leaf s else root p (cs.foldl (step score) (cs.headD 0))) =
        (if cs.length ≤ 4 then .leaf s else root p' (cs.foldl (step score') (cs.headD 0)))
      by_cases hstop : cs.length ≤ 4
      · rw [if_pos hstop, if_pos hstop]
      · rw [if_neg hstop, if_neg hstop]
        have hvalid (j) (hj : j ∈ cs) : j < s.count := candidateLtCount hj
        have hhead : cs.headD 0 ∈ cs := by
          cases hcs : cs with
          | nil => simp [hcs] at hstop
          | cons j js => simp
        have hon (i j) (hi : i ∈ cs) (hj : j ∈ cs) : score i < score j ↔ score' i < score' j :=
          hcmp s.level (by omega) (s.firstRank + i) (by have := hvalid i hi; omega)
            (s.firstRank + j) (by have := hvalid j hj; omega)
        have hpivot : cs.foldl (step score) (cs.headD 0) = cs.foldl (step score') (cs.headD 0) :=
          foldCompareCongr score score' (fun j => j ∈ cs) hon cs (cs.headD 0) hhead fun _ hx => hx
        rw [← hpivot]
        let j := cs.foldl (step score) (cs.headD 0)
        have hk : j + 1 ≤ s.count := candidateLtCount (pivotMem s n ε p hstop)
        dsimp only [root]
        rw [ih _ (by change s.level + 1 + fuel ≤ L; omega)
            (by change s.firstRank + (j + 1) ≤ n; omega),
          ih _ (by change s.level + 1 + fuel ≤ L; omega)
            (by change s.firstRank + (j + 1) + (s.count - (j + 1)) ≤ n; omega)]

private theorem canonicalLayoutErase {m n : ℕ} (ε : ℝ) (r : Fin (n + 1))
    (t : PriorityTable m (n + 1)) (hε : 0 < ε) (hcap : (1 + ε) * (n : ℝ) ≤ m) :
    canonicalLayout m n ε (restrictedPriority r t) hε hcap =
      canonicalLayout m n ε (PriorityTable.priority (eraseTable r t)) hε hcap := by
  have htree : zenoTree m n ε (restrictedPriority r t) =
      zenoTree m n ε (PriorityTable.priority (eraseTable r t)) := by
    unfold zenoTree
    apply buildPriorityCongr n (Nat.log2 m + 1) ε (restrictedPriority r t)
      (PriorityTable.priority (eraseTable r t))
    · exact fun _ hl _ hi _ hj => erasePriorityLt r t hl hi hj
    · simp
    · simp
  ext i
  change (zenoTree m n ε (restrictedPriority r t)).slot i.val =
    (zenoTree m n ε (PriorityTable.priority (eraseTable r t))).slot i.val
  rw [htree]

private theorem capacityAt {m n : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hn : n ≤ denseCeiling m ε) : (1 + ε) * (n : ℝ) ≤ m := by
  have hd : (denseCeiling m ε : ℝ) ≤ (m : ℝ) / (1 + ε) := Nat.floor_le (by positivity)
  simpa only [mul_comm] using (le_div_iff₀ (show 0 < 1 + ε by linarith)).1
    ((Nat.cast_le.mpr hn).trans hd)

private noncomputable def zenoMarginal (m n : ℕ) (ε : ℝ) (hε : 0 < ε)
    (hn : n ≤ denseCeiling m ε) : PMF (Layout m n) :=
  (PMF.uniformOfFintype (PriorityTable m n)).map fun t =>
    canonicalLayout m n ε (PriorityTable.priority t) hε (capacityAt hε hn)

private noncomputable def zenoTypedPair {m n : ℕ} (ε : ℝ) (hε : 0 < ε)
    (hn : n + 1 ≤ denseCeiling m ε) (r : Fin (n + 1)) (t : PriorityTable m (n + 1)) :
    Layout m n × Layout m (n + 1) :=
  (canonicalLayout m n ε (restrictedPriority r t) hε (capacityAt hε ((Nat.le_succ n).trans hn)),
    canonicalLayout m (n + 1) ε (PriorityTable.priority t) hε (capacityAt hε hn))

private noncomputable def zenoCoupling (m n : ℕ) (ε : ℝ) (hε : 0 < ε)
    (hn : n + 1 ≤ denseCeiling m ε) (r : Fin (n + 1)) :
    Coupling (zenoMarginal m n ε hε ((Nat.le_succ n).trans hn))
      (zenoMarginal m (n + 1) ε hε hn) where
  joint := (PMF.uniformOfFintype (PriorityTable m (n + 1))).map (zenoTypedPair ε hε hn r)
  fst_law := by
    rw [PMF.map_comp]
    let f : PriorityTable m n → Layout m n := fun t =>
      canonicalLayout m n ε (PriorityTable.priority t) hε (capacityAt hε ((Nat.le_succ n).trans hn))
    have hcomp : Prod.fst ∘ zenoTypedPair ε hε hn r = f ∘ eraseTable r := by
      funext t
      exact canonicalLayoutErase ε r t hε (capacityAt hε ((Nat.le_succ n).trans hn))
    rw [hcomp, ← PMF.map_comp, eraseTableUniform]
    rfl
  snd_law := by
    rw [PMF.map_comp]
    rfl

theorem solution (m : ℕ) (ε : ℝ) (hε : 0 < ε) (_hε₁ : ε < 1) :
    ∃ A : HistoryIndependent m (denseCeiling m ε),
      A.symmetric ∧ Realizes A (fun n r => zenoLaw m n ε r) := by
  let A : HistoryIndependent m (denseCeiling m ε) :=
    ⟨fun n => zenoMarginal m n ε hε, fun n => zenoCoupling m n ε hε,
      fun n => zenoCoupling m n ε hε⟩
  refine ⟨A, fun _ _ _ => rfl, ?_⟩
  intro n hn r
  change (zenoCoupling m n ε hε hn r).joint.map toRawPair = zenoLaw m n ε r
  unfold zenoCoupling
  rw [PMF.map_comp]
  rfl
