-- Prove2me | solution 1 for CatalanHashing.Dynamic.theorem_1_3
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-03T06:18:52.150886+00:00
-- url     : https://prove2.me/submissions/4d8d7881-e1a8-41df-bd1b-d8db9e52cecf

import Theorems.hex_31.hex_45.Thm_CatalanHashing_Dynamic_arch_deletion_recurrence
import Theorems.hex_d1.hex_9b.Thm_CatalanHashing_Dynamic_lemma_3_2
import Theorems.hex_6e.hex_70.Thm_CatalanHashing_Dynamic_lemma_3_3

open MeasureTheory CatalanHashing.Dynamic
open scoped ENNReal Classical
universe u

private noncomputable def meanCost {ι : Type u} [Fintype ι] (m : ℕ) [NeZero m] (len : ι → ℕ) (x : ι) :=
  ∫⁻ h : ι → unitInterval, (queryCost len (fun z => canonical m (h z)) (arch m len h)
    (some x) (canonical m (h x)) : ℝ≥0∞) ∂(Measure.pi fun _ => volume)

private theorem room_of_load {ι : Type*} [Fintype ι] {ε : ℝ} (hε : 0 < ε) (m : ℕ)
    [NeZero m] (len : ι → ℕ) (hl : (∑ z, (len z : ℝ)) ≤ (1 - ε) * m) : (∑ z, len z) < m := by
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have h : (∑ z, (len z : ℝ)) < m := by nlinarith [mul_pos hε hm]
  exact_mod_cast h

private theorem deleted_load {ι : Type*} [Fintype ι] (len : ι → ℕ) (y : ι) :
    (∑ z : {z : ι // z ≠ y}, (len z.val : ℝ)) ≤ ∑ z : ι, (len z : ℝ) := by
  rw [← Finset.subtype_univ (fun z : ι => z ≠ y), Finset.sum_subtype_eq_sum_filter (fun z => (len z : ℝ))]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun z _ _ => Nat.cast_nonneg _)

private theorem positive_bound (ε : ℝ) (hε : 0 < ε) (m : ℕ) [NeZero m] (n : ℕ) :
    ∀ (ι : Type u) [Fintype ι], Fintype.card ι = n → ∀ (len : ι → ℕ),
    (∀ z, 1 ≤ len z) → (∑ z, (len z : ℝ)) ≤ (1 - ε) * m →
    ∀ x : ι, meanCost m len x ≤ ENNReal.ofReal (len x / ε) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro ι inst hcard len hlen hload x
    let X := {y : ι // y ≠ x}
    let w (y : X) := (len y.val : ℝ) / m
    let b : ℝ := len x / ε
    have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
    have hb : 0 ≤ b := by dsimp [b]; positivity
    have hw (y : X) : 0 ≤ w y := by dsimp [w]; positivity
    have hi (y : X) :
        meanCost m (fun z : {z : ι // z ≠ y.val} => len z.val) ⟨x, Ne.symm y.property⟩ ≤
        ENNReal.ofReal b := by
      have hs := Fintype.card_subtype_lt (p := fun z : ι => z ≠ y.val) (x := y.val) (fun h => h rfl)
      rw [hcard] at hs
      exact ih _ hs {z : ι // z ≠ y.val} rfl (fun z => len z.val) (fun z => hlen z.val)
        ((deleted_load len y.val).trans hload) ⟨x, Ne.symm y.property⟩
    have budget : (∑ y : X, w y) ≤ 1 - ε := by
      dsimp [w]
      rw [← Finset.sum_div, div_le_iff₀ hm]
      exact (deleted_load len x).trans hload
    have balance : (len x : ℝ) + (1 - ε) * b = b := by
      dsimp [b]
      field_simp
      ring
    calc
      meanCost m len x ≤ _ := arch_deletion_recurrence m len hlen (room_of_load hε m len hload) x
      _ ≤ (len x : ℝ≥0∞) + ∑ y : X, ENNReal.ofReal (w y) * ENNReal.ofReal b := by
        exact add_le_add_right (Finset.sum_le_sum fun y _ => mul_le_mul_right (hi y) _) _
      _ = ENNReal.ofReal ((len x : ℝ) + (∑ y : X, w y) * b) := by
        rw [← Finset.sum_mul, ENNReal.ofReal_add (by positivity) (mul_nonneg (Finset.sum_nonneg (fun y _ => hw y)) hb),
          ENNReal.ofReal_mul (Finset.sum_nonneg fun y _ => hw y), ENNReal.ofReal_sum_of_nonneg (fun y _ => hw y)]
        simp
      _ ≤ ENNReal.ofReal (len x / ε) := by
        apply ENNReal.ofReal_le_ofReal
        exact (add_le_add_right (mul_le_mul_of_nonneg_right budget hb) _).trans_eq balance

private theorem distance_lt {m : ℕ} (a b : Fin m) : cdist a b < m :=
  Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)

private theorem distance_shift {m : ℕ} (a : Fin m) (j : ℕ) (hj : j < m) :
    cdist a (shift a j) = j := by
  change (((a.val + j) % m) + m - a.val) % m = j
  by_cases h : a.val + j < m
  · rw [Nat.mod_eq_of_lt h]
    have hsum : a.val + j + m - a.val = j + m := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  · have hmod : (a.val + j) % m = a.val + j - m := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by have := a.isLt; omega)]
    rw [hmod]
    have hsum : a.val + j - m + m - a.val = j := by omega
    rw [hsum, Nat.mod_eq_of_lt hj]

private theorem shift_distance {m : ℕ} (a b : Fin m) : shift a (cdist a b) = b := by
  apply Fin.ext
  change (a.val + ((b.val + m - a.val) % m)) % m = b.val
  have ha := a.isLt
  have hb := b.isLt
  by_cases h : a.val ≤ b.val
  · have hmod : (b.val + m - a.val) % m = b.val - a.val := by
      rw [Nat.mod_eq_sub_mod (by omega)]
      have hsub : b.val + m - a.val - m = b.val - a.val := by omega
      rw [hsub, Nat.mod_eq_of_lt (by omega)]
    rw [hmod, show a.val + (b.val - a.val) = b.val by omega, Nat.mod_eq_of_lt hb]
  · rw [Nat.mod_eq_of_lt (by omega : b.val + m - a.val < m)]
    rw [show a.val + (b.val + m - a.val) = b.val + m by omega]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt hb]

private theorem mem_scan {m : ℕ} (t d : Fin m) : d ∈ scanFrom t := by
  exact List.mem_map.mpr ⟨cdist t d, List.mem_range.mpr (distance_lt _ _), shift_distance _ _⟩

private theorem sorted_scan {m : ℕ} (t : Fin m) :
    (scanFrom t).Pairwise (fun a b => cdist t a < cdist t b) := by
  rw [scanFrom, List.pairwise_map]
  apply List.Pairwise.imp_of_mem (S := fun i j => cdist t (shift t i) < cdist t (shift t j))
      _ List.pairwise_lt_range
  intro i j hi hj hij
  rwa [distance_shift _ _ (List.mem_range.mp hi), distance_shift _ _ (List.mem_range.mp hj)]

private noncomputable def freeScan {m : ℕ} {ι : Type u}
    (occ : Occupancy m ι) (t : Fin m) : List (Fin m) :=
  (scanFrom t).filter (fun d => decide (occ d = none))

private theorem mem_freeScan {m : ℕ} {ι : Type u} (occ : Occupancy m ι) (t d : Fin m) :
    d ∈ freeScan occ t ↔ occ d = none := by
  simp [freeScan, mem_scan]

private theorem sorted_freeScan {m : ℕ} {ι : Type u} (occ : Occupancy m ι) (t : Fin m) :
    (freeScan occ t).Pairwise (fun a b => cdist t a < cdist t b) :=
  (sorted_scan t).filter _

private theorem mem_take_of_distance_le {m : ℕ} {ι : Type u} {occ : Occupancy m ι}
    {t d e : Fin m} {n : ℕ} (he : e ∈ (freeScan occ t).take n)
    (hd : occ d = none) (hle : cdist t d ≤ cdist t e) :
    d ∈ (freeScan occ t).take n := by
  let cells := freeScan occ t
  by_contra h
  have hmem : d ∈ cells.take n ++ cells.drop n := by
    rw [List.take_append_drop]
    exact (mem_freeScan ..).mpr hd
  have hdrop : d ∈ cells.drop n := (List.mem_append.mp hmem).resolve_left h
  have hs : (cells.take n ++ cells.drop n).Pairwise (fun a b => cdist t a < cdist t b) := by
    rw [List.take_append_drop]
    exact sorted_freeScan occ t
  exact (not_lt_of_ge hle) ((List.pairwise_append.mp hs).2.2 e he d hdrop)


private theorem home_prefix {m : ℕ} {ι : Type u} (len : ι → ℕ) (c : ι → Fin m)
    (order : List ι) (hnd : order.Nodup) :
    (∀ d x j, bottomUp len c order d = some (x,j) → x ∈ order) ∧
    ∀ x a e, bottomUp len c order a = some (x,0) → bottomUp len c order e = some (x,len x - 1) →
      cdist (c x) a ≤ cdist (c x) e ∧
      ∀ k ≤ cdist (c x) e, bottomUp len c order (shift (c x) k) ≠ none := by
  induction order using List.reverseRecOn with
  | nil => simp [bottomUp]
  | append_singleton order y ih =>
    have nd := List.nodup_append.mp hnd
    obtain ⟨oldMem, oldPrefix⟩ := ih nd.1
    let old := bottomUp len c order
    let cells := (freeScan old (c y)).take (len y)
    let new := placeItem len c old y
    have cell (d : Fin m) : new d = if d ∈ cells then some (y,cells.idxOf d) else old d := rfl
    have fresh : y ∉ order := fun hy => nd.2.2 _ hy _ (List.mem_singleton_self _) rfl
    have prev (d : Fin m) (hd : old d ≠ none) : new d ≠ none := by
      rw [cell]; split_ifs <;> simp_all
    have inserted (d : Fin m) (j : ℕ) (h : new d = some (y,j)) :
        d ∈ cells ∧ cells.idxOf d = j := by
      rw [cell] at h
      split_ifs at h with hd
      · exact ⟨hd, (Prod.mk.inj (Option.some.inj h)).2⟩
      · exact (fresh (oldMem d y j h)).elim
    have other (d : Fin m) (x : ι) (j : ℕ) (hxy : x ≠ y) (h : new d = some (x,j)) :
        old d = some (x,j) := by
      rw [cell] at h
      split_ifs at h with hd
      · exact (hxy (Prod.mk.inj (Option.some.inj h)).1.symm).elim
      · exact h
    have same : bottomUp len c (order ++ [y]) = new := by simp [new,old,bottomUp]
    rw [same]
    constructor
    · intro d x j hx
      by_cases hxy : x = y
      · simp [hxy]
      · exact List.mem_append_left _ (oldMem d x j (other d x j hxy hx))
    · intro x a e ha he
      by_cases hxy : x = y
      · subst x
        obtain ⟨ha, hi⟩ := inserted a 0 ha
        obtain ⟨he, hj⟩ := inserted e _ he
        have hs : cells.Pairwise (fun d b => cdist (c y) d < cdist (c y) b) :=
          (sorted_freeScan old (c y)).take
        constructor
        · by_cases hae : a = e
          · simp [hae]
          · have ia := List.idxOf_lt_length_of_mem ha
            have ie := List.idxOf_lt_length_of_mem he
            have hlt : cells.idxOf a < cells.idxOf e := by
              by_contra! hn
              have eq : cells.idxOf a = cells.idxOf e := by omega
              exact hae ((List.getElem_idxOf ia).symm.trans (by simpa only [eq] using List.getElem_idxOf ie))
            have hp := List.pairwise_iff_getElem.mp hs _ _ ia ie hlt
            simpa only [List.getElem_idxOf] using hp.le
        · intro k hk
          let d := shift (c y) k
          change new d ≠ none
          by_cases hd : old d = none
          · have hdist : cdist (c y) d = k := distance_shift _ _ (lt_of_le_of_lt hk (distance_lt _ _))
            have hmem : d ∈ cells := mem_take_of_distance_le he hd (hdist ▸ hk)
            simp [cell d, hmem]
          · exact prev d hd
      · obtain ⟨h1,h2⟩ := oldPrefix x a e (other a x _ hxy ha) (other e x _ hxy he)
        exact ⟨h1,fun k hk => prev _ (h2 k hk)⟩

private theorem arch_placement {m : ℕ} [NeZero m] {ι : Type u} [Fintype ι] (len : ι → ℕ)
    (hlen : ∀ x, 1 ≤ len x) (hroom : ∑ x, len x < m) (h : ι → unitInterval) :
    IsCatalanPlacement len (fun z => canonical m (h z)) (arch m len h) := by
  let order := archOrder m len h
  have perm : order.Perm (Finset.univ : Finset ι).toList := List.mergeSort_perm _ _
  have hn := perm.nodup_iff.mpr (Finset.nodup_toList _)
  have hall (x : ι) : x ∈ order := perm.mem_iff.mpr (by simp)
  obtain ⟨hp,hnest⟩ := lemma_3_3 len hlen (fun z => canonical m (h z)) order hn hall hroom
  exact ⟨hp, hnest, (home_prefix len _ order hn).2⟩

private theorem measurable_canonical (m : ℕ) [NeZero m] : Measurable (canonical m) := by
  apply measurable_to_countable'
  intro j
  have hf : Measurable fun u : unitInterval => min ⌊(m : ℝ) * (u : ℝ)⌋₊ (m-1) := by fun_prop
  convert hf (measurableSet_singleton j.val) using 1
  ext u
  exact Fin.ext_iff

private theorem canonical_uniform (m : ℕ) [NeZero m] :
    MeasurePreserving (canonical m) volume (PMF.uniformOfFintype (Fin m)).toMeasure := by
  refine ⟨measurable_canonical m, Measure.ext_of_singleton fun j => ?_⟩
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hj : ((j.val : ℝ) + 1) ≤ m := by exact_mod_cast j.isLt
  let a : unitInterval := ⟨j.val / (m : ℝ), by constructor <;> first | positivity | apply (div_le_one hm).2; linarith⟩
  let b : unitInterval := ⟨(j.val + 1 : ℝ) / m, by constructor <;> first | positivity | exact (div_le_one hm).2 hj⟩
  have hn : ∀ᵐ u : unitInterval ∂volume, u ≠ 1 := by
    simp [ae_iff]
  have same : (canonical m ⁻¹' {j}) =ᵐ[volume] Set.Ico a b := by
    filter_upwards [hn] with u hu
    have hlt : (u : ℝ) < 1 := lt_of_le_of_ne u.property.2 (fun he => hu (Subtype.ext he))
    have hnon : 0 ≤ (m : ℝ) * (u : ℝ) := mul_nonneg hm.le u.property.1
    have hf : ⌊(m : ℝ) * (u : ℝ)⌋₊ < m :=
      (Nat.floor_lt hnon).2 (by nlinarith [mul_lt_mul_of_pos_left hlt hm])
    apply propext
    change canonical m u = j ↔ (j.val : ℝ) / m ≤ u.val ∧ u.val < (j.val + 1 : ℝ) / m
    rw [Fin.ext_iff]
    change min ⌊(m : ℝ) * (u : ℝ)⌋₊ (m-1) = j.val ↔ _
    rw [min_eq_left (by omega), Nat.floor_eq_iff hnon, div_le_iff₀ hm, lt_div_iff₀ hm, mul_comm (u : ℝ) (m : ℝ)]
  rw [Measure.map_apply (measurable_canonical m) (measurableSet_singleton _), measure_congr same,
    unitInterval.volume_Ico, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformOfFintype_apply, Fintype.card_fin]
  change ENNReal.ofReal (((j.val : ℝ) + 1) / m - j.val / m) = _
  rw [← sub_div, add_sub_cancel_left, one_div, ENNReal.ofReal_inv_of_pos hm]
  simp

private theorem arch_observe {ι : Type*} [Fintype ι] (m : ℕ) [NeZero m] (len : ι → ℕ)
    {β : Type*} [MeasurableSpace β] (f : (ι → Fin m) → Occupancy m ι → β) :
    Measurable fun h : ι → unitInterval => f (fun z => canonical m (h z)) (arch m len h) := by
  let C := ι → Fin m
  let B := ι → ι → Bool
  let homes (h : ι → unitInterval) : C := fun z => canonical m (h z)
  have hc : Measurable homes := measurable_pi_lambda _ (fun z => (measurable_canonical m).comp (measurable_pi_apply z))
  have hk (x : ι) : Measurable fun h => archKey m len h x := by
    let start (v : C) : ℝ := ((runStart len v (v x)).val : ℝ)
    have hs := (measurable_of_finite start).comp hc
    let r (h : ι → unitInterval) := (m : ℝ) * (h x : ℝ) - start (homes h)
    have hr : Measurable r := (measurable_const.mul (measurable_subtype_coe.comp (measurable_pi_apply x))).sub hs
    exact (hr.add measurable_const).ite (measurableSet_lt hr measurable_const) hr
  let cmp (h : ι → unitInterval) : B := fun y z => decide (archKey m len h z ≤ archKey m len h y)
  have hb : Measurable cmp := by
    apply measurable_pi_lambda
    intro y
    apply measurable_pi_lambda
    intro z
    have hs := measurableSet_le (hk z) (hk y)
    change Measurable fun h => decide (archKey m len h z ≤ archKey m len h y)
    have e (p : Prop) [Decidable p] : (if p then true else false) = decide p := by by_cases hp : p <;> simp [hp]
    simpa only [e] using (measurable_const (a := true)).ite hs (measurable_const (a := false))
  let read (p : C × B) := f p.1 (bottomUp len p.1 ((Finset.univ : Finset ι).toList.mergeSort p.2))
  exact (measurable_of_finite read).comp (hc.prodMk hb)

/-- Theorem 1.3 (anti-Robin-Hood Catalan hashing). For `ε ∈ (0, 1)` and a static set of items in
an `m`-cell table at load at most `1 - ε`, with independent uniform hashes: ARCH stores 5 bits
of metadata per cell, a positive query for `x` has expected scan cost at most `|x|/ε`, and a
negative query (for a key with an independent uniform hash) at most `1 + 1/ε`. -/
theorem solution (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (m : ℕ) [NeZero m] {ι : Type*}
    [Fintype ι] (len : ι → ℕ) (hlen : ∀ x, 1 ≤ len x)
    (hload : (∑ x, (len x : ℝ)) ≤ (1 - ε) * m) :
    Fintype.card CellMeta ≤ 2 ^ 5 ∧
    (∀ x : ι, ∫⁻ h : ι → unitInterval,
        (queryCost len (fun y => canonical m (h y)) (arch m len h) (some x) (canonical m (h x)) :
          ℝ≥0∞) ∂(Measure.pi fun _ => volume) ≤ ENNReal.ofReal (len x / ε)) ∧
    ∫⁻ p : (ι → unitInterval) × unitInterval,
        (queryCost len (fun y => canonical m (p.1 y)) (arch m len p.1) none (canonical m p.2) :
          ℝ≥0∞) ∂((Measure.pi fun _ => volume).prod volume) ≤ ENNReal.ofReal (1 + 1 / ε) := by
  have hp := positive_bound ε hε0 m (Fintype.card ι) ι rfl len hlen hload
  refine ⟨?_, hp, ?_⟩
  · decide
  · let P : Measure (ι → unitInterval) := Measure.pi fun _ => volume
    let U := (PMF.uniformOfFintype (Fin m)).toMeasure
    let c := fun (h : ι → unitInterval) (y : ι) => canonical m (h y)
    let occ := arch m len
    let D (p : (ι → unitInterval) × Fin m) : ℝ≥0∞ := queryCost len (c p.1) (occ p.1) none p.2
    have hc (v : ι → Fin m) : MeasurableSet {h | c h = v} :=
      measurableSet_setOfPred.mpr (arch_observe m len (fun homes _ => homes = v))
    have ho (o : Occupancy m ι) : MeasurableSet {h | occ h = o} :=
      measurableSet_setOfPred.mpr (arch_observe m len (fun _ table => table = o))
    have hD : Measurable D := measurable_from_prod_countable_left (fun j =>
      arch_observe m len (fun homes table => (queryCost len homes table none j : ℝ≥0∞)))
    have hpos (x : ι) : (∫⁻ h, (queryCost len (c h) (occ h) (some x) (c h x) : ℝ≥0∞) ∂P)
        ≤ ENNReal.ofReal ((1 / ε) * len x) := by
      simpa only [one_div, div_eq_inv_mul, mul_one, meanCost, c, occ, P] using hp x
    have negative : ∫⁻ p, D p ∂(P.prod U) ≤ ENNReal.ofReal (1 + 1 / ε) :=
      lemma_3_2 len hlen P c occ hc ho (arch_placement len hlen (room_of_load hε0 m len hload))
        (1/ε) (by positivity) hpos
    exact (((MeasurePreserving.id P).prod (canonical_uniform m)).lintegral_comp hD).le.trans negative
