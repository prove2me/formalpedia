-- Prove2me | solution 1 for CatalanHashing.Dynamic.arch_deletion_recurrence
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-03T06:32:57.001518+00:00
-- url     : https://prove2.me/submissions/43c10111-e086-4b52-b9f8-578cd57b872c

import Theorems.hex_6e.hex_70.Thm_CatalanHashing_Dynamic_lemma_3_3

/-! A positive ARCH scan ends at the first prefix that contains enough cells for its
qualifying arrivals. This characterization lets us compare deletion tables through
their arrivals, even when deleting an item splits a run or changes its priority order. -/

open MeasureTheory CatalanHashing.Dynamic
open scoped ENNReal Classical
namespace ARCHDeletion
universe u
theorem distance_lt {m : ℕ} (a b : Fin m) : cdist a b < m :=
  Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)

theorem distance_shift {m : ℕ} (a : Fin m) (j : ℕ) (hj : j < m) :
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

theorem shift_distance {m : ℕ} (a b : Fin m) : shift a (cdist a b) = b := by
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

theorem shift_shift {m : ℕ} (t : Fin m) (i j : ℕ) :
    shift (shift t i) j = shift t (i + j) := by
  apply Fin.ext
  change (((t.val + i) % m) + j) % m = (t.val + (i + j)) % m
  rw [Nat.mod_add_mod, Nat.add_assoc]

/-- Express a cyclic distance in the coordinates of a cut at `t`. -/
theorem distance_from_cut {m : ℕ} (t a b : Fin m) :
    cdist a b =
      if cdist t a ≤ cdist t b then cdist t b - cdist t a
      else m + cdist t b - cdist t a := by
  let i := cdist t a
  let j := cdist t b
  have hi : i < m := distance_lt _ _
  have hj : j < m := distance_lt _ _
  change cdist a b = if i ≤ j then j - i else m + j - i
  by_cases h : i ≤ j
  · simp only [if_pos h]
    have he : shift a (j - i) = b := by
      calc
        shift a (j - i) = shift (shift t i) (j - i) := by rw [show shift t i = a from shift_distance _ _]
        _ = shift t j := by rw [shift_shift, show i + (j - i) = j by omega]
        _ = b := shift_distance _ _
    rw [← he, distance_shift _ _ (by omega)]
  · simp only [if_neg h]
    have he : shift a (m + j - i) = b := by
      calc
        shift a (m + j - i) = shift (shift t i) (m + j - i) := by
          rw [show shift t i = a from shift_distance _ _]
        _ = shift t (j + m) := by rw [shift_shift, show i + (m + j - i) = j + m by omega]
        _ = shift t j := by
          apply Fin.ext
          change (t.val + (j + m)) % m = (t.val + j) % m
          rw [← Nat.add_assoc, Nat.add_mod_right]
        _ = b := shift_distance _ _
    rw [← he, distance_shift _ _ (by omega)]

theorem distance_self {m : ℕ} (t : Fin m) : cdist t t = 0 := by
  have ht := t.isLt
  simp [cdist, show t.val + m - t.val = m by omega]

theorem distance_eq_zero {m : ℕ} {t d : Fin m} (h : cdist t d = 0) : d = t := by
  rw [← shift_distance t d, h]
  apply Fin.ext
  simp [shift, Nat.mod_eq_of_lt t.isLt]

theorem mem_scan {m : ℕ} (t d : Fin m) : d ∈ scanFrom t := by
  exact List.mem_map.mpr ⟨cdist t d, List.mem_range.mpr (distance_lt _ _), shift_distance _ _⟩

theorem sorted_scan {m : ℕ} (t : Fin m) :
    (scanFrom t).Pairwise (fun a b => cdist t a < cdist t b) := by
  rw [scanFrom, List.pairwise_map]
  apply List.Pairwise.imp_of_mem (S := fun i j => cdist t (shift t i) < cdist t (shift t j))
      _ List.pairwise_lt_range
  intro i j hi hj hij
  rwa [distance_shift _ _ (List.mem_range.mp hi), distance_shift _ _ (List.mem_range.mp hj)]

noncomputable def freeScan {m : ℕ} {ι : Type u}
    (occ : Occupancy m ι) (t : Fin m) : List (Fin m) :=
  (scanFrom t).filter (fun d => decide (occ d = none))

theorem mem_freeScan {m : ℕ} {ι : Type u} (occ : Occupancy m ι) (t d : Fin m) :
    d ∈ freeScan occ t ↔ occ d = none := by
  simp [freeScan, mem_scan]

theorem sorted_freeScan {m : ℕ} {ι : Type u} (occ : Occupancy m ι) (t : Fin m) :
    (freeScan occ t).Pairwise (fun a b => cdist t a < cdist t b) :=
  (sorted_scan t).filter _

theorem mem_take_of_distance_le {m : ℕ} {ι : Type u} {occ : Occupancy m ι}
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


theorem home_prefix {m : ℕ} {ι : Type u} (len : ι → ℕ) (c : ι → Fin m)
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

theorem arch_placement {m : ℕ} [NeZero m] {ι : Type u} [Fintype ι] (len : ι → ℕ)
    (hlen : ∀ x, 1 ≤ len x) (hroom : ∑ x, len x < m) (h : ι → unitInterval) :
    IsCatalanPlacement len (fun z => canonical m (h z)) (arch m len h) := by
  let order := archOrder m len h
  have perm : order.Perm (Finset.univ : Finset ι).toList := List.mergeSort_perm _ _
  have hn := perm.nodup_iff.mpr (Finset.nodup_toList _)
  have hall (x : ι) : x ∈ order := perm.mem_iff.mpr (by simp)
  obtain ⟨hp,hnest⟩ := lemma_3_3 len hlen (fun z => canonical m (h z)) order hn hall hroom
  exact ⟨hp, hnest, (home_prefix len _ order hn).2⟩

theorem measurable_canonical (m : ℕ) [NeZero m] : Measurable (canonical m) := by
  apply measurable_to_countable'
  intro j
  have hf : Measurable fun u : unitInterval => min ⌊(m : ℝ) * (u : ℝ)⌋₊ (m-1) := by fun_prop
  convert hf (measurableSet_singleton j.val) using 1
  ext u
  exact Fin.ext_iff

theorem canonical_uniform (m : ℕ) [NeZero m] :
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

theorem arch_observe {ι : Type*} [Fintype ι] (m : ℕ) [NeZero m] (len : ι → ℕ)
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

theorem before_end {m : ℕ} {ι : Type*} {len : ι → ℕ} (hlen : ∀ x, 1 ≤ len x)
    {c : ι → Fin m} {occ : Occupancy m ι} (h : IsCatalanPlacement len c occ)
    {x : ι} {d e : Fin m} {i : ℕ} (hd : occ d = some (x,i))
    (he : occ e = some (x,len x - 1)) : cdist (c x) d ≤ cdist (c x) e := by
  obtain ⟨a,ha,_⟩ := h.1.2.1 x 0 (hlen x)
  have hi := h.1.1 d x i hd
  by_cases hl : i = len x - 1
  · subst i
    rw [(h.1.2.1 x _ hi).unique hd he]
  · have hde := h.1.2.2 x i _ a d e ha hd he (by omega)
    have hae := (h.2.2 x a e ha he).1
    rw [distance_from_cut (c x) a e, if_pos hae, distance_from_cut (c x) a d] at hde
    have := distance_lt (c x) e
    split at hde <;> omega


end ARCHDeletion

open MeasureTheory CatalanHashing.Dynamic
open scoped Classical ENNReal
namespace ARCHDeletion
universe u

variable {m : ℕ} {ι : Type u} [Fintype ι]

noncomputable def mass (len : ι → ℕ) (p : ι → Prop) : ℕ :=
  ∑ x ∈ Finset.univ.filter p, len x

noncomputable def words (len : ι → ℕ) (p : ι → Prop) : Finset (Σ _ : ι, ℕ) :=
  (Finset.univ.filter p).sigma fun x => Finset.range (len x)

@[simp] theorem word_mem {len : ι → ℕ} {p : ι → Prop} (x : ι) (j : ℕ) :
    Sigma.mk x j ∈ words len p ↔ p x ∧ j < len x := by simp [words]

theorem words_card (len : ι → ℕ) (p : ι → Prop) : (words len p).card = mass len p := by
  simp [words,mass,Finset.card_sigma]

/-- If all words of the selected items lie in a cell set, that set can hold their total length. -/
theorem mass_le_cells {len : ι → ℕ} {occ : Occupancy m ι} (hp : IsPlacement len occ)
    (p : ι → Prop) (s : Finset (Fin m))
    (inc : ∀ x j d, p x → occ d = some (x,j) → d ∈ s) : mass len p ≤ s.card := by
  rw [← words_card]
  let W := words len p
  have mem (w : ↥W) : p w.val.1 ∧ w.val.2 < len w.val.1 := (word_mem ..).mp w.property
  let loc (w : ↥W) := (hp.2.1 w.val.1 w.val.2 (mem w).2).choose
  have spec (w : ↥W) : occ (loc w) = some (w.val.1,w.val.2) := (hp.2.1 _ _ (mem w).2).choose_spec.1
  let f (w : ↥W) : ↥s := ⟨loc w, inc _ _ _ (mem w).1 (spec w)⟩
  have hinj : Function.Injective f := by
    intro w v hv
    have he : loc w = loc v := congrArg Subtype.val hv
    have hh := spec w
    rw [he,spec v] at hh
    obtain ⟨h1,h2⟩ := Prod.mk.inj (Option.some.inj hh)
    exact Subtype.ext (Sigma.ext h1.symm (heq_of_eq h2.symm))
  simpa [W] using Fintype.card_le_of_injective f hinj

/-- Count in the opposite direction by taking the unique word stored at each selected cell. -/
theorem cells_le_mass {len : ι → ℕ} {occ : Occupancy m ι} (hp : IsPlacement len occ)
    (p : ι → Prop) (s : Finset (Fin m))
    (inc : ∀ d ∈ s, ∃ x j, occ d = some (x,j) ∧ p x) : s.card ≤ mass len p := by
  rw [← words_card]
  let word (d : ↥s) : Σ _ : ι, ℕ := ⟨(inc d.val d.property).choose, (inc d.val d.property).choose_spec.choose⟩
  have spec (d : ↥s) : occ d.val = some ((word d).1, (word d).2) ∧ p (word d).1 :=
    (inc d.val d.property).choose_spec.choose_spec
  let f (d : ↥s) : ↥(words len p) := ⟨word d, (word_mem ..).mpr ⟨(spec d).2,hp.1 _ _ _ (spec d).1⟩⟩
  have hinj : Function.Injective f := by
    intro d e he
    have h1 := (spec d).1
    have h2 := (spec e).1
    have hw : word d = word e := congrArg Subtype.val he
    rw [← hw] at h2
    exact Subtype.ext ((hp.2.1 _ _ (hp.1 _ _ _ h1)).unique h1 h2)
  simpa using Fintype.card_le_of_injective f hinj

noncomputable def arc (q : Fin m) (n : ℕ) := (Finset.range n).image (shift q)

theorem arc_card (q : Fin m) {n : ℕ} (hn : n ≤ m) : (arc q n).card = n := by
  rw [arc, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj eq
  have a := distance_shift q i (lt_of_lt_of_le (Finset.mem_range.mp hi) hn)
  have b := distance_shift q j (lt_of_lt_of_le (Finset.mem_range.mp hj) hn)
  rw [eq,b] at a
  exact a.symm

theorem arc_mem (q d : Fin m) {n : ℕ} (hn : n ≤ m) : d ∈ arc q n ↔ cdist q d < n := by
  constructor
  · rintro hd
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hd
    have h := Finset.mem_range.mp hk
    simpa [distance_shift q k (h.trans_le hn)] using h
  · intro h
    exact Finset.mem_image.mpr ⟨_,Finset.mem_range.mpr h,shift_distance q d⟩

theorem global_gap {len : ι → ℕ} {occ : Occupancy m ι} (hp : IsPlacement len occ)
    (room : ∑ x, len x < m) : ∃ z, occ z = none := by
  by_contra! h
  have b := cells_le_mass hp (fun _ => True) Finset.univ (by
    intro d _
    obtain ⟨⟨x,j⟩,hd⟩ := Option.ne_none_iff_exists'.mp (h d)
    exact ⟨x,j,hd,trivial⟩)
  simp [mass] at b
  omega

theorem word_path {len : ι → ℕ} (hlen : ∀ x, 1 ≤ len x) {c : ι → Fin m} {occ : Occupancy m ι}
    (hp : IsCatalanPlacement len c occ) {x : ι} {d : Fin m} {j : ℕ} (hd : occ d = some (x,j)) :
    ∀ s, cdist (c x) s ≤ cdist (c x) d → occ s ≠ none := by
  obtain ⟨e,he,_⟩ := hp.1.2.1 x (len x - 1) (by have := hlen x; omega)
  obtain ⟨a,ha,_⟩ := hp.1.2.1 x 0 (hlen x)
  intro s hs
  simpa [shift_distance] using (hp.2.2 x a e ha he).2 (cdist (c x) s) (hs.trans (before_end hlen hp hd he))

theorem cut_word {len : ι → ℕ} (hlen : ∀ x, 1 ≤ len x) {c : ι → Fin m} {occ : Occupancy m ι}
    (hp : IsCatalanPlacement len c occ) {z d : Fin m} (hz : occ z = none) {x : ι} {j : ℕ}
    (hd : occ d = some (x,j)) : 0 < cdist z (c x) ∧ cdist z (c x) ≤ cdist z d := by
  have hn : ¬ cdist (c x) z ≤ cdist (c x) d := fun h => word_path hlen hp hd z h hz
  rw [distance_from_cut z (c x) z, distance_self, distance_from_cut z (c x) d] at hn
  split at hn <;> split at hn <;> omega

end ARCHDeletion

open MeasureTheory CatalanHashing.Dynamic
open scoped Classical ENNReal
namespace ARCHDeletion
universe u

variable {m : ℕ} {ι : Type u} [Fintype ι]

theorem mass_filter (len : ι → ℕ) (p : ι → Prop) [DecidablePred p] :
    mass len p = ∑ x ∈ Finset.univ.filter p, len x := by
  unfold mass
  congr 1
  ext x
  simp

omit [Fintype ι] in
theorem previous_gap {occ : Occupancy m ι} (gap : ∃ z, occ z = none) (d : Fin m) :
    ∃ z, occ z = none ∧ ∀ s, 0 < cdist z s → cdist z s ≤ cdist z d → occ s ≠ none := by
  let G := Finset.univ.filter (fun z => occ z = none)
  obtain ⟨z,hz,hmin⟩ := G.exists_min_image (fun z => cdist z d) (by
    obtain ⟨z,hz⟩ := gap; exact ⟨z,by simp [G,hz]⟩)
  refine ⟨z,(Finset.mem_filter.mp hz).2,?_⟩
  intro s hs hsd hem
  have h := hmin s (by simp [G,hem])
  rw [distance_from_cut z s d, if_pos hsd] at h
  omega

/-- A gap bounds the demand in every backward window. Conversely, the cells since the last gap witness excess demand at an occupied cell. -/
theorem load_iff {len : ι → ℕ} (hlen : ∀ x, 1 ≤ len x) {c : ι → Fin m} {occ : Occupancy m ι}
    (hp : IsCatalanPlacement len c occ) (room : ∑ x, len x < m) (d : Fin m) :
    loadOccupied len c d ↔ occ d ≠ none := by
  constructor
  · rintro ⟨j,hj,hjlt⟩ hem
    let s := (arc d (m-j))ᶜ
    have hcard : s.card = j := by simp [s,Finset.card_compl,arc_card d (Nat.sub_le m j)]; omega
    have bound := mass_le_cells hp.1 (fun x => cdist (c x) d ≤ j) s (by
      intro x i e hx he
      obtain ⟨hpos,hle⟩ := cut_word hlen hp hem he
      rw [distance_from_cut d (c x) d,distance_self,if_neg (by omega)] at hx
      change e ∈ (arc d (m-j))ᶜ
      rw [Finset.mem_compl,arc_mem d e (Nat.sub_le m j)]
      omega)
    rw [hcard] at bound
    apply Nat.not_lt_of_ge bound
    rwa [mass_filter]
  · intro hd
    obtain ⟨z,hz,fill⟩ := previous_gap (global_gap hp.1 room) d
    let k := cdist z d
    have hk : k < m := distance_lt .. 
    have hpos : 0 < k := Nat.pos_of_ne_zero (fun e => hd ((distance_eq_zero e) ▸ hz))
    let s := (arc z (k+1)).erase z
    have hzmem := (arc_mem z z (n := k+1) (by omega)).mpr (by rw [distance_self]; omega)
    have hcard : s.card = k := by
      rw [Finset.card_erase_of_mem hzmem,arc_card z (by omega)]; omega
    have bound := cells_le_mass hp.1 (fun x => cdist (c x) d ≤ k-1) s (by
      intro e he
      obtain ⟨hne,hm⟩ := Finset.mem_erase.mp he
      have hle := (arc_mem z e (by omega)).mp hm
      have hep : 0 < cdist z e := Nat.pos_of_ne_zero (fun eq => hne (distance_eq_zero eq))
      obtain ⟨⟨x,j⟩,ho⟩ := Option.ne_none_iff_exists'.mp (fill e hep (by omega))
      obtain ⟨cxpos,cxle⟩ := cut_word hlen hp hz ho
      refine ⟨x,j,ho,?_⟩
      rw [distance_from_cut z (c x) d, if_pos (show cdist z (c x) ≤ cdist z d by change _ ≤ k; omega)]
      change k - _ ≤ k-1
      omega)
    rw [hcard] at bound
    refine ⟨k-1,by omega,?_⟩
    have hless : k-1 < k := by omega
    rw [mass_filter] at bound
    exact hless.trans_le bound

theorem backward_in_run (z : Fin m) {s : Fin m} {k : ℕ} (hk : k ≤ cdist z s) :
    shiftBack s k = shift z (cdist z s - k) := by
  let a := cdist z s
  have ha : a < m := distance_lt .. 
  have hka : k ≤ a := hk
  have hs : shift z a = s := shift_distance .. 
  change shiftBack s k = shift z (a-k)
  rw [← hs]
  apply Fin.ext
  change (((z.val+a)%m) + m - k%m)%m = (z.val+(a-k))%m
  rw [Nat.mod_eq_of_lt (by omega : k < m)]
  have hz := z.isLt
  by_cases h : z.val+a < m
  · rw [Nat.mod_eq_of_lt h,show z.val + a + m - k = (z.val+(a-k))+m by omega,Nat.add_mod_right]
  · have he : (z.val+a)%m = z.val+a-m := by
      rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    rw [he,show z.val+a-m+m-k = z.val+(a-k) by omega]

/-- All occupied cells after the same gap use the same origin for the ARCH priority key. -/
theorem same_start {len : ι → ℕ} {c : ι → Fin m} {z e : Fin m}
    (hz : ¬loadOccupied len c z) (fill : ∀ s, 0 < cdist z s → cdist z s ≤ cdist z e → loadOccupied len c s)
    {s : Fin m} (hs : 0 < cdist z s) (he : cdist z s ≤ cdist z e) :
    runStart len c s = shift z 1 := by
  let k := cdist z s
  have hk : k < m := distance_lt .. 
  have hpos : 0 < k := hs
  have dist (i : ℕ) (hi : i ≤ k) : cdist z (shiftBack s i) = k-i := by
    rw [backward_in_run z hi,distance_shift _ _ (by change k-i < m; omega)]
  have gap : shiftBack s (k-1+1) = z := by
    apply distance_eq_zero (t := z)
    rw [dist _ (by omega)]
    omega
  have found : (List.range m).find? (fun i => decide (¬loadOccupied len c (shiftBack s (i+1)))) = some (k-1) := by
    rw [List.find?_range_eq_some]
    refine ⟨by simp [gap,hz], List.mem_range.mpr (by omega),?_⟩
    intro i hi
    have h1 := dist (i+1) (by omega)
    have hf := fill (shiftBack s (i+1)) (by omega) (by change _ ≤ cdist z e; change k ≤ cdist z e at he; omega)
    simp [hf]
  unfold runStart
  rw [found]
  change shiftBack s (k-1) = shift z 1
  rw [backward_in_run z (Nat.sub_le k 1)]
  congr 1
  change k-(k-1)=1
  omega

end ARCHDeletion

open MeasureTheory CatalanHashing.Dynamic
open scoped Classical ENNReal
namespace ARCHDeletion
universe u

variable {m : ℕ} {ι : Type u} [Fintype ι]

/-- Insertion reserves the first free cells. Thus all cells from an item’s home to each of its words have at least its priority. -/
theorem priority_prefix (len : ι → ℕ) (c : ι → Fin m) (key : ι → ℝ)
    (order : List ι) (hs : order.Pairwise (fun a b => key b ≤ key a)) :
    (∀ d x j, bottomUp len c order d = some (x,j) → x ∈ order) ∧
    ∀ e x j, bottomUp len c order e = some (x,j) → ∀ d, cdist (c x) d ≤ cdist (c x) e →
      ∃ y k, bottomUp len c order d = some (y,k) ∧ key x ≤ key y := by
  induction order using List.reverseRecOn with
  | nil => simp [bottomUp]
  | append_singleton order a ih =>
    obtain ⟨hpair,_,cross⟩ := List.pairwise_append.mp hs
    obtain ⟨hm,hp⟩ := ih hpair
    let old := bottomUp len c order
    let cells := (freeScan old (c a)).take (len a)
    let new := placeItem len c old a
    have cell (d : Fin m) : new d = if d ∈ cells then some (a,cells.idxOf d) else old d := rfl
    have fixed (d : Fin m) {y i} (hd : old d = some (y,i)) : new d = some (y,i) := by
      rw [cell, if_neg (fun h => by
        have hh := (mem_freeScan old (c a) d).mp (List.mem_of_mem_take h)
        simp [hd] at hh),hd]
    have same : bottomUp len c (order ++ [a]) = new := by simp [new,old,bottomUp]
    rw [same]
    constructor
    · intro d x j he
      rw [cell] at he
      split_ifs at he with h
      · obtain ⟨eq,_⟩ := Prod.mk.inj (Option.some.inj he)
        simp [←eq]
      · exact List.mem_append_left _ (hm d x j he)
    · intro e x j he d hde
      rw [cell] at he
      split_ifs at he with hin
      · obtain ⟨rfl,_⟩ := Prod.mk.inj (Option.some.inj he)
        cases hd : old d with
        | none =>
          have hmem : d ∈ cells := mem_take_of_distance_le hin hd hde
          exact ⟨a,cells.idxOf d,by simp [cell,hmem], le_rfl⟩
        | some w =>
          obtain ⟨y,k⟩ := w
          exact ⟨y,k,fixed d hd,cross y (hm d y k hd) a (by simp)⟩
      · obtain ⟨y,k,hy,hl⟩ := hp e x j he d hde
        exact ⟨y,k,fixed d hy,hl⟩

theorem arch_priority [NeZero m] (len : ι → ℕ) (h : ι → unitInterval) {x : ι} {e d : Fin m}
    {j : ℕ} (he : arch m len h e = some (x,j))
    (hd : cdist (canonical m (h x)) d ≤ cdist (canonical m (h x)) e) :
    ∃ y k, arch m len h d = some (y,k) ∧ archKey m len h x ≤ archKey m len h y := by
  let K := archKey m len h
  have hs : (archOrder m len h).Pairwise (fun a b => K b ≤ K a) := by
    unfold archOrder
    simpa using (List.pairwise_mergeSort (le := fun a b : ι => decide (K b ≤ K a))
      (fun a b c => by simpa using (fun (hab : K b ≤ K a) (hbc : K c ≤ K b) => hbc.trans hab))
      (fun a b => by simpa using le_total (K b) (K a)) (Finset.univ : Finset ι).toList)
  exact (priority_prefix len _ K _ hs).2 e x j he d hd

/-- The stop bit of a different item sharing the home cannot terminate a positive query before its own last word. -/
theorem pos_cost {len : ι → ℕ} {c : ι → Fin m} {occ : Occupancy m ι}
    (hp : IsCatalanPlacement len c occ) (hlen : ∀ x, 1 ≤ len x) (x : ι) (e : Fin m)
    (he : occ e = some (x,len x-1)) :
    queryCost len c occ (some x) (c x) = cdist (c x) e + 1 := by
  let k := cdist (c x) e
  have hk : k < m := distance_lt .. 
  have found : (List.range m).find? (fun i => decide (queryStopsAt len c occ (some x) (c x) (shift (c x) i))) = some k := by
    rw [List.find?_range_eq_some]
    simp only [decide_eq_true_eq,List.mem_range]
    refine ⟨?_,hk,?_⟩
    · rw [show shift (c x) k = e from shift_distance ..]
      exact Or.inr (Or.inl ⟨x,rfl,he⟩)
    · intro i hi
      suffices h : ¬queryStopsAt len c occ (some x) (c x) (shift (c x) i) by simp [h]
      intro hstop
      have hd := distance_shift (c x) i (hi.trans hk)
      rcases hstop with hem | ⟨y,eq,hy⟩ | ⟨y,_,hc,hy,z,j,hz,hs⟩
      · exact word_path hlen hp he _ (hd.le.trans hi.le) hem
      · obtain rfl := Option.some.inj eq
        have hlen' : len x-1 < len x := by have := hlen x; omega
        have hh := (hp.1.2.1 _ _ hlen').unique hy he
        rw [hh] at hd
        omega
      · obtain ⟨rfl,_⟩ := Prod.mk.inj (Option.some.inj (hy.symm.trans hz))
        have hl := hs x hc.symm e _ he
        rw [hc,hd] at hl
        omega
  simp only [queryCost, if_neg (show ¬¬homeBit c (c x) from fun hn => hn ⟨x,rfl⟩),found,k]

end ARCHDeletion

open MeasureTheory CatalanHashing.Dynamic
open scoped Classical ENNReal
namespace ARCHDeletion
universe u

variable {m : ℕ} [NeZero m] {ι : Type u} [Fintype ι]
noncomputable def frac (m : ℕ) [NeZero m] (u : unitInterval) : ℝ :=
  m * (u : ℝ) - (canonical m u).val

theorem frac_bounds (u : unitInterval) (hu : u.val < 1) : 0 ≤ frac m u ∧ frac m u < 1 := by
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hp := mul_nonneg hm.le u.property.1
  have hf : ⌊(m : ℝ)*u.val⌋₊ < m := (Nat.floor_lt hp).mpr (by nlinarith [mul_lt_mul_of_pos_left hu hm])
  simp only [frac,canonical,min_eq_left (show ⌊(m : ℝ)*u.val⌋₊ ≤ m-1 by omega)]
  constructor <;> linarith [Nat.floor_le hp,Nat.lt_floor_add_one ((m : ℝ)*u.val)]

/-- Unwrap the priority key at the preceding empty cell and retain the fractional hash for ties between home cells. -/
theorem key_coord {len : ι → ℕ} {h : ι → unitInterval} {y : ι} {z : Fin m}
    (hy : (h y).val < 1) (pos : 0 < cdist z (canonical m (h y)))
    (hs : runStart len (fun i => canonical m (h i)) (canonical m (h y)) = shift z 1) :
    archKey m len h y = (cdist z (canonical m (h y)) : ℝ) - 1 + frac m (h y) := by
  let a := shift z 1
  let c := canonical m (h y)
  have hm : 1 < m := by have := distance_lt z c; change 0 < cdist z c at pos; omega
  have ha : cdist z a = 1 := distance_shift z 1 hm
  have hpos : 1 ≤ cdist z c := pos
  have hc : cdist a c = cdist z c - 1 := by
    rw [distance_from_cut z a c, ha, if_pos hpos]
  have hc' : (cdist a c : ℝ) = (cdist z c : ℝ) - 1 := by
    rw [hc,Nat.cast_sub hpos]; norm_num
  have ⟨hf0,hf1⟩ := frac_bounds (m := m) (h y) hy
  change 0 ≤ (m : ℝ)*(h y).val - (c.val : ℝ) at hf0
  change (m : ℝ)*(h y).val - (c.val : ℝ) < 1 at hf1
  unfold archKey
  simp only [hs]
  change (if (m : ℝ)*(h y).val - (a.val : ℝ) < 0 then _ else _) = _
  rw [← hc']
  change _ = (cdist a c : ℝ) + ((m : ℝ)*(h y).val - (c.val : ℝ))
  by_cases hle : a.val ≤ c.val
  · have hab : (a.val : ℝ) ≤ c.val := by exact_mod_cast hle
    rw [if_neg (by linarith)]
    have val : cdist a c = c.val-a.val := by
      unfold cdist
      rw [show c.val + m - a.val = c.val-a.val+m by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by have := c.isLt; omega)]
    rw [val,Nat.cast_sub hle]; ring
  · have hab : (c.val : ℝ)+1 ≤ a.val := by exact_mod_cast Nat.lt_of_not_ge hle
    rw [if_pos (by linarith)]
    have val : cdist a c = c.val+m-a.val := by
      unfold cdist; rw [Nat.mod_eq_of_lt (by omega)]
    rw [val,Nat.cast_sub (by have := a.isLt; omega),Nat.cast_add]; ring

theorem key_order {len : ι → ℕ} {h : ι → unitInterval} {x y : ι} {z : Fin m}
    (ht : ∀ i, (h i).val < 1)
    (kx : archKey m len h x = (cdist z (canonical m (h x)) : ℝ)-1+frac m (h x))
    (ky : archKey m len h y = (cdist z (canonical m (h y)) : ℝ)-1+frac m (h y)) :
    archKey m len h x ≤ archKey m len h y ↔
      cdist z (canonical m (h x)) ≤ cdist z (canonical m (h y)) ∧
      (canonical m (h x) = canonical m (h y) → h x ≤ h y) := by
  let cx := canonical m (h x)
  let cy := canonical m (h y)
  let rx := cdist z cx
  let ry := cdist z cy
  have eqcells (e : rx = ry) : cx = cy := by rw [←shift_distance z cx, ←shift_distance z cy]; exact congrArg (shift z) e
  have ⟨x0,x1⟩ := frac_bounds (m := m) (h x) (ht x)
  have ⟨y0,y1⟩ := frac_bounds (m := m) (h y) (ht y)
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  rw [kx,ky]
  change (rx : ℝ)-1+frac m (h x) ≤ (ry : ℝ)-1+frac m (h y) ↔ rx ≤ ry ∧ (cx = cy → h x ≤ h y)
  constructor
  · intro hl
    constructor
    · by_contra! hh
      have he : (ry : ℝ)+1 ≤ rx := by exact_mod_cast hh
      linarith
    · intro eq
      have hr : rx = ry := congrArg (cdist z) eq
      rw [hr] at hl
      have hf : frac m (h x) ≤ frac m (h y) := by linarith
      change (m : ℝ)*(h x).val - (cx.val : ℝ) ≤ m*(h y).val - (cy.val : ℝ) at hf
      rw [eq] at hf
      change (h x).val ≤ (h y).val
      exact (le_of_mul_le_mul_left (by linarith : (m : ℝ)*(h x).val ≤ m*(h y).val) hm)
  · rintro ⟨hle,he⟩
    rcases hle.eq_or_lt with eq | lt
    · have hc := eqcells eq
      have hh := mul_le_mul_of_nonneg_left (show (h x).val ≤ (h y).val from he hc) hm.le
      rw [eq]
      change _ - 1 + ((m : ℝ)*(h x).val - (cx.val : ℝ)) ≤ _ - 1 + ((m : ℝ)*(h y).val - (cy.val : ℝ))
      rw [hc]; linarith
    · have hh : (rx : ℝ)+1 ≤ ry := by exact_mod_cast lt
      linarith

end ARCHDeletion

open MeasureTheory CatalanHashing.Dynamic
open scoped Classical ENNReal
namespace ARCHDeletion
universe u

variable {m : ℕ} [NeZero m] {ι : Type u} [Fintype ι]

noncomputable def cost (m : ℕ) [NeZero m] (len : ι → ℕ) (h : ι → unitInterval) (x : ι) :=
  queryCost len (fun y => canonical m (h y)) (arch m len h) (some x) (canonical m (h x))

def arrivals (m : ℕ) [NeZero m] (h : ι → unitInterval) (x : ι) (t : ℕ) (y : ι) : Prop :=
  y = x ∨ (cdist (canonical m (h x)) (canonical m (h y)) < t ∧
    (canonical m (h x) = canonical m (h y) → h x ≤ h y))

theorem segment (z q e d : Fin m) (hq : cdist z q ≤ cdist z e) :
    cdist q d ≤ cdist q e ↔ cdist z q ≤ cdist z d ∧ cdist z d ≤ cdist z e := by
  rw [distance_from_cut z q e,if_pos hq,distance_from_cut z q d]
  have := distance_lt z e
  split <;> omega

/-- The successful scan length is the first prefix length that accommodates the qualifying work. At the final prefix the work and the number of cells agree exactly. -/
theorem certificate (len : ι → ℕ) (hlen : ∀ y, 1 ≤ len y) (room : ∑ y, len y < m)
    (h : ι → unitInterval) (ht : ∀ i, (h i).val < 1) (inj : Function.Injective h) (x : ι) :
    let L := cost m len h x
    mass len (arrivals m h x L) = L ∧ ∀ t < L, t < mass len (arrivals m h x t) := by
  let c := fun i => canonical m (h i)
  let occ := arch m len h
  let K := archKey m len h
  let q := c x
  have hp := arch_placement len hlen room h
  obtain ⟨e,he,_⟩ := hp.1.2.1 x (len x-1) (by have := hlen x; omega)
  let k := cdist q e
  have hk : k < m := distance_lt .. 
  have hcost : cost m len h x = k+1 := pos_cost hp hlen x e he
  dsimp only
  rw [hcost]
  obtain ⟨z,hz,fill⟩ := previous_gap (global_gap hp.1 room) e
  let r := cdist z
  obtain ⟨qpos,qle⟩ := cut_word hlen hp hz he
  change 0 < r q at qpos
  change r q ≤ r e at qle
  have coords (y : ι) (hy : 0 < r (c y)) (hl : r (c y) ≤ r e) :
      K y = (r (c y) : ℝ) - 1 + frac m (h y) :=
    key_coord (ht y) hy (same_start (fun hh => ((load_iff hlen hp room z).mp hh) hz)
      (fun d hd hde => (load_iff hlen hp room d).mpr (fill d hd hde)) hy hl)
  have kx := coords x qpos qle
  have early (t : ℕ) (hle : t ≤ k+1) {d : Fin m} (hd : d ∈ arc q t) :
      ∃ y j, occ d = some (y,j) ∧ arrivals m h x t y := by
    have ht' := (arc_mem q d (by omega)).mp hd
    have hde : cdist q d ≤ cdist q e := by change _ ≤ k; omega
    obtain ⟨_,hde'⟩ := (segment z q e d qle).mp hde
    obtain ⟨y,j,hy,hleK⟩ := arch_priority len h he hde
    obtain ⟨hypos,hyr⟩ := cut_word hlen hp hz hy
    have ky := coords y hypos (hyr.trans hde')
    obtain ⟨home,hash⟩ := (key_order ht kx ky).mp hleK
    refine ⟨y,j,hy,Or.inr ⟨?_,hash⟩⟩
    have comp : cdist q (c y) ≤ cdist q d := (segment z q d (c y) (home.trans hyr)).mpr ⟨home,hyr⟩
    exact comp.trans_lt ht'
  constructor
  · apply Nat.le_antisymm
    · conv_rhs => rw [← arc_card q (n := k+1) (by omega)]
      apply mass_le_cells hp.1
      intro y j d hy hd
      apply (arc_mem q d (by omega)).mpr
      rcases hy with rfl | ⟨ha,hcmp⟩
      · exact Nat.lt_succ_of_le (before_end hlen hp hd he)
      · have hys := (segment z q e (c y) qle).mp (Nat.le_of_lt_succ ha)
        have ky := coords y (qpos.trans_le hys.1) hys.2
        obtain ⟨_,hyd⟩ := cut_word hlen hp hz hd
        by_contra! hnot
        have out : r e < r d := by
          by_contra! hle
          have hle' := (segment z q e d qle).mpr ⟨hys.1.trans hyd,hle⟩
          change k+1 ≤ cdist q d at hnot
          omega
        have passes :=  (segment z (c y) d e hyd).mpr ⟨hys.2,out.le⟩
        obtain ⟨a,i,hh,hkk⟩ := arch_priority len h hd passes
        obtain ⟨rfl,_⟩ := Prod.mk.inj (Option.some.inj (he.symm.trans hh))
        obtain ⟨hyq,hhq⟩ := (key_order ht ky kx).mp hkk
        have ce : c y = q := by rw [←shift_distance z (c y), ←shift_distance z q]; exact congrArg (shift z) (hyq.antisymm hys.1)
        have eq : y = x := inj ((hhq ce).antisymm (hcmp ce.symm))
        subst y
        exact Nat.not_le_of_gt (Nat.lt_succ_of_le (before_end hlen hp hd he)) hnot
    · have hc := cells_le_mass hp.1 (arrivals m h x (k+1)) (arc q (k+1))
        (fun _ hd => early (k+1) le_rfl hd)
      simpa only [arc_card q (by omega : k+1 ≤ m)] using hc
  · intro t ht'
    have ht0 : t ≤ m := by omega
    have hne : e ∉ arc q t := by rw [arc_mem q e ht0]; change ¬k < t; omega
    have b := cells_le_mass hp.1 (arrivals m h x t) (insert e (arc q t)) (by
      intro d hd
      rcases Finset.mem_insert.mp hd with rfl | hd
      · exact ⟨x,_,he,Or.inl rfl⟩
      · exact early t ht'.le hd)
    rw [Finset.card_insert_of_notMem hne,arc_card q ht0] at b
    omega

end ARCHDeletion

open MeasureTheory CatalanHashing.Dynamic
open scoped Classical ENNReal
namespace ARCHDeletion
universe u

variable {m : ℕ} [NeZero m] {ι : Type u} [Fintype ι]

theorem split_sum {α : Type*} [AddCommMonoid α] (f : ι → α) (y : ι) :
    ∑ z, f z = f y + ∑ z : {z : ι // z ≠ y}, f z.val := by
  rw [← Finset.subtype_univ (fun z : ι => z ≠ y),Finset.sum_subtype_eq_sum_filter f]
  have he : (Finset.univ.filter (fun z : ι => z ≠ y)) = Finset.univ.erase y := by ext; simp
  rw [he,Finset.add_sum_erase _ f (Finset.mem_univ _)]

theorem mass_sum (len : ι → ℕ) (p : ι → Prop) [DecidablePred p] :
    mass len p = ∑ z, if p z then len z else 0 := by rw [mass_filter,Finset.sum_filter]

noncomputable def reduced (m : ℕ) [NeZero m] (len : ι → ℕ) (x : ι) (y : {y : ι // y ≠ x})
    (g : {z : ι // z ≠ y.val} → unitInterval) :=
  cost m (fun z : {z : ι // z ≠ y.val} => len z.val) g ⟨x,Ne.symm y.property⟩

/-- Charge a competing item only if its home is inside the scan in the table with that item removed. -/
theorem pointwise (len : ι → ℕ) (hlen : ∀ z, 1 ≤ len z) (room : ∑ z, len z < m)
    (h : ι → unitInterval) (ht : ∀ z, (h z).val < 1) (inj : Function.Injective h) (x : ι) :
    cost m len h x ≤ len x + ∑ y : {y : ι // y ≠ x},
      if cdist (canonical m (h x)) (canonical m (h y.val)) <
        reduced m len x y (fun z => h z.val) then len y.val else 0 := by
  let L := cost m len h x
  let A := arrivals m h x
  obtain ⟨eq,early⟩ := certificate len hlen room h ht inj x
  change mass len (A L) = L at eq
  change ∀ t < L, t < mass len (A t) at early
  change L ≤ _
  rw [← eq, mass_sum,split_sum _ x]
  rw [if_pos (show A L x from Or.inl rfl)]
  apply Nat.add_le_add_left
  apply Finset.sum_le_sum
  intro y _
  by_cases hp : A L y.val
  · rw [if_pos hp]
    suffices home : cdist (canonical m (h x)) (canonical m (h y.val)) <
        reduced m len x y (fun z => h z.val) by simp [home]
    rcases hp with eqy | ⟨ha,_⟩
    · exact (y.property eqy).elim
    by_contra! hnot
    let J := {z : ι // z ≠ y.val}
    let l : J → ℕ := fun z => len z.val
    let g : J → unitInterval := fun z => h z.val
    let t : J := ⟨x,Ne.symm y.property⟩
    let n := reduced m len x y g
    have hsmall : ∑ z : J, l z < m := by
      rw [split_sum len y.val] at room
      exact lt_of_le_of_lt (Nat.le_add_left _ _) room
    have hc := (certificate l (fun z => hlen z.val) hsmall g (fun z => ht z.val)
      (inj.comp Subtype.val_injective) t).1
    change mass l (arrivals m g t n) = n at hc
    have exc : ¬A n y.val := fun hd => hd.elim y.property (fun hd => (not_lt_of_ge hnot) hd.1)
    have same : mass len (A n) = mass l (arrivals m g t n) := by
      rw [mass_sum,split_sum _ y.val,if_neg exc,zero_add,mass_sum]
      apply Finset.sum_congr rfl
      intro z _
      have iff : A n z.val ↔ arrivals m g t n z := by
        change (z.val = x ∨ _) ↔ (z = t ∨ _)
        rw [Subtype.ext_iff]
      by_cases hz : A n z.val
      · rw [if_pos hz,if_pos (iff.mp hz)]
      · rw [if_neg hz,if_neg (mt iff.mpr hz)]
    have low := early n (lt_of_le_of_lt hnot ha)
    omega
  · rw [if_neg hp]; omega

end ARCHDeletion

open MeasureTheory CatalanHashing.Dynamic
open scoped Classical ENNReal
namespace ARCHDeletion
universe u

variable {ι : Type u} [Fintype ι]
abbrev Hash (ι : Type*) := ι → unitInterval
noncomputable abbrev law (ι : Type*) [Fintype ι] : Measure (Hash ι) := Measure.pi fun _ => volume

/-- Separating one hash from all retained hashes preserves their product law. -/
theorem split_law (y : ι) : MeasurePreserving
    (fun h : Hash ι => ((fun z : {z : ι // z ≠ y} => h z.val),h y)) (law ι)
    ((law {z : ι // z ≠ y}).prod volume) := by
  let P := fun z : ι => z ≠ y
  let T := {z : ι // ¬P z}
  let ft : Fintype T := Subtype.fintype (fun z : ι => ¬P z)
  let : Unique T := ⟨⟨⟨y,fun ne => ne rfl⟩⟩,fun z => Subtype.ext (Classical.not_not.mp z.property)⟩
  have split := measurePreserving_piEquivPiSubtypeProd (α := fun _ : ι => unitInterval) (fun _ => volume) P
  have sing := measurePreserving_funUnique (volume : Measure unitInterval) T
  rw [show (Unique.fintype : Fintype T) = ft from Subsingleton.elim _ _] at sing
  exact ((MeasurePreserving.id _).prod sing).comp split

theorem regular_hashes : ∀ᵐ h : Hash ι ∂law ι, (∀ i, (h i).val < 1) ∧ Function.Injective h := by
  have top (i : ι) : ∀ᵐ h : Hash ι ∂law ι, (h i).val < 1 := by
    have hn : ∀ᵐ h : Hash ι ∂law ι, h i ≠ 1 := by
      rw [ae_iff]
      simpa [law] using Measure.pi_hyperplane (fun _ : ι => (volume : Measure unitInterval)) i 1
    filter_upwards [hn] with h hh
    exact lt_of_le_of_ne (h i).property.2 (fun he => hh (Subtype.ext he))
  have diff (x y : ι) : ∀ᵐ h : Hash ι ∂law ι, x ≠ y → h x ≠ h y := by
    by_cases he : x = y
    · simp [he]
    let t : {z : ι // z ≠ y} := ⟨x,he⟩
    let Q := fun p : Hash {z : ι // z ≠ y} × unitInterval => p.1 t ≠ p.2
    have hq : ∀ᵐ p ∂((law {z : ι // z ≠ y}).prod volume), Q p := by
      apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun ((measurable_pi_apply t).comp measurable_fst) measurable_snd).compl).mpr
      exact Filter.Eventually.of_forall (fun g => by simp [ae_iff, eq_comm])
    have hp := split_law y
    rw [←hp.map_eq] at hq
    filter_upwards [ae_of_ae_map hp.measurable.aemeasurable hq] with h hh
    exact fun _ => hh
  filter_upwards [ae_all_iff.mpr top,ae_all_iff.mpr (fun x => ae_all_iff.mpr (diff x))] with h ht hd
  exact ⟨ht,fun {x y} hxy => by_contra (fun ne => hd x y ne hxy)⟩

/-- A forward window of n cells has probability n/m, including windows crossing cell zero. -/
theorem uniform_window (m : ℕ) [NeZero m] (q : Fin m) (n a : ℕ) (hn : n ≤ m) :
    (∫⁻ u : unitInterval, (if cdist q (canonical m u) < n then (a : ℝ≥0∞) else 0) ∂volume) =
      ENNReal.ofReal ((a : ℝ) / m) * n := by
  let f (j : Fin m) : ℝ≥0∞ := if cdist q j < n then a else 0
  have he := (canonical_uniform m).lintegral_comp (measurable_of_finite f)
  change (∫⁻ u, f (canonical m u) ∂volume) = _
  rw [he,lintegral_fintype]
  have atom (j : Fin m) : (PMF.uniformOfFintype (Fin m)).toMeasure {j} = (m : ℝ≥0∞)⁻¹ := by
    simp [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),PMF.uniformOfFintype_apply]
  simp only [atom,← Finset.sum_mul]
  have hs : ∑ j, f j = n * (a : ℝ≥0∞) := by
    change (∑ j : Fin m, if cdist q j < n then (a : ℝ≥0∞) else 0) = _
    rw [←Finset.sum_filter]
    have eq : Finset.univ.filter (fun j => cdist q j < n) = arc q n := by ext j; simp [arc_mem q j hn]
    simp [eq,arc_card q hn]
  rw [hs,ENNReal.ofReal_div_of_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m))]
  simp [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]

end ARCHDeletion

open MeasureTheory CatalanHashing.Dynamic
open scoped Classical ENNReal
namespace ARCHDeletion
universe u

variable {ι : Type u} [Fintype ι] {m : ℕ} [NeZero m]

theorem cost_le (len : ι → ℕ) (h : Hash ι) (x : ι) : cost m len h x ≤ m := by
  unfold cost queryCost
  split
  · exact Nat.pos_of_ne_zero (NeZero.ne m)
  · split
    next k hk => exact List.mem_range.mp (List.mem_of_find?_eq_some hk)
    next => exact le_rfl

noncomputable def charge (m : ℕ) [NeZero m] (len : ι → ℕ) (x : ι) (y : {y : ι // y ≠ x})
    (h : Hash ι) : ℝ≥0∞ :=
  if cdist (canonical m (h x)) (canonical m (h y.val)) < reduced m len x y (fun z => h z.val)
    then (len y.val : ℝ≥0∞) else 0

noncomputable def window {G : Type*} (q : G → Fin m) (n : G → ℕ) (a : ℕ) (p : G × unitInterval) : ℝ≥0∞ :=
  if cdist (q p.1) (canonical m p.2) < n p.1 then (a : ℝ≥0∞) else 0

theorem window_meas {G : Type*} [MeasurableSpace G] (q : G → Fin m) (n : G → ℕ) (a : ℕ)
    (hq : Measurable q) (hn : Measurable n) : Measurable (window q n a) := by
  have hd : Measurable fun p : G × unitInterval => cdist (q p.1) (canonical m p.2) :=
    (measurable_of_finite (fun p : Fin m × Fin m => cdist p.1 p.2)).comp
      ((hq.comp measurable_fst).prodMk ((measurable_canonical m).comp measurable_snd))
  let test (p : ℕ × ℕ) : ℝ≥0∞ := if p.1 < p.2 then (a : ℝ≥0∞) else 0
  exact (measurable_of_countable test).comp (hd.prodMk (hn.comp measurable_fst))

theorem window_avg {G : Type*} [MeasurableSpace G] (P : Measure G) [SFinite P]
    (q : G → Fin m) (n : G → ℕ) (a : ℕ) (hq : Measurable q) (hn : Measurable n)
    (hb : ∀ g, n g ≤ m) :
    (∫⁻ p, window q n a p ∂P.prod volume) =
      ENNReal.ofReal ((a : ℝ) / m) * ∫⁻ g, (n g : ℝ≥0∞) ∂P := by
  rw [lintegral_prod _ (window_meas q n a hq hn).aemeasurable]
  calc
    _ = ∫⁻ g, ENNReal.ofReal ((a : ℝ) / m) * (n g : ℝ≥0∞) ∂P := by
      apply lintegral_congr
      intro g
      exact uniform_window m (q g) (n g) a (hb g)
    _ = _ := lintegral_const_mul _ ((measurable_of_countable (fun k : ℕ => (k : ℝ≥0∞))).comp hn)

def project (y : ι) (h : Hash ι) : Hash {z : ι // z ≠ y} × unitInterval :=
  ((fun z => h z.val),h y)

theorem pull (y : ι) (f : Hash {z : ι // z ≠ y} × unitInterval → ℝ≥0∞) (hf : Measurable f) :
    Measurable (f ∘ project y) ∧
    (∫⁻ h, (f ∘ project y) h ∂law ι) = ∫⁻ p, f p ∂(law {z : ι // z ≠ y}).prod volume := by
  have hp := split_law y
  exact ⟨hf.comp hp.measurable,hp.lintegral_comp hf⟩

/-- Integrating the removed item’s uniform hash gives its length times the reduced scan length divided by the table capacity. -/
theorem expected_charge (len : ι → ℕ) (x : ι) (y : {y : ι // y ≠ x}) :
    Measurable (charge m len x y) ∧
    (∫⁻ h, charge m len x y h ∂law ι) =
      ENNReal.ofReal ((len y.val : ℝ) / m) *
        (∫⁻ g, (reduced m len x y g : ℝ≥0∞) ∂law {z : ι // z ≠ y.val}) := by
  let J := {z : ι // z ≠ y.val}
  let t : J := ⟨x,Ne.symm y.property⟩
  let l (z : J) := len z.val
  have hn : Measurable (reduced m len x y) := arch_observe m l
    (fun c o => queryCost l c o (some t) (c t))
  let q (g : Hash J) := canonical m (g t)
  let n := reduced m len x y
  have hq : Measurable q := (measurable_canonical m).comp (measurable_pi_apply t)
  have pulled := pull y.val (window q n (len y.val)) (window_meas q n _ hq hn)
  have eq : charge m len x y = window q n (len y.val) ∘ project y.val := by
    funext h
    change (if _ then _ else _) = _
    rw [Function.comp_apply, window, project]
  rw [eq]
  exact ⟨pulled.1,pulled.2.trans (window_avg (law J) q n _ hq hn (fun g => cost_le l g t))⟩

theorem integrate_deletion (len : ι → ℕ) (hlen : ∀ z, 1 ≤ len z) (room : ∑ z, len z < m) (x : ι) :
    (∫⁻ h, (cost m len h x : ℝ≥0∞) ∂law ι) ≤ len x + ∑ y : {y : ι // y ≠ x},
      ENNReal.ofReal ((len y.val : ℝ) / m) *
        (∫⁻ g, (reduced m len x y g : ℝ≥0∞) ∂law {z : ι // z ≠ y.val}) := by
  calc
    _ ≤ ∫⁻ h, (len x : ℝ≥0∞) + ∑ y : {y : ι // y ≠ x}, charge m len x y h ∂law ι := by
      apply lintegral_mono_ae
      filter_upwards [regular_hashes (ι := ι)] with h hr
      have le := pointwise len hlen room h hr.1 hr.2 x
      have cast := (Nat.cast_le (α := ℝ≥0∞)).mpr le
      push_cast at cast
      simpa only [charge, Nat.cast_ite, Nat.cast_zero] using cast
    _ = _ := by
      rw [lintegral_add_left measurable_const, lintegral_finsetSum _ (fun y _ => (expected_charge len x y).1)]
      simp_rw [(expected_charge len x _).2]
      simp

end ARCHDeletion

theorem solution (m : ℕ) [NeZero m] {ι : Type*} [Fintype ι]
    (len : ι → ℕ) (hlen : ∀ z, 1 ≤ len z) (hroom : (∑ z, len z) < m) (x : ι) :
    (∫⁻ h : ι → unitInterval,
      (queryCost len (fun z => canonical m (h z)) (arch m len h) (some x)
        (canonical m (h x)) : ℝ≥0∞) ∂(Measure.pi fun _ => volume)) ≤
    len x + ∑ y : {y : ι // y ≠ x}, ENNReal.ofReal ((len y.val : ℝ) / m) *
      (let l := fun z : {z : ι // z ≠ y.val} => len z.val
       let t : {z : ι // z ≠ y.val} := ⟨x, Ne.symm y.property⟩
       ∫⁻ h : {z : ι // z ≠ y.val} → unitInterval,
         (queryCost l (fun z => canonical m (h z)) (arch m l h) (some t)
           (canonical m (h t)) : ℝ≥0∞) ∂(Measure.pi fun _ => volume)) := by
  exact ARCHDeletion.integrate_deletion len hlen hroom x
