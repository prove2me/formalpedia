-- Prove2me | solution 1 for CatalanHashing.Dynamic.lemma_4_2
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-03T06:44:59.391246+00:00
-- url     : https://prove2.me/submissions/d68bbc5c-99a1-43cb-8e0f-fc3c2de147e0

import Theorems.hex_6e.hex_70.Thm_CatalanHashing_Dynamic_lemma_3_3

/-! The low-load run-length moment bounds. Anchor candidate windows at the queried
cell, count the short words hashing into each window, and sum their exponential bounds. -/

open MeasureTheory CatalanHashing.Dynamic
open scoped Classical ENNReal BigOperators


namespace RunLengthAux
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

end RunLengthAux

namespace RunLengthAux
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

omit [Fintype ι] in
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

end RunLengthAux

namespace RunLengthAux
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

end RunLengthAux

namespace RunLengthAux
universe u

variable {m : ℕ} [NeZero m] {ι : Type u} [Fintype ι]

theorem split_sum {α : Type*} [AddCommMonoid α] (f : ι → α) (y : ι) :
    ∑ z, f z = f y + ∑ z : {z : ι // z ≠ y}, f z.val := by
  rw [← Finset.subtype_univ (fun z : ι => z ≠ y),Finset.sum_subtype_eq_sum_filter f]
  have he : (Finset.univ.filter (fun z : ι => z ≠ y)) = Finset.univ.erase y := by ext; simp
  rw [he,Finset.add_sum_erase _ f (Finset.mem_univ _)]

theorem mass_sum (len : ι → ℕ) (p : ι → Prop) [DecidablePred p] :
    mass len p = ∑ z, if p z then len z else 0 := by rw [mass_filter,Finset.sum_filter]

end RunLengthAux

namespace RunLengthAux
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

end RunLengthAux

open MeasureTheory CatalanHashing.Dynamic RunLengthAux
open scoped Classical ENNReal BigOperators
namespace RunMoment

noncomputable def window {m : ℕ} (q : Fin m) (s k j : ℕ) : Finset (Fin m) :=
  ((Finset.range ((j+1)*s)).image (shiftBack q)) ∪ arc q ((k+1-j)*s)

theorem window_card {m : ℕ} (q : Fin m) (s k j : ℕ) (hj : j ≤ k) :
    (window q s k j).card ≤ (k+2)*s := by
  apply (Finset.card_union_le ..).trans
  unfold arc
  calc
    _ ≤ _ := Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = _ := by simp only [Finset.card_range, ←Nat.add_mul]; congr 1; omega

/-- Cover the actual cyclic run by a window anchored at its queried cell. The two searches
for gaps in the implementation supply the backward and forward extents. -/
theorem cover_run {m : ℕ} {ι : Type*} [Fintype ι] {l : ι → ℕ} {c : ι → Fin m}
    {o : Occupancy m ι} (hp : IsCatalanPlacement l c o) (hl : ∀ y, 1 ≤ l y)
    (room : ∑ y, l y < m) (q : Fin m) (s : ℕ) (hs : 0 < s) :
    let w := runLength (Occupied o) q
    let k := w/s
    ∃ j ≤ k, w ≤ mass l (fun y => c y ∈ window q s k j) := by
  by_cases ho : ¬Occupied o q
  · simp only [runLength,if_pos ho,Nat.zero_div]; exact ⟨0,le_rfl,Nat.zero_le _⟩
  obtain ⟨z,hz,hfill⟩ := previous_gap (global_gap hp.1 room) q
  let b := cdist z q
  have hb : b < m := distance_lt .. 
  have bpos : 0 < b := Nat.pos_of_ne_zero (fun he => ho (by
    rw [distance_eq_zero he]; exact fun hh => hh hz))
  have back (i : ℕ) (hi : i ≤ b) : shiftBack q i = shift z (b-i) := backward_in_run z hi
  have at0 : shift z 0 = z := by simpa [distance_self] using shift_distance z z
  have cyc : shift z m = z := by apply Fin.ext; simp [shift,Nat.mod_eq_of_lt z.isLt]
  have fw (i : ℕ) : shift q i = shift z (b+i) := by
    conv_lhs => rw [←shift_distance z q]
    exact shift_shift z b i
  have beyond : shift q (m-b) = z := by rw [fw,show b+(m-b)=m by omega,cyc]
  have gb : (List.range m).find? (fun i => decide (¬Occupied o (shiftBack q i))) = some b := by
    rw [List.find?_range_eq_some]
    refine ⟨by simp [back _ le_rfl,at0,Occupied,hz], List.mem_range.mpr hb,?_⟩
    intro i hi
    have dist := distance_shift z (b-i) (by omega)
    have hh := hfill (shiftBack q i) (by rw [back i hi.le,dist]; omega)
      (by rw [back i hi.le,dist]; exact Nat.sub_le b i)
    simp [Occupied,hh]
  let front := (List.range m).find? (fun i => decide (¬Occupied o (shift q i)))
  have ex : ∃ f, front = some f := by
    cases hf : front with
    | some f => exact ⟨f,rfl⟩
    | none =>
      have hh := List.find?_range_eq_none.mp hf (m-b) (by omega)
      simp [beyond,Occupied,hz] at hh
  obtain ⟨f,hf⟩ := ex
  obtain ⟨stop,_,before⟩ := List.find?_range_eq_some.mp hf
  have fpos : 0 < f := by
    by_contra! he
    have q0 : shift q 0 = q := by simpa only [distance_self] using shift_distance q q
    simp [show f=0 by omega,q0,ho] at stop
  have fm : f ≤ m-b := by
    by_contra! h
    have h' := before (m-b) h
    simp [beyond,Occupied,hz] at h'
  let w := f+b-1
  have hw : w < m := by dsimp [w]; omega
  have eq : runLength (Occupied o) q = w := by
    dsimp only [front] at hf
    simp only [runLength,if_neg ho,gb,hf,w]
  dsimp only
  rw [eq]
  let k := w/s
  let j := (b-1)/s
  have hj : j ≤ k := Nat.div_le_div_right (by dsimp [w]; omega)
  refine ⟨j,hj,?_⟩
  have jlo : j*s ≤ b-1 := Nat.div_mul_le_self .. 
  have jhi : b-1 < (j+1)*s := Nat.lt_mul_div_succ _ hs |> fun hh => by simpa [Nat.mul_comm] using hh
  have khi : w < (k+1)*s := by simpa [k,Nat.mul_comm] using Nat.lt_mul_div_succ w hs
  have fr : f ≤ (k+1-j)*s := by
    have hj' : k+1-j+j = k+1 := by omega
    have he := congrArg (fun n => n*s) hj'
    change (k+1-j+j)*s = (k+1)*s at he
    rw [Nat.add_mul] at he
    dsimp [w] at khi
    omega
  let cells := (arc z (w+1)).erase z
  have zmem : z ∈ arc z (w+1) := (arc_mem z z (by omega)).mpr (by simp [distance_self])
  have card : cells.card = w := by rw [Finset.card_erase_of_mem zmem,arc_card z (by omega)]; omega
  have cover (d : Fin m) (dp : 0 < cdist z d) (dl : cdist z d ≤ w) :
      d ∈ window q s k j := by
    by_cases de : cdist z d ≤ b
    · apply Finset.mem_union_left
      refine Finset.mem_image.mpr ⟨b-cdist z d,Finset.mem_range.mpr (by omega),?_⟩
      rw [back _ (by omega),show b-(b-cdist z d)=cdist z d by omega,shift_distance]
    · apply Finset.mem_union_right
      refine Finset.mem_image.mpr ⟨cdist z d-b,Finset.mem_range.mpr (by dsimp [w] at dl; omega),?_⟩
      rw [fw,show b+(cdist z d-b)=cdist z d by omega,shift_distance]
  conv_lhs => rw [←card]
  apply cells_le_mass hp.1
  intro d hd
  obtain ⟨hdz,hdc⟩ := Finset.mem_erase.mp hd
  have dl := (arc_mem z d (by omega)).mp hdc
  have dp : 0 < cdist z d := Nat.pos_of_ne_zero (fun hh => hdz (distance_eq_zero hh))
  have filled : o d ≠ none := by
    by_cases de : cdist z d ≤ b
    · exact hfill d dp de
    · have hh := before (cdist z d-b) (by dsimp [w] at dl; omega)
      rw [fw,show b+(cdist z d-b)=cdist z d by omega,shift_distance] at hh
      simpa [Occupied] using hh
  obtain ⟨⟨y,i⟩,hi⟩ := Option.ne_none_iff_exists'.mp filled
  obtain ⟨positive,le⟩ := cut_word hl hp hz hi
  exact ⟨y,i,hi,cover (c y) positive (by omega)⟩

end RunMoment

open MeasureTheory CatalanHashing.Dynamic RunLengthAux
open scoped Classical ENNReal BigOperators
namespace RunMoment

open ProbabilityTheory Real
variable {m : ℕ} [NeZero m]

noncomputable def tally {κ : Type*} [Fintype κ] (v : κ → ℝ) (A : Finset (Fin m)) (c : κ → Fin m) :=
  ∑ y, if c y ∈ A then v y else 0

theorem one_factor (t v : ℝ) (ht : 0 ≤ t) (hv : v ∈ Set.Icc (0:ℝ) 1) (A : Finset (Fin m)) :
    (∫⁻ u : unitInterval, ENNReal.ofReal (exp (t * (if canonical m u ∈ A then v else 0))) ∂volume)
      ≤ ENNReal.ofReal (exp ((A.card : ℝ) / m * (exp t - 1) * v)) := by
  let U := (PMF.uniformOfFintype (Fin m)).toMeasure
  let f (j : Fin m) := ENNReal.ofReal (exp (t * (if j ∈ A then v else 0)))
  let a := (exp t - 1)*v
  have ha : 0 ≤ a := mul_nonneg (sub_nonneg.mpr (one_le_exp ht)) hv.1
  have chord : exp (t*v) ≤ 1+a := by
    have hc : exp ((1-v)*0 + v*t) ≤ (1-v)*exp 0 + v*exp t :=
      convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) (sub_nonneg.mpr hv.2) hv.1 (by ring)
    simp only [mul_zero, zero_add, exp_zero,mul_one] at hc
    dsimp [a]; rw [mul_comm t]; linarith
  have massA : U (A : Set (Fin m)) = (A.card : ℝ≥0∞) * (m : ℝ≥0∞)⁻¹ := by
    simpa [U,div_eq_mul_inv] using PMF.toMeasure_uniformOfFintype_apply (A : Set (Fin m)) A.measurableSet
  have hlin := (canonical_uniform m).lintegral_comp (measurable_of_finite f)
  change (∫⁻ u, f (canonical m u) ∂volume) ≤ _
  rw [hlin]
  calc
    _ ≤ ∫⁻ j, 1 + (A : Set (Fin m)).indicator (fun _ => ENNReal.ofReal a) j ∂U := by
      apply lintegral_mono
      intro j
      by_cases hj : j ∈ A
      · simpa [f,hj,ENNReal.ofReal_add zero_le_one ha] using ENNReal.ofReal_le_ofReal chord
      · simp [f,hj]
    _ = ENNReal.ofReal (1 + (A.card : ℝ)/m*a) := by
      rw [lintegral_add_left measurable_const,lintegral_indicator_const A.measurableSet,massA]
      have hm : (0:ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
      rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_mul (p := (A.card : ℝ)/m) (by positivity),
        ENNReal.ofReal_div_of_pos hm]
      simp [U,div_eq_mul_inv,mul_comm]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by
      have := add_one_le_exp ((A.card : ℝ)/m*a)
      simpa only [a,add_comm,mul_assoc] using this)

/-- The product measure factors the moment generating function into one factor per item. -/
theorem mgf {κ : Type*} [Fintype κ] (v : κ → ℝ) (hv : ∀ i, v i ∈ Set.Icc 0 1)
    (A : Finset (Fin m)) (t : ℝ) (ht : 0 ≤ t) :
    (∫⁻ g : Hash κ, ENNReal.ofReal (exp (t*tally v A (fun i => canonical m (g i)))) ∂law κ) ≤
      ENNReal.ofReal (exp ((A.card : ℝ)/m*(exp t-1)*(∑ i,v i))) := by
  let f (i : κ) (u : unitInterval) := ENNReal.ofReal (exp (t*(if canonical m u ∈ A then v i else 0)))
  have hf (i : κ) : Measurable (f i) :=
    (measurable_of_finite (fun j : Fin m => ENNReal.ofReal (exp (t*(if j ∈ A then v i else 0))))).comp (measurable_canonical m)
  have factor (g : Hash κ) :
      ENNReal.ofReal (exp (t*tally v A (fun i => canonical m (g i)))) = ∏ i, f i (g i) := by
    simp only [tally,Finset.mul_sum,Real.exp_sum,ENNReal.ofReal_prod_of_nonneg (fun _ _ => (exp_pos _).le),f]
  simp only [factor]
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ (iIndepFun_pi (fun i => (hf i).aemeasurable))
      (fun i => (hf i).comp (measurable_pi_apply i))]
  rw [Finset.mul_sum, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun _ _ => (exp_pos _).le)]
  apply Finset.prod_le_prod' 
  intro i _
  have ev := (measurePreserving_eval (fun _ : κ => (volume : Measure unitInterval)) i).lintegral_comp (hf i)
  exact ev.le.trans (one_factor t (v i) ht (hv i) A)

end RunMoment

open MeasureTheory CatalanHashing.Dynamic RunLengthAux
open scoped Classical ENNReal BigOperators
namespace RunMoment

variable {m : ℕ} [NeZero m] {ι : Type} [Fintype ι]

def shortLen (len : ι → ℕ) (x y : ι) := if len y ≤ len x then len y else 0
noncomputable def wt (len : ι → ℕ) (x : ι) (y : {y : ι // y ≠ x}) : ℝ := shortLen len x y.val / (len x : ℝ)

omit [Fintype ι] in
theorem wt_mem {len : ι → ℕ} (hl : ∀ y, 1 ≤ len y) (x : ι) (y : {y : ι // y ≠ x}) :
    wt len x y ∈ Set.Icc (0:ℝ) 1 := by
  have hs : (0:ℝ) < len x := by exact_mod_cast hl x
  have le : shortLen len x y.val ≤ len x := by unfold shortLen; split <;> omega
  exact ⟨div_nonneg (Nat.cast_nonneg _) hs.le,(div_le_one hs).mpr (by exact_mod_cast le)⟩

omit [NeZero m] in
theorem wt_total {len : ι → ℕ} (hl : ∀ y, 1 ≤ len y) (x : ι) {α : ℝ}
    (load : ∑ y, (len y : ℝ) ≤ α*m) :
    (∑ y, wt len x y) ≤ α*m/(len x : ℝ) := by
  have hs : (0:ℝ) < len x := by exact_mod_cast hl x
  unfold wt
  rw [←Finset.sum_div]
  apply div_le_div_of_nonneg_right _ hs.le
  rw [split_sum (fun y => (len y : ℝ)) x] at load
  calc
    _ ≤ ∑ y : {y : ι // y ≠ x}, (len y.val : ℝ) := by
      apply Finset.sum_le_sum; intro y _; exact_mod_cast (show shortLen len x y.val ≤ len y.val by unfold shortLen; split <;> omega)
    _ ≤ _ := by linarith [Nat.cast_nonneg (α := ℝ) (len x)]

/-- The run supplies one candidate whose load from the other short items is at least k−1 in units of the queried length. -/
theorem witness (len : ι → ℕ) (hl : ∀ y, 1 ≤ len y) (room : ∑ y, len y < m)
    (h : Hash ι) (x : ι) :
    let s := len x
    let k := runLengthHY m len h x / s
    ∃ j ≤ k, (k : ℝ)-1 ≤ tally (wt len x) (window (canonical m (h x)) s k j)
      (fun y => canonical m (h y.val)) := by
  let s := len x
  let Y := {y : ι // len y ≤ len x}
  let l (y : Y) := len y.val
  let c (y : ι) := canonical m (h y)
  let o := simpleTableHY m len h x
  let order := simpleOrder l (fun y : Y => h y.val)
  have hperm : order.Perm (Finset.univ : Finset Y).toList := List.mergeSort_perm _ _
  have hn := hperm.nodup_iff.mpr (Finset.nodup_toList _)
  have full (y : Y) : y ∈ order := hperm.mem_iff.mpr (by simp)
  have restrict_sum (f : ι → ℕ) : ∑ z : Y, f z.val = ∑ z, if len z ≤ len x then f z else 0 := by
    rw [←Finset.subtype_univ (fun z : ι => len z ≤ len x),Finset.sum_subtype_eq_sum_filter f,Finset.sum_filter]
  have hroom : ∑ y, l y < m := by
    apply lt_of_le_of_lt _ room
    rw [show (∑ y,l y) = _ from restrict_sum len]
    exact Finset.sum_le_sum (fun _ _ => by split <;> omega)
  obtain ⟨place,nesting⟩ := lemma_3_3 l (fun y => hl y.val) (fun y : Y => c y.val) order hn full hroom
  have hp : IsCatalanPlacement l (fun y : Y => c y.val) o :=
    ⟨place,nesting,(home_prefix l _ order hn).2⟩
  let w := runLengthHY m len h x
  let k := w/s
  obtain ⟨j,hj,cover⟩ := cover_run hp (fun y => hl y.val) hroom (c x) s (hl x)
  let A := window (c x) s k j
  change w ≤ mass l (fun y => c y.val ∈ A) at cover
  dsimp only
  refine ⟨j,hj,?_⟩
  have msum : mass l (fun y => c y.val ∈ A) = ∑ y : ι, if c y ∈ A then shortLen len x y else 0 := by
    rw [mass_sum, restrict_sum (fun y => if c y ∈ A then len y else 0)]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hc : c y ∈ A <;> by_cases hs : len y ≤ len x <;> simp [shortLen,hc,hs]
  rw [msum,split_sum _ x] at cover
  let n (y : {y : ι // y ≠ x}) := if c y.val ∈ A then shortLen len x y.val else 0
  have bound : k*s ≤ s + ∑ y, n y := by
    apply (Nat.div_mul_le_self w s).trans (cover.trans _)
    apply Nat.add_le_add_right
    by_cases hx : c x ∈ A <;> simp [hx,shortLen,s]
  have hs : (0:ℝ) < s := by exact_mod_cast hl x
  have hb : (k:ℝ)*s ≤ s + ∑ y, (n y : ℝ) := by exact_mod_cast bound
  have scale : tally (wt len x) A (fun y => c y.val) = (∑ y, (n y : ℝ)) / s := by
    rw [Finset.sum_div]; apply Finset.sum_congr rfl
    intro y _
    by_cases hc : c y.val ∈ A <;> simp [wt,n,hc,s]
  change (k : ℝ)-1 ≤ tally (wt len x) A (fun y => c y.val)
  rw [scale,le_div_iff₀ hs]
  linarith

end RunMoment

open MeasureTheory CatalanHashing.Dynamic RunLengthAux
open scoped Classical ENNReal BigOperators
namespace RunMoment

open Real
variable {m : ℕ} [NeZero m] {ι : Type} [Fintype ι]

/-- Condition on the distinguished item's hash. The other coordinates retain their product law. -/
theorem anchored (x : ι) (F : Fin m → ({y : ι // y ≠ x} → Fin m) → ℝ≥0∞) :
    let obs := fun h : Hash ι => F (canonical m (h x)) (fun y => canonical m (h y.val))
    Measurable obs ∧ ∀ B, (∀ q, (∫⁻ g : Hash {y : ι // y ≠ x},
      F q (fun y => canonical m (g y)) ∂law _) ≤ B) → (∫⁻ h, obs h ∂law ι) ≤ B := by
  let J := {y : ι // y ≠ x}
  let f (p : Hash J × unitInterval) := F (canonical m p.2) (fun y => canonical m (p.1 y))
  have hf : Measurable f :=
    (measurable_of_finite (fun p : Fin m × (J → Fin m) => F p.1 p.2)).comp
      (((measurable_canonical m).comp measurable_snd).prodMk
        (measurable_pi_lambda _ (fun y => (measurable_canonical m).comp ((measurable_pi_apply y).comp measurable_fst))))
  have sp := split_law x
  refine ⟨hf.comp sp.measurable,fun B hb => ?_⟩
  calc
    _ = ∫⁻ p, f p ∂(law J).prod volume := sp.lintegral_comp hf
    _ ≤ ∫⁻ _ : unitInterval, B ∂volume := by
      rw [lintegral_prod_symm _ hf.aemeasurable]
      exact lintegral_mono (fun u => hb (canonical m u))
    _ = B := by simp

/-- The exponential test for excess load in one candidate window. -/
noncomputable def gauge (m : ℕ) [NeZero m] (len : ι → ℕ) (x : ι) (t : ℝ)
    (k j : ℕ) (h : Hash ι) : ℝ≥0∞ :=
  ENNReal.ofReal (exp (-t*((k:ℝ)-1))) *
  ENNReal.ofReal (exp (t * tally (wt len x) (window (canonical m (h x)) (len x) k j)
    (fun y => canonical m (h y.val))))

theorem gauge_bound (len : ι → ℕ) (hl : ∀ y, 1 ≤ len y) {α : ℝ}
    (load : ∑ y, (len y : ℝ) ≤ α*m) (x : ι) {t : ℝ} (ht : 0 ≤ t)
    (k j : ℕ) (hj : j ≤ k) :
    Measurable (gauge m len x t k j) ∧ (∫⁻ h, gauge m len x t k j h ∂law ι) ≤
      ENNReal.ofReal (exp (t+2*α*(exp t-1)) * exp (-(t-α*(exp t-1))*(k:ℝ))) := by
  let J := {y : ι // y ≠ x}
  let w := wt len x
  let F (q : Fin m) (c : J → Fin m) := ENNReal.ofReal (exp (t*tally w (window q (len x) k j) c))
  obtain ⟨hf,hb⟩ := anchored x F
  refine ⟨measurable_const.mul hf,?_⟩
  have bpos : 0 ≤ exp t-1 := sub_nonneg.mpr (one_le_exp ht)
  have hm : (0:ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hs : (0:ℝ) < len x := by exact_mod_cast hl x
  have bound := hb (ENNReal.ofReal (exp (α*((k:ℝ)+2)*(exp t-1)))) (by
    intro q
    let A := window q (len x) k j
    apply (mgf w (wt_mem hl x) A t ht).trans
    apply ENNReal.ofReal_le_ofReal
    apply exp_le_exp.mpr
    have hh : (A.card:ℝ) ≤ ((k:ℝ)+2)*len x := by exact_mod_cast window_card q (len x) k j hj
    calc
      _ ≤ ((((k:ℝ)+2)*len x)/m*(exp t-1))*(α*m/len x) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hh hm.le) bpos)
          (wt_total hl x load) (Finset.sum_nonneg (fun y _ => (wt_mem hl x y).1))
          (mul_nonneg (by positivity) bpos)
      _ = _ := by field_simp)
  unfold gauge
  rw [lintegral_const_mul _ hf]
  refine (mul_le_mul_right bound _).trans_eq ?_
  rw [←ENNReal.ofReal_mul (exp_pos _).le, ←exp_add, ←exp_add]
  congr 2
  ring

/-- Any fixed load bound below one admits a strictly positive exponential decay rate. -/
theorem tilt {α : ℝ} (ha0 : 0 ≤ α) (ha : α < 1) : ∃ t : ℝ, 0 < t ∧ 0 < t-α*(exp t-1) := by
  let t := (1-α)/2
  have ht : 0 < t := by dsimp [t]; linarith
  have hsmall : 0 < 1-t := by dsimp [t]; linarith
  have hαt : α < 1-t := by dsimp [t]; linarith
  have bound : exp t ≤ 1/(1-t) := by
    apply (le_div_iff₀ hsmall).mpr
    have h := add_one_le_exp (-t)
    have h' : 1-t ≤ exp (-t) := by linarith
    calc
      exp t * (1-t) ≤ exp t * exp (-t) := mul_le_mul_of_nonneg_left h' (exp_pos _).le
      _ = 1 := by rw [←exp_add]; simp
  refine ⟨t,ht,sub_pos.mpr ?_⟩
  have hlt : α*(t/(1-t)) < t := by
    rw [←mul_div_assoc,div_lt_iff₀ hsmall]
    nlinarith [mul_pos ht (sub_pos.mpr hαt)]
  apply lt_of_le_of_lt _ hlt
  apply mul_le_mul_of_nonneg_left _ ha0
  calc
    exp t-1 ≤ 1/(1-t)-1 := by linarith
    _ = t/(1-t) := by field_simp; ring

end RunMoment

open MeasureTheory CatalanHashing.Dynamic RunLengthAux
open scoped Classical ENNReal BigOperators
namespace RunMoment

open Real
variable {m : ℕ} [NeZero m] {ι : Type} [Fintype ι]

/-- Sum over all possible placements of the window at this scale. -/
noncomputable def shell (m : ℕ) [NeZero m] (len : ι → ℕ) (x : ι) (t : ℝ) (k : ℕ) (h : Hash ι) : ℝ≥0∞ :=
  ∑ j : Fin (k+1), ((k:ℝ≥0∞)+1)^2 * gauge m len x t k j.val h

noncomputable def majorant (α t : ℝ) (k : ℕ) : ℝ :=
  ((k:ℝ)+1)^3 * (exp (t+2*α*(exp t-1)) * exp (-(t-α*(exp t-1))*(k:ℝ)))

theorem majorant_nonneg (α t : ℝ) (k : ℕ) : 0 ≤ majorant α t k := by unfold majorant; positivity

theorem majorant_summable {α t : ℝ} (hd : 0 < t-α*(exp t-1)) : Summable (majorant α t) := by
  have a (n : ℕ) := summable_pow_mul_exp_neg_nat_mul n hd
  have h := ((((a 3).add ((a 2).mul_left 3)).add ((a 1).mul_left 3)).add (a 0)).mul_left (exp (t+2*α*(exp t-1)))
  apply h.congr
  intro k
  simp only [majorant,pow_zero,pow_one]
  ring

theorem selected_term (k j : ℕ) (hj : j ≤ k) (a : ℝ≥0∞) (f : ℕ → ℝ≥0∞) (hf : 1 ≤ f j) :
    a ≤ ∑ z : Fin (k+1), a*f z.val := by
  let z : Fin (k+1) := ⟨j,Nat.lt_succ_of_le hj⟩
  have pick := Finset.single_le_sum (s := Finset.univ) (f := fun i : Fin (k+1) => a*f i.val)
    (fun _ _ => bot_le) (Finset.mem_univ z)
  change a*f j ≤ _ at pick
  exact (show a ≤ a*f j by simpa using mul_le_mul_right hf a).trans pick

theorem point_bounds (len : ι → ℕ) (hl : ∀ y, 1 ≤ len y) (room : ∑ y, len y < m)
    (x : ι) {t : ℝ} (ht : 0 ≤ t) (h : Hash ι) :
    (runLengthHY m len h x : ℝ≥0∞) ≤ len x * (∑' k, shell m len x t k h) ∧
    (runLengthHY m len h x : ℝ≥0∞)^2 ≤ (len x : ℝ≥0∞)^2 * (∑' k, shell m len x t k h) := by
  let w := runLengthHY m len h x
  let s := len x
  let k := w/s
  obtain ⟨j,hj,high⟩ := witness len hl room h x
  let a := tally (wt len x) (window (canonical m (h x)) s k j) (fun y => canonical m (h y.val))
  change (k:ℝ)-1 ≤ a at high
  have unit : (1 : ℝ≥0∞) ≤ gauge m len x t k j h := by
    unfold gauge
    rw [←ENNReal.ofReal_mul (exp_pos _).le,←exp_add]
    change 1 ≤ ENNReal.ofReal (exp (-t*((k:ℝ)-1)+t*a))
    rw [←ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    exact one_le_exp (by nlinarith [mul_nonneg ht (sub_nonneg.mpr high)])
  change j ≤ k at hj
  have here : ((k:ℝ≥0∞)+1)^2 ≤ shell m len x t k h :=
    selected_term k j hj _ (fun i => gauge m len x t k i h) unit
  have ev := here.trans (ENNReal.le_tsum (f := fun i => shell m len x t i h) k)
  have wn : w ≤ s*(k+1) := (Nat.lt_mul_div_succ w (hl x)).le
  have wle : (w:ℝ≥0∞) ≤ s*((k:ℝ≥0∞)+1) := by exact_mod_cast wn
  have ke : (k:ℝ≥0∞)+1 ≤ ((k:ℝ≥0∞)+1)^2 := by
    have n : k+1 ≤ (k+1)^2 := by nlinarith
    exact_mod_cast n
  refine ⟨wle.trans (mul_le_mul_right (ke.trans ev) _),?_⟩
  apply (pow_le_pow_left' wle 2).trans
  rw [mul_pow]
  exact mul_le_mul_right ev _

theorem expectation_shell (len : ι → ℕ) (hl : ∀ y, 1 ≤ len y) {α t : ℝ} (ht : 0 ≤ t)
    (load : (∑ y,(len y : ℝ)) ≤ α*m) (x : ι) (k : ℕ) :
    Measurable (shell m len x t k) ∧ (∫⁻ h, shell m len x t k h ∂law ι) ≤ ENNReal.ofReal (majorant α t k) := by
  have hb (j : Fin (k+1)) := gauge_bound len hl load x ht k j.val (Nat.le_of_lt_succ j.isLt)
  refine ⟨Finset.measurable_sum _ (fun j _ => measurable_const.mul (hb j).1),?_⟩
  unfold shell
  rw [lintegral_finsetSum Finset.univ (f := fun (j : Fin (k+1)) h => ((k:ℝ≥0∞)+1)^2 * gauge m len x t k j.val h) (fun j _ => measurable_const.mul (hb j).1)]
  calc
    _ ≤ ∑ _j : Fin (k+1), ((k:ℝ≥0∞)+1)^2 *
        ENNReal.ofReal (exp (t+2*α*(exp t-1)) * exp (-(t-α*(exp t-1))*(k:ℝ))) := by
      apply Finset.sum_le_sum
      intro j _
      rw [lintegral_const_mul _ (hb j).1]
      exact mul_le_mul_right (hb j).2 _
    _ = _ := by
      rw [majorant,ENNReal.ofReal_mul (show 0 ≤ ((k:ℝ)+1)^3 by positivity),
        ENNReal.ofReal_pow (by positivity : (0:ℝ) ≤ k+1),ENNReal.ofReal_add (by positivity : (0:ℝ) ≤ k) zero_le_one]
      simp [pow_succ,mul_assoc]


theorem moments (α : ℝ) (hα : α < 1) :
    ∃ C : ℝ, ∀ (m : ℕ) [NeZero m] (ι : Type) [Fintype ι] (len : ι → ℕ), (∀ x, 1 ≤ len x) →
      (∑ x, (len x : ℝ)) ≤ α * m → ∀ x : ι,
        ∫⁻ h : ι → unitInterval, (runLengthHY m len h x : ℝ≥0∞) ∂(Measure.pi fun _ => volume) ≤
            ENNReal.ofReal (C * len x) ∧
        ∫⁻ h : ι → unitInterval, ((runLengthHY m len h x : ℝ≥0∞) ^ 2)
            ∂(Measure.pi fun _ => volume) ≤ ENNReal.ofReal (C * (len x : ℝ) ^ 2) := by
  let β := max 0 α
  have hb : β < 1 := max_lt (by norm_num) hα
  obtain ⟨t,ht,hd⟩ := tilt (le_max_left 0 α) hb
  let C := ∑' k, majorant β t k
  have hC : 0 ≤ C := tsum_nonneg (majorant_nonneg β t)
  refine ⟨C,?_⟩
  intro m inst ι inst' len hl load x
  have hm : (0:ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hload := load.trans (mul_le_mul_of_nonneg_right (le_max_right 0 α) hm.le)
  have roomR := lt_of_le_of_lt hload (show β*(m:ℝ) < m by nlinarith [mul_pos hm (sub_pos.mpr hb)])
  have room : ∑ y, len y < m := by exact_mod_cast roomR
  let Z (h : Hash ι) := ∑' k, shell m len x t k h
  have sh (k : ℕ) := expectation_shell len hl ht.le hload x k
  have hZ : Measurable Z := Measurable.tsum (fun k => (sh k).1)
  have total : (∫⁻ h, Z h ∂law ι) ≤ ENNReal.ofReal C := by
    change (∫⁻ h, ∑' k, shell m len x t k h ∂law ι) ≤ _
    rw [lintegral_tsum (fun k => (sh k).1.aemeasurable)]
    exact (ENNReal.tsum_le_tsum (fun k => (sh k).2)).trans_eq
      (ENNReal.ofReal_tsum_of_nonneg (majorant_nonneg β t) (majorant_summable hd)).symm
  have p := point_bounds len hl room x ht.le
  constructor
  · calc
      _ ≤ ∫⁻ h, (len x : ℝ≥0∞)*Z h ∂law ι := lintegral_mono (fun h => (p h).1)
      _ ≤ (len x : ℝ≥0∞)*ENNReal.ofReal C := by rw [lintegral_const_mul _ hZ]; exact mul_le_mul_right total _
      _ = _ := by rw [mul_comm C,ENNReal.ofReal_mul (Nat.cast_nonneg _)]; simp
  · calc
      _ ≤ ∫⁻ h, (len x : ℝ≥0∞)^2*Z h ∂law ι := lintegral_mono (fun h => (p h).2)
      _ ≤ (len x : ℝ≥0∞)^2*ENNReal.ofReal C := by rw [lintegral_const_mul _ hZ]; exact mul_le_mul_right total _
      _ = _ := by rw [mul_comm C,ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_pow (Nat.cast_nonneg _)]; simp

end RunMoment

/-- Lemma 4.2. For every load bound `α < 1` there is a constant `C` (depending on `α` only) such
that, for every table and every item set of load at most `α` with independent uniform hashes,
the length `W_x` of the run of `H_Y` containing `c(x)` satisfies `E[W_x] ≤ C |x|` and
`E[W_x²] ≤ C |x|²`. -/
theorem solution (α : ℝ) (hα : α < 1) :
    ∃ C : ℝ, ∀ (m : ℕ) [NeZero m] (ι : Type) [Fintype ι] (len : ι → ℕ), (∀ x, 1 ≤ len x) →
      (∑ x, (len x : ℝ)) ≤ α * m → ∀ x : ι,
        ∫⁻ h : ι → unitInterval, (runLengthHY m len h x : ℝ≥0∞) ∂(Measure.pi fun _ => volume) ≤
            ENNReal.ofReal (C * len x) ∧
        ∫⁻ h : ι → unitInterval, ((runLengthHY m len h x : ℝ≥0∞) ^ 2)
            ∂(Measure.pi fun _ => volume) ≤ ENNReal.ofReal (C * (len x : ℝ) ^ 2) := RunMoment.moments α hα
