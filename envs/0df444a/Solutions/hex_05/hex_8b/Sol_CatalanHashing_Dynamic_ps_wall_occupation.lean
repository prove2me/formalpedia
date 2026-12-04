-- Prove2me | solution 1 for CatalanHashing.Dynamic.ps_wall_occupation
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-03T17:57:22.246552+00:00
-- url     : https://prove2.me/submissions/f619889c-a02a-446e-988c-326f24ebed2f

import Theorems.hex_6e.hex_70.Thm_CatalanHashing_Dynamic_lemma_3_3
import Theorems.hex_75.hex_07.Thm_CatalanHashing_Dynamic_fsch_clock_correct

open CatalanHashing.Dynamic MeasureTheory
open scoped ENNReal Classical
namespace FSCHDeadline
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
end FSCHDeadline

open MeasureTheory Set Filter
open scoped Classical ENNReal Interval
namespace CatalanHashing.Dynamic.PSService
variable {ι : Type*} [Fintype ι]
private theorem rate_m (a d : ι → ℝ) : Measurable (rate a d) := by
  let b (t : ℝ) (i : ι) := decide (a i ≤ t ∧ t < d i)
  have hb : Measurable b := measurable_pi_lambda _ (fun i => by
    have eq (p : Prop) [Decidable p] : (if p then true else false) = decide p := by by_cases h : p <;> simp [h]
    have hp : MeasurableSet {t : ℝ | a i ≤ t ∧ t < d i} :=
      (measurableSet_le (measurable_const (a := a i)) measurable_id).inter (measurableSet_lt measurable_id (measurable_const (a := d i)))
    simpa only [b,eq] using (measurable_const (a := true)).ite
      hp (measurable_const (a := false)))
  let read (v : ι → Bool) : ℝ := ((Finset.univ.filter (fun i => v i)).card : ℝ)⁻¹
  convert (measurable_of_finite read).comp hb using 1
  funext t
  simp [rate,active,read,b,Function.comp_def]

private theorem rate_nn (a d : ι → ℝ) (t : ℝ) : 0 ≤ rate a d t := by unfold rate; positivity
private theorem rate_le (a d : ι → ℝ) (t : ℝ) : rate a d t ≤ 1 := by
  by_cases h : (active a d t).card = 0
  · simp [rate,h]
  · apply inv_le_one_of_one_le₀
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr h

private theorem rate_int (a d : ι → ℝ) (l r : ℝ) : IntervalIntegrable (rate a d) volume l r := by
  apply (intervalIntegrable_const (μ := volume) (a := l) (b := r) (c := (1:ℝ))).mono_fun
    (rate_m a d).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun t => by simpa [Real.norm_eq_abs,abs_of_nonneg (rate_nn a d t)] using rate_le a d t)

private theorem recv_add (a d : ι → ℝ) (l t r : ℝ) :
    received a d l t + received a d t r = received a d l r :=
  intervalIntegral.integral_add_adjacent_intervals (rate_int ..) (rate_int ..)

private theorem recv_pos (a d : ι → ℝ) {x : ι} {l r : ℝ} (hx : a x ≤ l) (hl : l < r)
    (he : r ≤ d x) : 0 < received a d l r := by
  have lower (t : ℝ) (ht : t ∈ Ioo l r) : (Fintype.card ι : ℝ)⁻¹ ≤ rate a d t := by
    have hm : x ∈ active a d t := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx.trans ht.1.le,ht.2.trans_le he⟩
    have pos : 0 < (active a d t).card := Finset.card_pos.mpr ⟨x,hm⟩
    exact inv_anti₀ (by exact_mod_cast pos) (by exact_mod_cast Finset.card_le_univ (active a d t))
  have h := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) hl.le intervalIntegrable_const
    (rate_int a d l r) lower
  have hcard : 0 < (Fintype.card ι : ℝ) := by letI : Nonempty ι := ⟨x⟩; exact_mod_cast Fintype.card_pos
  exact lt_of_lt_of_le (by rw [intervalIntegral.integral_const]; simp; exact mul_pos (sub_pos.mpr hl) (inv_pos.mpr hcard)) h

private theorem recv_congr_before (a d e : ι → ℝ) {l t : ℝ} (hlt : l ≤ t)
    (agree : ∀ i, d i = e i ∨ t ≤ min (d i) (e i)) :
    received a d l t = received a e l t := by
  have eq (u : ℝ) (hu : u ∈ Ioo l t) : rate a d u = rate a e u := by
    have same : active a d u = active a e u := by
      ext i
      rcases agree i with h | h
      · simp [active,h]
      · simp [active,hu.2.trans_le (h.trans (min_le_left ..)),hu.2.trans_le (h.trans (min_le_right ..))]
    rw [rate,rate,same]
  exact le_antisymm
    (intervalIntegral.integral_mono_on_of_le_Ioo hlt (rate_int ..) (rate_int ..) (fun u hu => (eq u hu).le))
    (intervalIntegral.integral_mono_on_of_le_Ioo hlt (rate_int ..) (rate_int ..) (fun u hu => (eq u hu).ge))

open FairSojourn
private theorem clock_sub (a d : ι → ℝ) (l r : ℝ) :
    wallClock a d r - wallClock a d l = received a d l r := by
  unfold wallClock; linarith [recv_add a d 0 l r]

private theorem clock_mono (a d : ι → ℝ) : Monotone (wallClock a d) := by
  intro u v h
  apply sub_nonneg.mp
  rw [clock_sub]
  exact intervalIntegral.integral_nonneg h (fun t _ => rate_nn a d t)

open Filter Topology
private theorem clock_substitution (a d : ι → ℝ) (l r : ℝ) (h : l ≤ r) (g : ℝ → ℝ≥0∞) :
    ∫⁻ v in Icc (wallClock a d l) (wallClock a d r), g v =
    ∫⁻ t in Icc l r, ENNReal.ofReal (rate a d t) * g (wallClock a d t) := by
  let V := wallClock a d
  let E := Set.range a ∪ Set.range d
  let S := Icc l r \ E
  have fin : E.Finite := (finite_range a).union (finite_range d)
  have cnt : Continuous V := intervalIntegral.continuous_primitive (rate_int a d) 0
  have mon : Monotone V := clock_mono a d
  have whole : V '' (Icc l r) = Icc (V l) (V r) := by
    apply Set.Subset.antisymm _ (intermediate_value_Icc h cnt.continuousOn)
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨mon ht.1,mon ht.2⟩
  have aS : S =ᵐ[volume] Icc l r := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (fin.countable.measure_zero volume)] with t ht
    change (t ∈ Icc l r ∧ t ∉ E) = (t ∈ Icc l r)
    simp [ht]
  have aV : V '' S =ᵐ[volume] Icc (V l) (V r) := by
    rw [← whole]
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp ((fin.image V).countable.measure_zero volume)] with v hv
    apply propext
    constructor
    · rintro ⟨t,ht,rfl⟩; exact ⟨t,ht.1,rfl⟩
    · rintro ⟨t,ht,rfl⟩
      exact ⟨t,⟨ht,fun bad => hv ⟨t,bad,rfl⟩⟩,rfl⟩
  have deriv (t : ℝ) (ht : t ∈ S) : HasDerivWithinAt V (rate a d t) S t := by
    have near (i : ι) : ∀ᶠ u in 𝓝 t, (a i ≤ u ∧ u < d i) ↔ (a i ≤ t ∧ t < d i) := by
      have ha : t ≠ a i := fun he => ht.2 (Or.inl ⟨i,he.symm⟩)
      have hd : t ≠ d i := fun he => ht.2 (Or.inr ⟨i,he.symm⟩)
      rcases lt_or_gt_of_ne ha with ha | ha
      · filter_upwards [gt_mem_nhds ha] with u hu
        simp [not_le.mpr hu,not_le.mpr ha]
      · rcases lt_or_gt_of_ne hd with hd | hd
        · filter_upwards [lt_mem_nhds ha,gt_mem_nhds hd] with u hu hu'
          simp [hu.le,ha.le,hu',hd]
        · filter_upwards [lt_mem_nhds hd] with u hu
          simp [not_lt.mpr hu.le,not_lt.mpr hd.le]
    have locally : rate a d =ᶠ[𝓝 t] (fun _ => rate a d t) := by
      filter_upwards [eventually_all.mpr near] with u hu
      have eq : active a d u = active a d t := by ext i; simp [active,hu i]
      simp [rate,eq]
    apply HasDerivAt.hasDerivWithinAt
    apply intervalIntegral.integral_hasDerivAt_right (rate_int ..) (rate_m a d).stronglyMeasurable.stronglyMeasurableAtFilter
    exact continuousAt_const.congr_of_eventuallyEq locally
  rw [← Measure.restrict_congr_set aV,← Measure.restrict_congr_set aS]
  exact lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn (measurableSet_Icc.diff fin.measurableSet)
    deriv (mon.monotoneOn _) g
open FairSojourn
private theorem unit_affine (g : ℝ → ℝ≥0∞) (s b : ℝ) (hb : 0 < b) :
    ENNReal.ofReal b * (∫⁻ u : unitInterval, g (s + u.val*b)) = ∫⁻ v in Icc s (s+b), g v := by
  let f (u : ℝ) := s + u*b
  have rng : f '' Icc 0 1 = Icc s (s+b) := by
    ext t
    constructor
    · rintro ⟨u,⟨lo,hi⟩,rfl⟩
      dsimp [f]; constructor <;> nlinarith
    · rintro ⟨lo,hi⟩
      refine ⟨(t-s)/b,⟨div_nonneg (by linarith) hb.le,(div_le_one hb).mpr (by linarith)⟩,?_⟩
      dsimp [f]; field_simp; ring
  have hm : Monotone f := fun p q h => add_le_add_right (mul_le_mul_of_nonneg_right h hb.le) _
  have deriv (t : ℝ) : HasDerivAt f b t := by
    simpa [f] using (((hasDerivAt_id' t).mul_const b).const_add s)
  have eq := lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Icc
    (fun t (_ : t ∈ Icc (0:ℝ) 1) => (deriv t).hasDerivWithinAt) (hm.monotoneOn _) g
  rw [rng,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at eq
  have lift := unitInterval.measurableEmbedding_coe.lintegral_map (μ := (volume : Measure unitInterval)) (fun u => g (f u))
  rw [unitInterval.measurePreserving_coe.map_eq] at lift
  exact (congrArg (fun q => ENNReal.ofReal b*q) lift.symm).trans eq.symm

private theorem tag_population (len : ι → ℕ) (tags : List (ι × ℝ)) (a d : ι → ℝ)
    (hv : Valid (fun i => (len i : ℝ)) a d)
    (perm : (tags.map Prod.fst).Perm (Finset.univ : Finset ι).toList)
    (tagok : ∀ p ∈ tags, p.2 = wallClock a d (d p.1))
    (t : ℝ) (i : ι) (ht : t ∈ Ioo (a i) (d i)) :
    activeCount len tags (wallClock a d t) = (active a d t).card := by
  let V := wallClock a d
  have mono := clock_mono a d
  have strict_before (q : ℝ) (hq : q < t) : V q < V t := by
    let b := max q (a i)
    have lt : b < t := max_lt hq ht.1
    have pos := recv_pos a d (x := i) (le_max_right q (a i)) lt ht.2.le
    have eq := clock_sub a d b t
    exact (mono (le_max_left q (a i))).trans_lt (sub_pos.mp (eq.trans_gt pos))
  have strict_after (q : ℝ) (hq : t < q) : V t < V q := by
    let b := min q (d i)
    have lt : t < b := lt_min hq ht.2
    have pos := recv_pos a d (x := i) ht.1.le lt (min_le_right q (d i))
    have eq := clock_sub a d t b
    exact (sub_pos.mp (eq.trans_gt pos)).trans_le (mono (min_le_left q (d i)))
  let P := fun j => a j ≤ t ∧ t < d j
  have eq (p : ι × ℝ) (hp : p ∈ tags) : (p.2 - len p.1 ≤ V t ∧ V t < p.2) ↔ P p.1 := by
    have finish := tagok p hp
    have start : p.2 - len p.1 = V (a p.1) := by
      have work := (clock_sub a d (a p.1) (d p.1)).trans (hv p.1).2
      dsimp only [V]; linarith
    rw [start,finish]
    constructor
    · rintro ⟨lo,hi⟩
      exact ⟨le_of_not_gt (fun hn => lo.not_gt (strict_after _ hn)),
        lt_of_not_ge (fun hn => hi.not_ge (mono hn))⟩
    · rintro ⟨lo,hi⟩
      exact ⟨mono lo,strict_after _ hi⟩
  have nd := perm.nodup_iff.mpr (Finset.nodup_toList _)
  have all : (tags.map Prod.fst).toFinset = Finset.univ := by
    ext j; simp only [List.mem_toFinset,perm.mem_iff,Finset.mem_toList]
  unfold activeCount
  rw [← List.countP_eq_length_filter]
  have count := nd.card_eq_countP (P := P)
  rw [all] at count
  change _ = (Finset.univ.filter P).card
  rw [count,List.countP_map]
  apply List.countP_congr
  intro p hp
  simpa [Function.comp_def,V] using eq p hp
private theorem lookup_mem (tags : List (ι × ℝ)) (nd : (tags.map Prod.fst).Nodup)
    (p : ι × ℝ) (hp : p ∈ tags) : tags.lookup p.1 = some p.2 := by
  induction tags with
  | nil => simp at hp
  | cons q qs ih =>
    obtain ⟨qk,qv⟩ := q
    simp only [List.map_cons,List.nodup_cons] at nd
    rcases List.mem_cons.mp hp with rfl | hp
    · simp [List.lookup_cons]
    · have hn : p.1 ≠ qk := fun he => nd.1 (he ▸ List.mem_map_of_mem (f := Prod.fst) hp)
      have hb : (p.1 == qk) = false := beq_eq_false_iff_ne.mpr hn
      simpa only [List.lookup_cons,hb] using ih nd.2 hp

private theorem label_finish (tags : List (ι × ℝ)) (perm : (tags.map Prod.fst).Perm (Finset.univ : Finset ι).toList)
    (F : ι → ℝ) (tags_ok : ∀ p ∈ tags, p.2 = F p.1) (i : ι) :
    (tags.lookup i).getD 0 = F i := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (perm.mem_iff.mpr (show i ∈ (Finset.univ : Finset ι).toList by simp))
  rw [lookup_mem tags (perm.nodup_iff.mpr (Finset.nodup_toList _)) p hp]
  exact tags_ok p hp

private theorem active_card_m (a d : ι → ℝ) : Measurable (fun t => (active a d t).card) := by
  let b (t : ℝ) (i : ι) := decide (a i ≤ t ∧ t < d i)
  have hb : Measurable b := measurable_pi_lambda _ (fun i => by
    have eq (p : Prop) [Decidable p] : (if p then true else false) = decide p := by by_cases h : p <;> simp [h]
    have hp : MeasurableSet {t : ℝ | a i ≤ t ∧ t < d i} :=
      (measurableSet_le (measurable_const (a := a i)) measurable_id).inter (measurableSet_lt measurable_id (measurable_const (a := d i)))
    simpa only [b,eq] using (measurable_const (a := true)).ite hp (measurable_const (a := false)))
  convert (measurable_of_finite (fun v : ι → Bool => (Finset.univ.filter (fun i => v i)).card)).comp hb using 1
  funext t; simp [active,b,Function.comp_def]

private theorem occupation (len : ι → ℕ) (tags : List (ι × ℝ)) (a d : ι → ℝ)
    (hv : Valid (fun i => (len i : ℝ)) a d) (pos : ∀ i, 0 < len i)
    (M : ℝ) (box : ∀ i, 0 ≤ a i ∧ d i ≤ M)
    (perm : (tags.map Prod.fst).Perm (Finset.univ : Finset ι).toList)
    (tagok : ∀ p ∈ tags, p.2 = wallClock a d (d p.1)) (k : ℕ) :
    (∫⁻ t in Icc 0 M, if k < (active a d t).card then (1:ℝ≥0∞) else 0) =
    ∑ i, ENNReal.ofReal (len i : ℝ) * serviceTail len tags i k := by
  let V := wallClock a d
  let F (t : ℝ) : ℝ≥0∞ := if k < (active a d t).card then 1 else 0
  let G (v : ℝ) : ℝ≥0∞ := if k < activeCount len tags v then 1 else 0
  let w (t : ℝ) := ENNReal.ofReal (rate a d t) * F t
  let E (i : ι) := Icc (a i) (d i)
  have fm : Measurable F := measurable_const.ite (measurableSet_lt measurable_const (active_card_m a d)) measurable_const
  have wm : Measurable w := (rate_m a d).ennreal_ofReal.mul fm
  have eq (i : ι) : ENNReal.ofReal (len i : ℝ) * serviceTail len tags i k = ∫⁻ t in E i, w t := by
    have q := label_finish tags perm (fun i => V (d i)) tagok i
    have start : V (d i) - len i = V (a i) := by linarith [(clock_sub a d (a i) (d i)).trans (hv i).2]
    have stop : V (a i) + len i = V (d i) := by linarith
    unfold serviceTail
    dsimp only []; rw [q,start]
    change ENNReal.ofReal (len i : ℝ) * (∫⁻ u : unitInterval, G (V (a i) + u.val * len i)) = _
    rw [unit_affine G _ _ (by exact_mod_cast pos i),stop,clock_substitution a d _ _ (hv i).1.le]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := E i) measurableSet_Icc,
      ae_restrict_of_ae (μ := (volume : Measure ℝ)) (volume.ae_ne (a i)),
      ae_restrict_of_ae (μ := (volume : Measure ℝ)) (volume.ae_ne (d i))] with t ht ha hd
    have int : t ∈ Ioo (a i) (d i) := ⟨lt_of_le_of_ne ht.1 ha.symm,lt_of_le_of_ne ht.2 hd⟩
    simp only [G,w,F,V,tag_population len tags a d hv perm tagok t i int]
  have split (i : ι) : (∫⁻ t in E i, w t) = ∫⁻ t in Icc 0 M, (E i).indicator w t := by
    rw [lintegral_indicator (s := E i) measurableSet_Icc,Measure.restrict_restrict measurableSet_Icc,
      Set.inter_eq_self_of_subset_left (show E i ⊆ Icc 0 M from Icc_subset_Icc (box i).1 (box i).2)]
  simp_rw [eq,split]
  rw [← lintegral_finsetSum _ (fun i _ => wm.indicator measurableSet_Icc)]
  apply lintegral_congr_ae
  have good (v : ι → ℝ) : ∀ᵐ t : ℝ, ∀ i, t ≠ v i := ae_all_iff.mpr (fun i => volume.ae_ne _)
  filter_upwards [ae_restrict_of_ae (s := Icc 0 M) (good d)] with t ht
  have term (i : ι) : (E i).indicator w t = if i ∈ active a d t then w t else 0 := by
    have iff : t ∈ E i ↔ i ∈ active a d t := by
      simp [E,active,Set.mem_Icc,lt_iff_le_and_ne,ht i]
    simp [Set.indicator,iff]
  change F t = ∑ i, (E i).indicator w t
  simp_rw [term]
  rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
  change F t = _
  by_cases yes : k < (active a d t).card
  · have hc : 0 < ((active a d t).card:ℝ) := by exact_mod_cast (Nat.zero_le k).trans_lt yes
    simp [w,F,yes,rate,ENNReal.ofReal_inv_of_pos hc,ENNReal.mul_inv_cancel,ne_of_gt (Nat.zero_le k |>.trans_lt yes)]
  · simp [w,F,yes]
private noncomputable def share (a d : ι → ℝ) (i : ι) :=
  (Ioc (a i) (d i)).indicator (rate a d)

private theorem share_nn (a d : ι → ℝ) (i : ι) (t : ℝ) : 0 ≤ share a d i t :=
  Set.indicator_nonneg (fun _ _ => rate_nn ..) _

private theorem share_int (a d : ι → ℝ) (i : ι) : Integrable (share a d i) := by
  apply (integrable_indicator_iff measurableSet_Ioc).2
  exact (rate_int a d (a i) (d i)).1

private theorem share_total (a d size : ι → ℝ) (hv : Valid size a d) (i : ι) :
    ∫ t, share a d i t = size i := by
  rw [share,integral_indicator measurableSet_Ioc,← intervalIntegral.integral_of_le (hv i).1.le]
  exact (hv i).2

/-- A job extending to a boundary gives a busy suffix whose arriving jobs
have supplied at least as much work as its entire elapsed wall time. -/
private theorem busy_witness (a d size : ι → ℝ) (hv : Valid size a d) (T : ℝ)
    (x : ι) (hx : a x < T) (hdx : T ≤ d x) :
    ∃ j, a j < T ∧ T-a j ≤ ∑ i ∈ Finset.univ.filter (fun i => a j ≤ a i ∧ a i < T), size i := by
  let busy (l : ℝ) := ∀ u ∈ Ico l T, (active a d u).Nonempty
  let S := Finset.univ.filter fun i => a i < T ∧ busy (a i)
  have xs : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx,
    fun u hu => ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu.1,hu.2.trans_le hdx⟩⟩⟩
  obtain ⟨j,hj,hm⟩ := S.exists_min_image a ⟨_,xs⟩
  obtain ⟨hjt,hbusy⟩ := (Finset.mem_filter.mp hj).2
  let s := Finset.univ.filter (fun i => a j ≤ a i ∧ a i < T)
  have older (i : ι) (ha : a i < a j) : d i < a j ∨ d i = a j := by
    apply le_iff_lt_or_eq.mp
    by_contra! crossed
    have hi : i ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha.trans hjt, fun u hu => ?_⟩
      rcases lt_or_ge u (a j) with h | h
      · exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu.1,h.trans crossed⟩⟩
      · exact hbusy u ⟨h,hu.2⟩
    exact ha.not_ge (hm i hi)
  have good (v : ι → ℝ) : ∀ᵐ t : ℝ, ∀ i, t ≠ v i := ae_all_iff.mpr (fun i => volume.ae_ne _)
  have eq : ∀ᵐ u : ℝ, u ∈ Ι (a j) T → (∑ i ∈ s, share a d i u) = 1 := by
    filter_upwards [good a,good d,volume.ae_ne T] with u ha hd ht hu
    rw [uIoc_of_le hjt.le] at hu
    have huT := lt_of_le_of_ne hu.2 ht
    have sub : active a d u ⊆ s := by
      intro i hi
      obtain ⟨_,ai,di⟩ := Finset.mem_filter.mp hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,ai.trans_lt huT⟩
      by_contra! bad
      have := le_iff_lt_or_eq.mpr (older i bad)
      linarith [hu.1]
    have point (i : ι) : share a d i u = if i ∈ active a d u then rate a d u else 0 := by
      by_cases h : i ∈ active a d u
      · obtain ⟨_,ai,di⟩ := Finset.mem_filter.mp h
        simp [share, h,show u ∈ Ioc (a i) (d i) from ⟨lt_of_le_of_ne ai (Ne.symm (ha i)),di.le⟩]
      · have no : u ∉ Ioc (a i) (d i) := by
          rintro ⟨ai,di⟩
          exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ai.le,lt_of_le_of_ne di (hd i)⟩)
        simp [share,h,no]
    have sf : s.filter (· ∈ active a d u) = active a d u := by ext i; simp [and_iff_right_of_imp (fun hi => sub hi)]
    have hc : ((active a d u).card:ℝ) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr (hbusy u ⟨hu.1.le,huT⟩)
    simp_rw [point]; rw [← Finset.sum_filter,sf,Finset.sum_const,nsmul_eq_mul,rate,mul_inv_cancel₀ hc]
  refine ⟨j,hjt,?_⟩
  calc T-a j = ∫ _ : ℝ in a j..T, (1:ℝ) := by simp
       _ = ∫ u in a j..T, ∑ i ∈ s, share a d i u := (intervalIntegral.integral_congr_ae eq).symm
       _ = ∑ i ∈ s, ∫ u in a j..T, share a d i u :=
          intervalIntegral.integral_finsetSum (fun i _ => (share_int a d i).intervalIntegrable)
       _ ≤ _ := by
          apply Finset.sum_le_sum
          intro i _
          rw [intervalIntegral.integral_of_le hjt.le,← share_total a d size hv i]
          exact setIntegral_le_integral (share_int a d i) (Eventually.of_forall (share_nn a d i))
open FairSojourn
private theorem drains_gap {m : ℕ} [NeZero m] (base gap : Fin m)
    (c : ι → Fin m) (a d size : ι → ℝ) (len : ι → ℕ)
    (hv : Valid size a d) (domin : ∀ i, size i ≤ len i)
    (floors : ∀ i, (cdist base (c i) : ℝ) ≤ a i ∧ a i < cdist base (c i) + 1)
    (gap_free : ¬ loadOccupied len c gap) :
    let T : ℝ := cdist base gap + 1
    ∀ i, a i < T → d i < T := by
  intro T x ha
  by_contra! ge_end
  obtain ⟨j,hj,hwork⟩ := busy_witness a d size hv T x ha ge_end
  let r := fun i => cdist base (c i)
  let b := cdist base gap
  let k := b - r j
  have index (i : ι) (hi : a i < T) : r i ≤ b := by
    by_contra! hn
    have H : ((b+1 : ℕ) : ℝ) ≤ r i := by exact_mod_cast hn
    dsimp [T,b,r] at *
    push_cast at H
    linarith [(floors i).1]
  have bj := index j hj
  let S := Finset.univ.filter (fun i => a j ≤ a i ∧ a i < T)
  let W := Finset.univ.filter (fun i => cdist (c i) gap ≤ k)
  have sub : S ⊆ W := by
    intro i hi
    obtain ⟨_,low,high⟩ := Finset.mem_filter.mp hi
    have bi := index i high
    have ri : r j ≤ r i := by
      by_contra! hn
      have H : ((r i+1 : ℕ) : ℝ) ≤ r j := by exact_mod_cast hn
      push_cast at H
      dsimp only [r] at H
      linarith [(floors i).2,(floors j).1]
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rw [FSCHDeadline.distance_from_cut base (c i) gap,if_pos bi]
    change b - r i ≤ b - r j
    omega
  have kb : k < m := lt_of_le_of_lt (Nat.sub_le ..) (FSCHDeadline.distance_lt base gap)
  have cap : ∑ i ∈ W, len i ≤ k := by
    by_contra! excess
    exact gap_free ⟨k,kb,excess⟩
  have tot : (∑ i ∈ S, size i) ≤ (k:ℝ) := calc
    _ ≤ ∑ i ∈ S, (len i:ℝ) := Finset.sum_le_sum (fun i _ => domin i)
    _ ≤ ∑ i ∈ W, (len i:ℝ) := Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.cast_nonneg _)
    _ ≤ _ := by exact_mod_cast cap
  have late := (floors j).2
  have keq : (k:ℝ) = (b:ℝ) - r j := by exact Nat.cast_sub bj
  change T - a j ≤ ∑ i ∈ S, size i at hwork
  change a j < (r j:ℝ) + 1 at late
  change (b:ℝ) + 1 - a j ≤ _ at hwork
  linarith

private theorem canonical_gap {m : ℕ} [NeZero m] (len : ι → ℕ) (hlen : ∀ i, 1 ≤ len i)
    (room : (∑ i, len i) < m) (c : ι → Fin m) :
    ∃ gap, ¬ loadOccupied len c gap ∧ lapStart m len c = shift gap 1 := by
  let order := (Finset.univ : Finset ι).toList
  let tab := bottomUp len c order
  have place := lemma_3_3 len hlen c order (Finset.nodup_toList _) (by simp [order]) room
  have hp : IsCatalanPlacement len c tab := ⟨place.1,place.2,(FSCHDeadline.home_prefix len c order (Finset.nodup_toList _)).2⟩
  obtain ⟨g,hg⟩ := FSCHDeadline.global_gap hp.1 room
  have gh : ¬loadOccupied len c g := fun h => ((FSCHDeadline.load_iff hlen hp room g).mp h) hg
  unfold lapStart
  generalize eq : (List.finRange m).find? _ = opt
  cases opt with
  | none =>
    have := List.find?_eq_none.mp eq g (by simp)
    simp [gh] at this
  | some g => exact ⟨g,by simpa using (List.find?_some (p := fun j => decide (¬loadOccupied len c j)) eq),rfl⟩

private theorem cut_completes {m : ℕ} [NeZero m] (len : ι → ℕ) (hlen : ∀ i, 1 ≤ len i)
    (room : (∑ i, len i) < m) (c : ι → Fin m) (a d size : ι → ℝ)
    (hv : Valid size a d) (domin : ∀ i, size i ≤ len i)
    (floors : ∀ i, (cdist (lapStart m len c) (c i) : ℝ) ≤ a i ∧ a i < cdist (lapStart m len c) (c i) + 1) :
    ∀ i, d i < m := by
  obtain ⟨g,hg,cut⟩ := canonical_gap len hlen room c
  let C := lapStart m len c
  have last : cdist C g = m-1 := by
    have mid : shift C (m-1) = g := by
      rw [show C = shift g 1 from cut,FSCHDeadline.shift_shift,show 1+(m-1)=m by have := g.isLt; omega]
      apply Fin.ext
      simp [shift,Nat.mod_eq_of_lt g.isLt]
    rw [← mid,FSCHDeadline.distance_shift C (m-1) (by have := g.isLt; omega)]
  have endeq : (cdist C g : ℝ)+1 = m := by
    rw [last,Nat.cast_sub (by have := g.isLt; omega : 1 ≤ m)]; push_cast; ring
  intro i
  apply (drains_gap C g c a d size len hv domin floors hg i _).trans_eq endeq
  have bound := FSCHDeadline.distance_lt C (c i)
  have v : ((cdist C (c i) + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast bound
  push_cast at v
  rw [endeq]
  exact (floors i).2.trans_le v

end CatalanHashing.Dynamic.PSService

open CatalanHashing.Dynamic FairSojourn PSService

theorem solution (m : ℕ) [NeZero m] {ι : Type*} [Fintype ι]
    (L : ι → ℕ) (pos : ∀ i, 1 ≤ L i) (room : (∑ i, L i) < m) (h : ι → unitInterval) (k : ℕ) :
    (let cut := FairSojourn.lapStart m L (fun i => canonical m (h i))
    let a := fun i => FairSojourn.arrival cut (h i)
    let d := ProcessorSharingLine.lineDepartures (fun i => (L i : ℝ)) a
    ∫⁻ u : unitInterval, if k < (PSService.active a d ((u : ℝ) * m)).card then (1 : ℝ≥0∞) else 0) =
    ∑ i, ENNReal.ofReal ((L i : ℝ) / m) * FairSojourn.serviceTail L (FairSojourn.finishTags m L h) i k := by
  let cut := lapStart m L (fun i => canonical m (h i))
  let a := fun i => arrival cut (h i)
  let d := ProcessorSharingLine.lineDepartures (fun i => (L i : ℝ)) a
  let F (t : ℝ) : ℝ≥0∞ := if k < (active a d t).card then 1 else 0
  have posm : (0:ℝ) < m := by exact_mod_cast NeZero.pos m
  obtain ⟨hv,perm,tags⟩ := fsch_clock_correct m L pos h
  have box (i : ι) : 0 ≤ a i ∧ d i ≤ m := by
    constructor
    · exact add_nonneg (Nat.cast_nonneg _) (Int.fract_nonneg _)
    · apply le_of_lt
      apply cut_completes L pos room (fun i => canonical m (h i)) a d _ hv (fun _ => le_rfl) _ i
      intro j
      exact ⟨le_add_of_nonneg_right (Int.fract_nonneg _),add_lt_add_right (Int.fract_lt_one _) _⟩
  have occ := occupation L _ a d hv pos (m:ℝ) box perm tags k
  have eq := unit_affine F 0 (m:ℝ) posm
  simp only [zero_add] at eq
  change (∫⁻ u : unitInterval, F (u.val*m)) = _
  apply (ENNReal.mul_right_inj (a := ENNReal.ofReal (m:ℝ)) (ENNReal.ofReal_ne_zero_iff.mpr posm) ENNReal.ofReal_ne_top).mp
  rw [eq,occ,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_assoc, ← ENNReal.ofReal_mul posm.le,show (m:ℝ) * ((L i:ℝ)/m) = L i by field_simp]
