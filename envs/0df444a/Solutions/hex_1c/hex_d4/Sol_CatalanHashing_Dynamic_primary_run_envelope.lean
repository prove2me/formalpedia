-- Prove2me | solution 1 for CatalanHashing.Dynamic.primary_run_envelope
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-03T15:34:00.835782+00:00
-- url     : https://prove2.me/submissions/64af8eea-65a3-4982-aa77-623052012a2c

import Theorems.hex_6e.hex_70.Thm_CatalanHashing_Dynamic_lemma_3_3
import Theorems.hex_14.hex_f7.Thm_CatalanHashing_Dynamic_lemma_4_2
import Definitions.hex_91.hex_8d.Def_CatalanHashing_Dynamic_WindowCharges
open MeasureTheory CatalanHashing.Dynamic
open scoped ENNReal Classical
namespace UnitParking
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


end UnitParking

open MeasureTheory CatalanHashing.Dynamic
open scoped Classical ENNReal
namespace UnitParking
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

omit [Fintype ι] in
theorem word_path {len : ι → ℕ} (hlen : ∀ x, 1 ≤ len x) {c : ι → Fin m} {occ : Occupancy m ι}
    (hp : IsCatalanPlacement len c occ) {x : ι} {d : Fin m} {j : ℕ} (hd : occ d = some (x,j)) :
    ∀ s, cdist (c x) s ≤ cdist (c x) d → occ s ≠ none := by
  obtain ⟨e,he,_⟩ := hp.1.2.1 x (len x - 1) (by have := hlen x; omega)
  obtain ⟨a,ha,_⟩ := hp.1.2.1 x 0 (hlen x)
  intro s hs
  simpa [shift_distance] using (hp.2.2 x a e ha he).2 (cdist (c x) s) (hs.trans (before_end hlen hp hd he))

omit [Fintype ι] in
theorem cut_word {len : ι → ℕ} (hlen : ∀ x, 1 ≤ len x) {c : ι → Fin m} {occ : Occupancy m ι}
    (hp : IsCatalanPlacement len c occ) {z d : Fin m} (hz : occ z = none) {x : ι} {j : ℕ}
    (hd : occ d = some (x,j)) : 0 < cdist z (c x) ∧ cdist z (c x) ≤ cdist z d := by
  have hn : ¬ cdist (c x) z ≤ cdist (c x) d := fun h => word_path hlen hp hd z h hz
  rw [distance_from_cut z (c x) z, distance_self, distance_from_cut z (c x) d] at hn
  split at hn <;> split at hn <;> omega

end UnitParking

open MeasureTheory CatalanHashing.Dynamic
open scoped Classical ENNReal
namespace UnitParking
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


end UnitParking


namespace DescriptorGaps
open UnitParking CatalanHashing.Dynamic.WindowCharges

private theorem gap_le_size {G : ℕ} (P : Fin G → Prop) (q : Fin G) : gap P q ≤ G := by
  unfold gap
  classical
  cases h : (List.range G).find? (fun j => decide (¬ P (shift q j))) with
  | none => exact le_rfl
  | some n => exact (List.mem_range.mp (List.find?_range_eq_some.mp h).2.1).le

private theorem gap_le_hole {G : ℕ} (P : Fin G → Prop) (q : Fin G) {j : ℕ} (hj : j<G)
    (hh : ¬P (shift q j)) : gap P q ≤ j := by
  classical
  unfold gap
  cases eq : (List.range G).find? (fun d => decide (¬P (shift q d))) with
  | none => have bad := List.find?_range_eq_none.mp eq j hj; simp [hh] at bad
  | some n =>
    change n ≤ j
    by_contra! h
    have bad := (List.find?_range_eq_some.mp eq).2.2 j h
    simp [hh] at bad

private theorem gap_run {G : ℕ} (P Q : Fin G → Prop) (q : Fin G) (inc : ∀ x, P x → Q x) :
    gap P q ≤ runLength Q q := by
  classical
  have z : shift q 0 = q := by apply Fin.ext; simp [shift,Nat.mod_eq_of_lt q.isLt]
  have zb : shiftBack q 0 = q := by apply Fin.ext; simp [shiftBack,Nat.mod_eq_of_lt q.isLt]
  by_cases hit : Q q
  · simp only [runLength,not_not.mpr hit,if_false]
    cases front : (List.range G).find? (fun j => decide (¬Q (shift q j))) with
    | none => exact gap_le_size _ _
    | some f =>
      cases back : (List.range G).find? (fun j => decide (¬Q (shiftBack q j))) with
      | none => exact gap_le_size _ _
      | some b =>
        have stop := List.find?_range_eq_some.mp front
        have hf : ¬Q (shift q f) := by simpa using stop.1
        have bound := gap_le_hole P q (List.mem_range.mp stop.2.1) (fun hh => hf (inc _ hh))
        have hb : b ≠ 0 := by
          rintro rfl
          have bad := (List.find?_range_eq_some.mp back).1
          simp [zb,hit] at bad
        change gap P q ≤ f+b-1
        exact bound.trans (by omega)
  · rw [runLength,if_pos hit]
    exact gap_le_hole P q (Nat.zero_lt_of_lt q.isLt) (fun h => hit (z ▸ inc _ h))

end DescriptorGaps

open UnitParking DescriptorGaps CatalanHashing.Dynamic.WindowCharges
open scoped NNReal Classical
namespace Envelope
variable {m : ℕ} {ι : Type} [Fintype ι]

private theorem counting (owner : Fin m → Option ι) (len : ι → ℕ)
    (cap : ∀ y,(Finset.univ.filter (fun d => owner d=some y)).card ≤ len y)
    (cells : Finset (Fin m)) (labels : Finset ι)
    (located : ∀ d∈cells, ∃ y ∈ labels, owner d=some y) :
    cells.card ≤ ∑ y ∈ labels, len y := by
  let fiber (y : ι) := Finset.univ.filter (fun d => owner d=some y)
  have sub : cells ⊆ labels.biUnion fiber := by
    intro d hd
    obtain ⟨y,hy,eq⟩ := located d hd
    exact Finset.mem_biUnion.mpr ⟨y,hy,by simp [fiber,eq]⟩
  exact (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun y _ => cap y)))

private theorem dominate (owner : Fin m → Option ι) (len : ι → ℕ) (c : ι → Fin m)
    (cap : ∀ y,(Finset.univ.filter (fun d => owner d=some y)).card ≤ len y)
    (path : ∀ d y, owner d=some y → ∀ e, cdist (c y) e ≤ cdist (c y) d → owner e≠none)
    (room : ∑ y,len y < m) (d : Fin m) (occupied : owner d ≠ none) : loadOccupied len c d := by
  have existsGap : ∃ z, owner z=none := by
    by_contra! full
    have h := counting owner len cap Finset.univ Finset.univ (fun e _ => by
      obtain ⟨y,hy⟩ := Option.ne_none_iff_exists'.mp (full e)
      exact ⟨y,Finset.mem_univ _,hy⟩)
    simp only [Finset.card_univ,Fintype.card_fin] at h
    omega
  let o : Occupancy m ι := fun e => (owner e).map (fun y => (y,0))
  have gap : ∃ z,o z=none := by obtain ⟨z,hz⟩ := existsGap; exact ⟨z,by simp [o,hz]⟩
  obtain ⟨z,hz,hfill⟩ := previous_gap gap d
  have hole : owner z=none := by simpa [o] using hz
  let k := cdist z d
  have kp : 0<k := Nat.pos_of_ne_zero (fun h => occupied ((distance_eq_zero h) ▸ hole))
  have km : k < m := distance_lt .. 
  let cells := (arc z (k+1)).erase z
  have hzmem := (arc_mem z z (n:=k+1) (by omega)).mpr (by rw [distance_self]; omega)
  have num : cells.card=k := by rw [Finset.card_erase_of_mem hzmem,arc_card z (by omega)]; omega
  let labels := Finset.univ.filter (fun y => cdist (c y) d ≤ k-1)
  have bound := counting owner len cap cells labels (by
    intro e he
    obtain ⟨ne,inside⟩ := Finset.mem_erase.mp he
    have upto := (arc_mem z e (by omega)).mp inside
    have pos : 0<cdist z e := Nat.pos_of_ne_zero (fun eq => ne (distance_eq_zero eq))
    have filled : owner e≠none := by simpa [o] using hfill e pos (by omega)
    obtain ⟨y,hy⟩ := Option.ne_none_iff_exists'.mp filled
    have noCross : ¬ cdist (c y) z ≤ cdist (c y) e := fun h => path e y hy z h hole
    rw [distance_from_cut z (c y) z,distance_self,distance_from_cut z (c y) e] at noCross
    have first : 0<cdist z (c y) ∧ cdist z (c y) ≤ cdist z e := by split at noCross <;> split at noCross <;> omega
    refine ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,hy⟩
    rw [distance_from_cut z (c y) d, if_pos (show cdist z (c y) ≤ cdist z d by change _≤k; omega)]
    change k - _ ≤ k-1; omega)
  rw [num] at bound
  exact ⟨k-1,by omega,(show k-1<k by omega).trans_le bound⟩

private theorem prefix_bound (O : Fin m → Prop) (q : Fin m) (n : ℕ) (hn : n ≤ m)
    (path : ∀ j<n, O (shift q j)) : n ≤ runLength O q := by
  apply le_trans _ (gap_run O O q (fun _ h => h))
  cases found : (List.range m).find? (fun j => decide (¬ O (shift q j))) with
  | none => simpa only [gap,found,Option.getD_none] using hn
  | some j =>
    have no := (List.find?_range_eq_some.mp found).1
    have off : n≤j := by by_contra! h; simpa [path j h] using no
    simpa only [gap,found,Option.getD_some] using off

private theorem simple_load [NeZero m] (len : ι → ℕ) (hp : ∀ x,1≤len x) (hm : ∑ x,len x < m)
    (h : ι → unitInterval) (x : ι) (maximal : ∀ y, len y≤len x) :
    runLengthHY m len h x = runLength (loadOccupied len (fun y => canonical m (h y))) (canonical m (h x)) := by
  let J := {y : ι // len y ≤ len x}
  let l := fun y : J => len y.val
  let c := fun y : J => canonical m (h y.val)
  let ord := simpleOrder l (fun y : J => h y.val)
  have total (f : ι → ℕ) : ∑ y : J,f y.val = ∑ y,f y := by
    let equiv : J ≃ ι := Equiv.subtypeUnivEquiv maximal
    exact Equiv.sum_comp equiv f
  have room : ∑ y,l y < m := (total len).trans_lt hm
  have perm : ord.Perm (Finset.univ : Finset J).toList := List.mergeSort_perm _ _
  have nd := perm.nodup_iff.mpr (Finset.nodup_toList _)
  obtain ⟨place,nesting⟩ := lemma_3_3 l (fun y => hp y.val) c ord nd (fun y => perm.mem_iff.mpr (by simp)) room
  have complete : IsCatalanPlacement l c (bottomUp l c ord) := ⟨place,nesting,(home_prefix l c ord nd).2⟩
  change runLength (Occupied (bottomUp l c ord)) _ = _
  congr 1
  funext d
  apply propext
  rw [show Occupied (bottomUp l c ord) d ↔ loadOccupied l c d from (load_iff (len:=l) (c:=c) (fun y : J => hp y.val) complete room d).symm]
  have same (j : ℕ) : (∑ y ∈ Finset.univ.filter (fun y : J => cdist (c y) d ≤ j),l y) =
       ∑ y ∈ Finset.univ.filter (fun y => cdist (canonical m (h y)) d ≤ j),len y := by
    rw [Finset.sum_filter,Finset.sum_filter]
    exact total (fun y => if cdist (canonical m (h y)) d ≤ j then len y else 0)
  simp only [loadOccupied,same]

private theorem meas (m : ℕ) [NeZero m] : Measurable (canonical m) := by
  apply measurable_to_countable'; intro z
  have hh : Measurable fun u : unitInterval => min ⌊(m:ℝ)*(u:ℝ)⌋₊ (m-1) := by fun_prop
  convert hh (measurableSet_singleton z.val) using 1
  ext u; exact Fin.ext_iff
end Envelope
open Envelope
theorem solution :
    ∃ C : ℝ≥0, ∀ (w m : ℕ) [NeZero m] (ι : Type) [Fintype ι]
      (key : ι → Key w), Function.Injective key → ∀ (len : ι → ℕ), (∀ y, 1 ≤ len y) →
      2*(∑ y, len y) ≤ m → ∀ x : ι, (∀ y, len y ≤ len x) →
      ∃ R : Omega w → ℕ, Measurable R ∧
        (∫⁻ ω, (R ω : ℝ≥0∞) ∂(omegaMeasure w)) ≤ C*(len x : ℝ≥0∞) ∧
        (∫⁻ ω, (R ω : ℝ≥0∞)^2 ∂(omegaMeasure w)) ≤ C*(len x : ℝ≥0∞)^2 ∧
        ∀ (ω : Omega w) (owner : Fin m → Option ι),
          let c := fun y => canonical m (ω (0,key y))
          (∀ y, (Finset.univ.filter (fun d => owner d=some y)).card ≤ len y) →
          (∀ d y, owner d=some y → ∀ e, cdist (c y) e ≤ cdist (c y) d → owner e≠none) →
          ∀ n ≤ m, (∀ j<n, owner (shift (c x) j)≠none) → n ≤ R ω := by
  obtain ⟨c,bound⟩ := lemma_4_2 (1/2) (by norm_num)
  refine ⟨c.toNNReal,?_⟩
  intro w m _ ι _ key inj len pos small x maximal
  have room : ∑ y,len y < m := by have := NeZero.pos m; omega
  have loadOK : ∑ y,(len y:ℝ) ≤ (1/2)*(m:ℝ) := by
    have b : (2:ℝ)*∑ y,(len y:ℝ) ≤ m := by exact_mod_cast small
    linarith
  let homes (h : ι → unitInterval) (y : ι) := canonical m (h y)
  let evaluate (c : ι → Fin m) := runLength (loadOccupied len c) (c x)
  have measurableR : Measurable fun h => evaluate (homes h) :=
    (measurable_of_finite evaluate).comp (measurable_pi_lambda _ (fun y => (meas m).comp (measurable_pi_apply y)))
  let project (ω : Omega w) (y : ι) := ω (0,key y)
  have mp : MeasurePreserving project (omegaMeasure w) (Measure.pi fun _ => volume) := by
    refine ⟨by dsimp [project]; fun_prop,?_⟩
    unfold omegaMeasure
    rw [Measure.map_infinitePi_infinitePi_of_inj,Measure.infinitePi_eq_pi]
    intro y z eq; exact inj (congrArg Prod.snd eq)
  let R (ω : Omega w) := evaluate (homes (project ω))
  have mR : Measurable R := measurableR.comp mp.measurable
  have model := bound m ι len pos loadOK x
  simp_rw [simple_load len pos room _ x maximal] at model
  have m1 : Measurable fun h => (evaluate (homes h) : ℝ≥0∞) := (measurable_of_countable _).comp measurableR
  have m2 := m1.pow_const 2
  refine ⟨R,mR,?_,?_,?_⟩
  · exact (mp.lintegral_comp m1).le.trans (by simpa [evaluate,homes,ENNReal.ofReal] using (show _ ≤ (ENNReal.ofReal c)*_ from (by simpa [ENNReal.ofReal_mul' (by positivity : (0:ℝ) ≤ len x)] using model.1)))
  · have high := model.2
    rw [ENNReal.ofReal_mul' (by positivity : (0:ℝ) ≤ (len x:ℝ)^2),ENNReal.ofReal_pow (by positivity)] at high
    exact (mp.lintegral_comp m2).le.trans (by simpa [evaluate,homes,ENNReal.ofReal] using high)
  · intro ω owner
    dsimp only
    intro capacity path n bounded full
    apply prefix_bound _ _ n bounded
    intro j hj
    exact dominate owner len _ capacity path room _ (full j hj)
