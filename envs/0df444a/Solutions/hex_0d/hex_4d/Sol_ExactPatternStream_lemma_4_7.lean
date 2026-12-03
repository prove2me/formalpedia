-- Prove2me | solution 1 for ExactPatternStream.lemma_4_7
-- status  : ACCEPTED   (prove)
-- author  : @cecece
-- created : 2026-12-02T21:05:39.592617+00:00
-- url     : https://prove2.me/submissions/6f8b6145-1f88-4238-9ead-c89d6aaddfe8

import Mathlib
import Definitions.hex_37.hex_0d.Def_ExactPatternStream_Strings
import Definitions.hex_35.hex_14.Def_ExactPatternStream_Pad

open ExactPatternStream

/- A trigger ends in v. A second trigger starting inside it would put u at
   that same position. This is Observation 4.2 in the paper. -/
private theorem trigger_separation {α : Type*} [DecidableEq α]
    {S : List α} {A : List Bool} {u v : α} {c x y : ℕ} (huv : u ≠ v)
    (hx : x ∈ trigOcc S A u c v) (hy : y ∈ trigOcc S A u c v) (hxy : x < y) :
    x + c + 1 ≤ y := by
  simp [trigOcc] at hx hy
  by_contra! h
  obtain ⟨hxl, hxw, _⟩ := hx
  obtain ⟨hyl, hyw, _⟩ := hy
  have h₁ : c < (slice S x (x + c + 1)).length := by simp [slice]; omega
  have he₁ := List.getElem_of_eq hxw h₁
  have hj : x + c - y < c := by omega
  have h₂ : x + c - y < (slice S y (y + c + 1)).length := by simp [slice]; omega
  have he₂ := List.getElem_of_eq hyw h₂
  have hv : S[x + c] = v := by simpa [slice, List.getElem_append] using he₁
  have hu : S[y + (x + c - y)] = u := by simpa [slice, List.getElem_append, hj] using he₂
  have hind : y + (x + c - y) = x + c := by omega
  exact huv (by simpa [hind, hv] using hu.symm)

private theorem slice_len {α : Type*} (S : List α) {p y : ℕ} (hy : y ≤ S.length) :
    (slice S p y).length = y-p := by simp [slice]; omega

private theorem slice_local {α : Type*} (S : List α) {x y p e : ℕ} (hp : x ≤ p)
    (hpe : p ≤ e) (he : e ≤ y) :
    slice (slice S x y) (p-x) (e-x) = slice S p e := by
  simp only [slice, List.drop_take, List.drop_drop, List.take_take]
  rw [show x+(p-x) = p by omega, show min ((e-x)-(p-x)) ((y-x)-(p-x)) = e-p by omega]

private theorem slices_join {α : Type*} (S : List α) {p a e : ℕ} (hp : p ≤ a) (he : a ≤ e) :
    slice S p a ++ slice S a e = slice S p e := by
  unfold slice
  conv_rhs => rw [show e-p = (a-p)+(e-a) by omega, List.take_add, List.drop_drop]
  rw [show p+(a-p) = a by omega]

private theorem take_slice {α : Type*} (S : List α) {p y e : ℕ} (he : y ≤ e) :
    (slice S p e).take (y-p) = slice S p y := by
  simp only [slice, List.take_take]
  congr 1
  omega

private structure Valid {α : Type*} (S : List α) (u v : α) (c p : ℕ) (xs : List ℕ) : Prop where
  sep : xs.Pairwise (fun a b => a+c+1 ≤ b)
  at_pos : ∀ a ∈ xs, p ≤ a ∧ a+c+1 ≤ S.length ∧ slice S a (a+c+1) = List.replicate c u ++ [v]

private theorem valid_tail {α : Type*} {S : List α} {u v : α} {c p a : ℕ} {xs : List ℕ}
    (h : Valid S u v c p (a::xs)) : Valid S u v c (a+c+1) xs :=
  ⟨(List.pairwise_cons.mp h.sep).2, fun z hz =>
    ⟨(List.pairwise_cons.mp h.sep).1 z hz, (h.at_pos z (by simp [hz])).2⟩⟩

private theorem valid_triggers {α : Type*} [DecidableEq α] (S : List α) (A : List Bool)
    (u v : α) (c : ℕ) (hne : u ≠ v) : Valid S u v c 0 (trigOcc S A u c v) := by
  have h : (trigOcc S A u c v).Pairwise (· < ·) := List.pairwise_lt_range.filter _
  refine ⟨h.imp_of_mem (fun hx hy hxy => trigger_separation hne hx hy hxy), ?_⟩
  intro a ha
  simp [trigOcc] at ha
  exact ⟨by omega, by omega, ha.2.1⟩

private def piece {α : Type*} (S : List α) (u v hash : α) (c p a : ℕ) : List α :=
  let X := slice S p a
  X ++ List.replicate c u ++ [v] ++ List.replicate (padCount c X.length) hash

private def marks (n : ℕ) : List Bool := List.replicate (n-1) false ++ [true]

private theorem piece_len {α : Type*} (S : List α) (u v hash : α) (c p a : ℕ) (ha : a ≤ S.length) :
    (piece S u v hash c p a).length = (a-p) + c + 1 + padCount c (a-p) := by
  simp [piece, slice_len S ha]; omega

private theorem marks_len {n : ℕ} (hn : 0 < n) : (marks n).length = n := by simp [marks]; omega

/- Recreate the part of the parse ending at y from just the triggers that finish by y. -/
private def clip {α : Type*} (S : List α) (u v hash : α) (c y : ℕ) :
    ℕ → List ℕ → List α × List Bool
  | p, [] => (slice S p y, List.replicate (y-p) false)
  | p, a::xs =>
    let Y := piece S u v hash c p a
    let R := clip S u v hash c y (a+c+1) xs
    (Y ++ R.1, marks Y.length ++ R.2)

private def finished (c y : ℕ) (xs : List ℕ) : List ℕ := xs.filter fun a => a+c+1 ≤ y

private theorem sized_take {α : Type*} (P T : List α) (n k : ℕ) (h : n = P.length + k) :
    (P++T).take n = P ++ T.take k := h ▸ List.take_length_add_append k

private theorem take_loop {α : Type*} (S : List α) (u v hash : α) (c p y : ℕ)
    (xs : List ℕ) (h : Valid S u v c p xs) (hpy : p ≤ y) (hy : y ≤ S.length) :
    let n := y-p + padShift c y p xs
    let R := padLoop S u c v hash p xs
    let C := clip S u v hash c y p (finished c y xs)
    R.1.take n = C.1 ∧ R.2.take n = C.2 := by
  induction xs generalizing p with
  | nil =>
    simp only [padShift, Nat.add_zero, padLoop, finished, List.filter_nil, clip]
    exact ⟨take_slice S hy, by simp [slice_len S (le_refl S.length), List.take_replicate]; omega⟩
  | cons a xs ih =>
    obtain ⟨hpa, hend, htr⟩ := h.at_pos a (by simp)
    let Y := piece S u v hash c p a
    let R := padLoop S u c v hash (a+c+1) xs
    have hlen : Y.length = (a-p) + c + 1 + padCount c (a-p) := piece_len S u v hash c p a (by omega)
    have hmark : (marks Y.length).length = Y.length := marks_len (by omega)
    change (Y ++ R.1).take (y-p+padShift c y p (a::xs)) = _ ∧
      (marks Y.length ++ R.2).take (y-p+padShift c y p (a::xs)) = _
    by_cases he : a+c+1 ≤ y
    · have hh := ih (a+c+1) (valid_tail h) he
      let n := y-(a+c+1) + padShift c y (a+c+1) xs
      have hn : y-p+padShift c y p (a::xs) = Y.length+n := by simp only [padShift, if_pos he]; dsimp [n]; omega
      have hf : finished c y (a::xs) = a :: finished c y xs := by
        simp only [finished, List.filter_cons, decide_eq_true_eq, if_pos he]
      rw [sized_take Y R.1 _ n hn, sized_take (marks Y.length) R.2 _ n (by rw [hmark]; exact hn), hf]
      exact ⟨congrArg (Y ++ ·) hh.1, congrArg (marks Y.length ++ ·) hh.2⟩
    · have hf : finished c y (a::xs) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro z hz
        have hz' : z ∈ a::xs ∧ z+c+1 ≤ y := by simpa [finished] using hz
        rcases List.mem_cons.mp hz'.1 with rfl|ht
        · omega
        · have := (List.pairwise_cons.mp h.sep).1 z ht
          omega
      rw [hf]
      simp only [padShift, if_neg he, Nat.add_zero, clip]
      have ht : y-p < Y.length := by omega
      rw [List.take_append_of_le_length ht.le, List.take_append_of_le_length (by rw [hmark]; exact ht.le)]
      have hpiece : Y = slice S p (a+c+1) ++ List.replicate (padCount c (slice S p a).length) hash := by
        dsimp [Y, piece]
        rw [List.append_assoc (slice S p a) (List.replicate c u) [v], ← htr, slices_join S hpa (by omega)]
      constructor
      · rw [hpiece, List.take_append_of_le_length (by rw [slice_len S hend]; omega)]
        exact take_slice S (by omega)
      · change ((List.replicate (Y.length-1) false) ++ [true]).take (y-p) = _
        rw [List.take_append_of_le_length (by simp; omega)]
        simp [List.take_replicate]; omega

private theorem clip_local {α : Type*} (S : List α) (u v hash : α) (c x y p : ℕ)
    (xs : List ℕ) (hxp : x ≤ p) (hpy : p ≤ y) (hsep : xs.Pairwise (fun a b => a+c+1 ≤ b))
    (hb : ∀ a ∈ xs, p ≤ a ∧ a+c+1 ≤ y) :
    clip S u v hash c y p xs =
      clip (slice S x y) u v hash c (y-x) (p-x) (xs.map (·-x)) := by
  induction xs generalizing p with
  | nil =>
    simp only [List.map_nil, clip]
    rw [slice_local S hxp hpy (le_refl y), show (y-x)-(p-x) = y-p by omega]
  | cons a xs ih =>
    obtain ⟨hpa, ha⟩ := hb a (by simp)
    have hsub := (List.pairwise_cons.mp hsep).1
    have hl := ih (a+c+1) (by omega) ha (List.pairwise_cons.mp hsep).2
      (fun z hz => ⟨hsub z hz, (hb z (by simp [hz])).2⟩)
    have hpiece : piece (slice S x y) u v hash c (p-x) (a-x) = piece S u v hash c p a := by
      simp only [piece, slice_local S hxp hpa (show a ≤ y by omega)]
    simp only [List.map_cons, clip, hpiece, show a-x+c+1 = a+c+1-x by omega]
    rw [hl]

private theorem getD_local {α : Type*} (S : List α) (d : α) {x y a : ℕ} (hx : x ≤ a) (hy : a < y) :
    (slice S x y).getD (a-x) d = S.getD a d := by
  simp only [slice, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (show a-x < y-x by omega),
    List.getElem?_drop, show x+(a-x) = a by omega]

private theorem mem_trigger {α : Type*} [DecidableEq α] (S : List α) (A : List Bool)
    (u v : α) (c a : ℕ) :
    a ∈ trigOcc S A u c v ↔ a+c+1 ≤ S.length ∧
      slice S a (a+c+1) = List.replicate c u ++ [v] ∧ A.getD a false = true := by
  simp only [trigOcc, List.mem_filter, List.mem_range, decide_eq_true_eq]
  rw [show (a < S.length-c) ↔ a+c+1 ≤ S.length by omega]

private theorem local_triggers {α : Type*} [DecidableEq α] (S : List α) (A : List Bool) (u v : α)
    (c x y : ℕ) (xs : List ℕ) (hx : x ≤ y) (hy : y ≤ S.length)
    (h : Valid S u v c x xs) (hxs : ∀ a, a ∈ xs ↔ a ∈ trigOcc S A u c v ∧ x ≤ a) :
    (finished c y xs).map (·-x) = trigOcc (slice S x y) (slice A x y) u c v := by
  have hp : ((finished c y xs).map (·-x)).Pairwise (· < ·) := by
    apply List.pairwise_map.mpr
    apply (h.sep.filter _).imp_of_mem
    intro a b ha _ ab
    have ham : a ∈ xs := (List.mem_filter.mp ha).1
    have := (h.at_pos a ham).1
    omega
  apply hp.eq_of_mem_iff (List.pairwise_lt_range.filter _)
  intro j
  change j ∈ (finished c y xs).map (·-x) ↔ j ∈ trigOcc (slice S x y) (slice A x y) u c v
  rw [List.mem_map, mem_trigger, slice_len S hy]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨ha', hfinish⟩ : a ∈ xs ∧ a+c+1 ≤ y := by simpa [finished] using ha
    obtain ⟨hz, hxa⟩ := (hxs a).mp ha'
    obtain ⟨_, htr, hA⟩ := (mem_trigger S A u v c a).mp hz
    refine ⟨by omega, ?_, ?_⟩
    · rw [show a-x+c+1 = (a+c+1)-x by omega, slice_local S hxa (by omega) hfinish]
      exact htr
    · rwa [getD_local A false hxa (by omega)]
  · rintro ⟨hj, htr, hA⟩
    let a := x+j
    have hxa : x ≤ a := by dsimp [a]; omega
    have he : a+c+1 ≤ y := by dsimp [a]; omega
    have hd : a-x = j := by dsimp [a]; omega
    have he' : a+c+1-x = j+c+1 := by omega
    refine ⟨a, ?_, hd⟩
    have hs := slice_local S hxa (p := a) (e := a+c+1) (by omega) he
    rw [hd, he'] at hs
    have hbit := getD_local A false hxa (by omega : a < y)
    rw [hd] at hbit
    have hz : a ∈ trigOcc S A u c v := (mem_trigger S A u v c a).mpr
      ⟨by omega, hs ▸ htr, hbit ▸ hA⟩
    simpa [finished] using (show a ∈ xs ∧ a+c+1 ≤ y from ⟨(hxs a).mpr ⟨hz,hxa⟩,he⟩)

private theorem shift_at_start (c x : ℕ) (xs : List ℕ) (hx : ∀ z ∈ xs, x ≤ z) :
    padShift c x x xs = 0 := by
  cases xs with
  | nil => rfl
  | cons z zs =>
    have := hx z (by simp)
    simp only [padShift, if_neg (show ¬ z+c+1 ≤ x by omega)]

/- Split just after the chosen active trigger and its padding. The annotation at that
   boundary is true. All padding before it contributes the same additive offset to both ends. -/
private theorem split_at_trigger {α : Type*} (S : List α) (u v hash : α) (c a p y : ℕ)
    (xs : List ℕ) (h : Valid S u v c p xs) (ha : a ∈ xs) (hy : a+c+1 ≤ y) :
    let x := a+c+1
    ∃ (tail : List ℕ) (U : List α) (J : List Bool),
      (∀ z, z ∈ tail ↔ z ∈ xs ∧ x ≤ z) ∧ Valid S u v c x tail ∧
      (padLoop S u c v hash p xs).1 = U ++ (padLoop S u c v hash x tail).1 ∧
      (padLoop S u c v hash p xs).2 = J ++ true :: (padLoop S u c v hash x tail).2 ∧
      U.length = x-p+padShift c x p xs ∧ J.length+1 = U.length ∧
      padShift c y p xs = padShift c x p xs + padShift c y x tail := by
  dsimp only
  induction xs generalizing p with
  | nil => simp at ha
  | cons z zs ih =>
    obtain ⟨hpz, hend, _⟩ := h.at_pos z (by simp)
    let Y := piece S u v hash c p z
    have hlen : Y.length = (z-p)+c+1+padCount c (z-p) := piece_len S u v hash c p z (by omega)
    have hvalid := valid_tail h
    rcases List.mem_cons.mp ha with heq|ha'
    · subst a
      have hzero := shift_at_start c (z+c+1) zs (fun k hk => (hvalid.at_pos k hk).1)
      refine ⟨zs, Y, List.replicate (Y.length-1) false, ?_, hvalid, rfl, ?_, ?_, ?_, ?_⟩
      · intro k
        constructor
        · intro hk
          exact ⟨List.mem_cons_of_mem _ hk, (hvalid.at_pos k hk).1⟩
        · rintro ⟨hk, hle⟩
          rcases List.mem_cons.mp hk with rfl|hk
          · omega
          · exact hk
      · change ((List.replicate (Y.length-1) false ++ [true]) ++ _) = _
        simp [List.append_assoc]
      · simp only [padShift, le_refl, if_true, hzero, Nat.add_zero]; omega
      · simp; omega
      · simp only [padShift, if_pos hy, le_refl, if_true, hzero, Nat.add_zero]
    · have hza : z+c+1 ≤ a := (hvalid.at_pos a ha').1
      obtain ⟨tail,U,J,hm,hv,hu,hj,hlU,hlJ,hshift⟩ := ih (z+c+1) hvalid ha'
      refine ⟨tail, Y++U, marks Y.length ++ J, ?_, hv, ?_, ?_, ?_, ?_, ?_⟩
      · intro k
        rw [hm, List.mem_cons]
        constructor
        · rintro ⟨hk,hle⟩
          exact ⟨Or.inr hk, hle⟩
        · rintro ⟨(rfl|hk),hle⟩
          · omega
          · exact ⟨hk,hle⟩
      · change Y ++ (padLoop S u c v hash (z+c+1) zs).1 = _
        simp only [hu, List.append_assoc]
      · change marks Y.length ++ (padLoop S u c v hash (z+c+1) zs).2 = _
        simp only [hj, List.append_assoc]
      · simp only [List.length_append, padShift, if_pos (show z+c+1 ≤ a+c+1 by omega)]
        omega
      · rw [List.length_append, marks_len (by omega), List.length_append]; omega
      · simp only [padShift, if_pos (show z+c+1 ≤ y by omega), if_pos (show z+c+1 ≤ a+c+1 by omega)]
        omega

private def fragment {α : Type*} [DecidableEq α] (S : List α) (A : List Bool) (u v hash : α) (c : ℕ) :=
  clip S u v hash c S.length 0 (trigOcc S A u c v)

private theorem boundary_fragment {α : Type*} [DecidableEq α] (S : List α) (A : List Bool)
    (u v hash : α) (c a y : ℕ) (hne : u ≠ v) (ha : a ∈ trigOcc S A u c v)
    (hxy : a+c+1 ≤ y) (hy : y ≤ S.length) :
    let x := a+c+1
    let r := pad S A u c v hash
    let ρ := padRho S A u c v
    let C := fragment (slice S x y) (slice A x y) u v hash c
    slice r.1 (ρ x) (ρ y) = C.1 ∧ slice r.2 (ρ x) (ρ y+1) = true :: C.2 := by
  let x := a+c+1
  let xs := trigOcc S A u c v
  obtain ⟨tail,U,J,hmem,hV,hU,hJ,hUlen,hJlen,hshift⟩ :=
    split_at_trigger S u v hash c a 0 y xs (valid_triggers S A u v c hne) ha hxy
  let k := y-x + padShift c y x tail
  have hleft : padRho S A u c v x = U.length := by simpa [padRho, xs, x] using hUlen.symm
  have hright : padRho S A u c v y = U.length+k := by
    change y+padShift c y 0 xs = U.length + (y-(a+c+1)+padShift c y (a+c+1) tail)
    omega
  have hsorted := hV.sep.filter (fun z => decide (z+c+1 ≤ y))
  have hb (z : ℕ) (hz : z ∈ finished c y tail) : x ≤ z ∧ z+c+1 ≤ y := by
    obtain ⟨hm,he⟩ : z ∈ tail ∧ z+c+1 ≤ y := by simpa [finished] using hz
    exact ⟨(hV.at_pos z hm).1,he⟩
  have he := clip_local S u v hash c x y x (finished c y tail) le_rfl hxy hsorted hb
  rw [Nat.sub_self, local_triggers S A u v c x y tail hxy hy hV hmem, ← slice_len S hy (p := x)] at he
  have ht := take_loop S u v hash c x y tail hV hxy hy
  let C := fragment (slice S x y) (slice A x y) u v hash c
  have T₁ : (padLoop S u c v hash x tail).1.take k = C.1 := ht.1.trans (congrArg Prod.fst he)
  have T₂ : (padLoop S u c v hash x tail).2.take k = C.2 := ht.2.trans (congrArg Prod.snd he)
  change slice (padLoop S u c v hash 0 xs).1 (padRho S A u c v x) (padRho S A u c v y) = C.1 ∧
    slice (false :: (padLoop S u c v hash 0 xs).2) (padRho S A u c v x) (padRho S A u c v y+1) = true :: C.2
  rw [hleft, hright, hU, hJ]
  constructor
  · simpa [slice] using T₁
  · change slice ((false::J) ++ true :: (padLoop S u c v hash x tail).2) U.length (U.length+k+1) = true :: C.2
    have hbase : U.length = (false::J).length := by simp [hJlen]
    unfold slice
    rw [show U.length+k+1-U.length = k+1 by omega, hbase, List.drop_left, List.take_succ_cons]
    exact congrArg (true :: ·) T₂

/-- An active trigger resets padding. Equal fragments starting at such boundaries have
    equal padded symbols and matching annotations at both endpoints. -/
theorem solution {α : Type*} [DecidableEq α] (S₁ S₂ : List α) (A₁ A₂ : List Bool) (u v hash : α) (c : ℕ)
    (huv : u ≠ v) (hc : 0 < c) (hS₁ : hash ∉ S₁) (hS₂ : hash ∉ S₂)
    (hA₁ : A₁.length = S₁.length + 1) (hA₂ : A₂.length = S₂.length + 1)
    (x₁ y₁ x₂ y₂ : ℕ) (hx₁ : c + 1 ≤ x₁) (hxy₁ : x₁ ≤ y₁) (hy₁ : y₁ ≤ S₁.length)
    (hx₂ : c + 1 ≤ x₂) (hxy₂ : x₂ ≤ y₂) (hy₂ : y₂ ≤ S₂.length)
    (hS : slice S₁ x₁ y₁ = slice S₂ x₂ y₂) (hA : slice A₁ x₁ y₁ = slice A₂ x₂ y₂)
    (ht₁ : slice S₁ (x₁ - c - 1) x₁ = List.replicate c u ++ [v])
    (ht₂ : slice S₂ (x₂ - c - 1) x₂ = List.replicate c u ++ [v])
    (ha₁ : A₁.getD (x₁ - c - 1) false = true) (ha₂ : A₂.getD (x₂ - c - 1) false = true) :
    let r₁ := pad S₁ A₁ u c v hash
    let r₂ := pad S₂ A₂ u c v hash
    let ρ₁ := padRho S₁ A₁ u c v
    let ρ₂ := padRho S₂ A₂ u c v
    slice r₁.1 (ρ₁ x₁) (ρ₁ y₁) = slice r₂.1 (ρ₂ x₂) (ρ₂ y₂) ∧
      slice r₁.2 (ρ₁ x₁) (ρ₁ y₁ + 1) = slice r₂.2 (ρ₂ x₂) (ρ₂ y₂ + 1) := by
  -- The local argument also works with zero run length and arbitrary annotation arrays.
  clear hc hS₁ hS₂ hA₁ hA₂
  let a₁ := x₁-c-1
  let a₂ := x₂-c-1
  have e₁ : a₁+c+1 = x₁ := by dsimp [a₁]; omega
  have e₂ : a₂+c+1 = x₂ := by dsimp [a₂]; omega
  have h₁ : a₁ ∈ trigOcc S₁ A₁ u c v := by
    rw [mem_trigger, e₁]
    exact ⟨by omega, ht₁, ha₁⟩
  have h₂ : a₂ ∈ trigOcc S₂ A₂ u c v := by
    rw [mem_trigger, e₂]
    exact ⟨by omega, ht₂, ha₂⟩
  have f₁ := boundary_fragment S₁ A₁ u v hash c a₁ y₁ huv h₁ (by omega) hy₁
  have f₂ := boundary_fragment S₂ A₂ u v hash c a₂ y₂ huv h₂ (by omega) hy₂
  dsimp only at f₁ f₂
  rw [e₁, hS, hA] at f₁
  rw [e₂] at f₂
  exact ⟨f₁.1.trans f₂.1.symm, f₁.2.trans f₂.2.symm⟩
