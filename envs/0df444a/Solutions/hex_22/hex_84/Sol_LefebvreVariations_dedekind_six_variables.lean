-- Prove2me | solution 1 for LefebvreVariations.dedekind_six_variables
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T14:25:19.004274+00:00
-- url     : https://prove2.me/submissions/a09103c9-a709-4a4c-bdc9-3cab6afb52ad

import Mathlib

/-!
Informal proof. Write `M n` for the monotone maps `(Fin n → Bool) → Bool`.

* Splitting off the first two coordinates, `f` in `M 6` is the same as four slices
  `c = f(0,0,·)`, `x = f(1,0,·)`, `y = f(0,1,·)`, `d = f(1,1,·)` in `M 4` with
  `c ≤ x ≤ d` and `c ≤ y ≤ d`. Hence `|M 6| = ∑_{c,d} |[c,d]|²`, `[c,d]` the interval in `M 4`.
* `M 4` is identified with 16-bit truth-table masks (bit `i` = value at the point whose
  coordinates are the bits of `i`). Pointwise order is bitwise inclusion `a &&& b = a`.
  A monotone `f` gives a mask passing four shift tests (`f` grows along each coordinate);
  the kernel checks that exactly the 168 masks of `dL` pass among all `m < 2^16`, and that
  each of them is monotone. So `M 4` is in bijection with `dL`, order-preservingly.
* The kernel then evaluates `∑_{a,b ∈ dL} |{z ∈ dL | a ⊆ z ⊆ b}|² = 7828354`.
-/

namespace DedekindSix

@[irreducible] def dL : List ℕ := [0,32768,32896,34816,34944,34952,40960,41088,41120,43008,43136,43144,43168,43176,43520,43648,43656,43680,43688,43690,49152,49280,49344,51200,51328,51336,51392,51400,52224,52352,52360,52416,52424,52428,57344,57472,57504,57536,57568,59392,59520,59528,59552,59560,59584,59592,59616,59624,59904,60032,60040,60064,60072,60074,60096,60104,60128,60136,60138,60416,60544,60552,60576,60584,60608,60616,60620,60640,60648,60652,60928,61056,61064,61088,61096,61098,61120,61128,61132,61152,61160,61162,61164,61166,61440,61568,61600,61632,61664,61680,63488,63616,63624,63648,63656,63680,63688,63712,63720,63728,63736,64000,64128,64136,64160,64168,64170,64192,64200,64224,64232,64234,64240,64248,64250,64512,64640,64648,64672,64680,64704,64712,64716,64736,64744,64748,64752,64760,64764,65024,65152,65160,65184,65192,65194,65216,65224,65228,65248,65256,65258,65260,65262,65264,65272,65274,65276,65278,65280,65408,65416,65440,65448,65450,65472,65480,65484,65504,65512,65514,65516,65518,65520,65528,65530,65532,65534,65535]

def bi {α : Sort _} (c : Bool) (x y : α) : α := Bool.rec (motive := fun _ => α) y x c

/-- Bitwise inclusion. -/
def sub (a b : ℕ) : Bool := (a &&& b).beq a

theorem sub_iff (a b : ℕ) : sub a b = true ↔ ∀ i, a.testBit i = true → b.testBit i = true := by
  unfold sub
  constructor
  · intro h i hi
    have h' : a &&& b = a := Nat.eq_of_beq_eq_true h
    have := congrArg (fun n => n.testBit i) h'
    simp only [Nat.testBit_land, hi, Bool.true_and] at this
    exact this
  · intro h
    rw [Nat.beq_eq]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_land]
    cases hi : a.testBit i
    · rfl
    · simp [h i hi]

theorem sub_trans {a b c : ℕ} (h1 : sub a b = true) (h2 : sub b c = true) : sub a c = true := by
  rw [sub_iff] at *
  exact fun i hi => h2 i (h1 i hi)

/-- Truth table of the first `k` values of `g`, bit `i` = `g i`. -/
def tm : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | k + 1, g => Nat.bit (g 0) (tm k (fun i => g (i + 1)))

theorem testBit_tm : ∀ (k : ℕ) (g : ℕ → Bool) (i : ℕ), (tm k g).testBit i = (decide (i < k) && g i)
  | 0, g, i => by simp [tm]
  | k + 1, g, 0 => by simp [tm]
  | k + 1, g, i + 1 => by
    rw [tm, Nat.testBit_bit_succ, testBit_tm k _ i]
    simp

theorem tm_lt : ∀ (k : ℕ) (g : ℕ → Bool), tm k g < 2 ^ k
  | 0, g => by simp [tm]
  | k + 1, g => by
    rw [tm, Nat.bit_lt_two_pow_succ_iff]
    exact tm_lt k _

abbrev P4 := Fin 4 → Bool
abbrev M4 := {f : P4 → Bool // Monotone f}

noncomputable instance : Fintype M4 := Fintype.ofFinite _

/-- The point with coordinates the bits of `i`. -/
def pe (i : ℕ) : P4 := fun k => i.testBit k
/-- The index of a point. -/
def idx (x : P4) : ℕ := tm 4 (fun k => if h : k < 4 then x ⟨k, h⟩ else false)

theorem idx_lt (x : P4) : idx x < 16 := tm_lt 4 _

theorem pe_idx (x : P4) : pe (idx x) = x := by
  funext k
  simp [pe, idx, testBit_tm, k.2]

theorem idx_pe {i : ℕ} (hi : i < 16) : idx (pe i) = i := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [idx, testBit_tm]
  by_cases hj : j < 4
  · simp [hj, pe]
  · simp only [hj, decide_false, Bool.false_and]
    exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le hi
      (by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.le_of_not_lt hj)))).symm

theorem le_iff_sub (x y : P4) : x ≤ y ↔ sub (idx x) (idx y) = true := by
  rw [sub_iff]
  constructor
  · intro h i hi
    rw [idx, testBit_tm] at hi ⊢
    by_cases hk : i < 4
    · simp only [hk, decide_true, Bool.true_and, dif_pos] at hi ⊢
      exact (Bool.le_iff_imp.1 (h ⟨i, hk⟩)) hi
    · simp [hk] at hi
  · intro h k
    have := h k
    simp only [idx, testBit_tm, k.2, decide_true, Bool.true_and, dif_pos, Fin.eta] at this
    exact Bool.le_iff_imp.2 this

/-- Truth-table mask of a function on `P4`. -/
def phi (f : P4 → Bool) : ℕ := tm 16 (fun i => f (pe i))

theorem testBit_phi (f : P4 → Bool) (i : ℕ) : (phi f).testBit i = (decide (i < 16) && f (pe i)) :=
  testBit_tm 16 _ i

/-- `f` grows along coordinate `log₂ s`; `z` marks the points where that coordinate is 0. -/
def ok1 (m z s : ℕ) : Bool := (((m &&& z) <<< s) &&& m).beq ((m &&& z) <<< s)

def edgeF (m : ℕ) : Bool := ok1 m 21845 1 && ok1 m 13107 2 && ok1 m 3855 4 && ok1 m 255 8

theorem ok1_of (m z s : ℕ) (h : ∀ i, z.testBit i = true → m.testBit i = true → m.testBit (i + s) = true) :
    ok1 m z s = true := by
  unfold ok1
  rw [Nat.beq_eq]
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_land, Nat.testBit_shiftLeft]
  by_cases hj : s ≤ j
  · have := h (j - s)
    rw [Nat.sub_add_cancel hj] at this
    cases h1 : z.testBit (j - s) <;> cases h2 : m.testBit (j - s) <;> simp_all
  · simp [hj]

theorem ok1_phi (f : M4) (z s : ℕ) (hz : z < 2 ^ 16)
    (hs : ∀ i < 16, z.testBit i = true → i + s < 16 ∧ ∀ k : Fin 4, pe i k ≤ pe (i + s) k) :
    ok1 (phi f.1) z s = true := by
  apply ok1_of
  intro i hzi hmi
  rw [testBit_phi] at hmi ⊢
  have hi : i < 16 := by
    by_contra h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hz
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt h)))] at hzi
    exact Bool.false_ne_true hzi
  obtain ⟨h1, h2⟩ := hs i hi hzi
  simp only [hi, h1, decide_true, Bool.true_and] at hmi ⊢
  exact Bool.le_iff_imp.1 (f.2 (fun k => h2 k)) hmi

theorem edgeF_phi (f : M4) : edgeF (phi f.1) = true := by
  unfold edgeF
  rw [ok1_phi f 21845 1 (by norm_num) (by decide), ok1_phi f 13107 2 (by norm_num) (by decide),
    ok1_phi f 3855 4 (by norm_num) (by decide), ok1_phi f 255 8 (by norm_num) (by decide)]
  rfl

def memL (m : ℕ) : List ℕ → Bool := List.rec false (fun a _ r => bi (a.beq m) true r)

theorem memL_sound (m : ℕ) : ∀ l : List ℕ, memL m l = true → m ∈ l
  | [], h => Bool.noConfusion h
  | a :: l, h => by
    simp only [memL, bi] at h
    cases ha : a.beq m <;> rw [ha] at h
    · exact List.mem_cons_of_mem _ (memL_sound m l h)
    · rw [Nat.eq_of_beq_eq_true ha]; exact List.mem_cons_self

/-- Every `m < n0 + n` from `n0` on that passes `edgeF` lies in `dL`. -/
def chkE (n : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun _ r m => bi (edgeF m) (bi (memL m dL) (r (m + 1)) false) (r (m + 1))) n

theorem chkE_sound : ∀ n m0, chkE n m0 = true → ∀ m, m0 ≤ m → m < m0 + n → edgeF m = true → m ∈ dL
  | 0, m0, _, m, h1, h2, _ => by omega
  | n + 1, m0, h, m, h1, h2, he => by
    change bi (edgeF m0) (bi (memL m0 dL) (chkE n (m0 + 1)) false) (chkE n (m0 + 1)) = true at h
    have hrec : chkE n (m0 + 1) = true := by
      cases h3 : edgeF m0 <;> rw [h3] at h
      · exact h
      · cases h4 : memL m0 dL <;> rw [h4] at h
        · exact Bool.noConfusion h
        · exact h
    rcases Nat.eq_or_lt_of_le h1 with h5 | h5
    · subst h5
      rw [he] at h
      cases h4 : memL m0 dL <;> rw [h4] at h
      · exact Bool.noConfusion h
      · exact memL_sound m0 dL h4
    · exact chkE_sound n (m0 + 1) hrec m h5 (by omega) he

theorem chkE_0 : chkE 16384 0 = true := by decide +kernel
theorem chkE_1 : chkE 16384 16384 = true := by decide +kernel
theorem chkE_2 : chkE 16384 32768 = true := by decide +kernel
theorem chkE_3 : chkE 16384 49152 = true := by decide +kernel

theorem edge_mem (m : ℕ) (hm : m < 65536) (he : edgeF m = true) : m ∈ dL := by
  rcases (show m < 16384 ∨ (16384 ≤ m ∧ m < 32768) ∨ (32768 ≤ m ∧ m < 49152) ∨ 49152 ≤ m by omega)
    with h | h | h | h
  · exact chkE_sound _ _ chkE_0 m (by omega) (by omega) he
  · exact chkE_sound _ _ chkE_1 m h.1 (by omega) he
  · exact chkE_sound _ _ chkE_2 m h.1 (by omega) he
  · exact chkE_sound _ _ chkE_3 m h (by omega) he

/-- Every mask in `dL` is below `2^16` and monotone on index inclusion. -/
def monoM (m : ℕ) : Prop := m < 65536 ∧ ∀ i < 16, ∀ j < 16, sub i j = true → m.testBit i = true → m.testBit j = true

instance : DecidablePred monoM := fun m => by unfold monoM; infer_instance

theorem dL_mono : ∀ m ∈ dL, monoM m := by decide +kernel

theorem dL_nodup : dL.Nodup := by decide +kernel

theorem dL_lt : ∀ m ∈ dL, m < 65536 := fun m hm => (dL_mono m hm).1

/-- `M4` is the list `dL`, with pointwise order going to inclusion of masks. -/
def E4 : M4 ≃ {m // m ∈ dL.toFinset} where
  toFun f := ⟨phi f.1, List.mem_toFinset.2 (edge_mem _ (by simpa [phi] using tm_lt 16 (fun i => f.1 (pe i))) (edgeF_phi f))⟩
  invFun m := ⟨fun x => m.1.testBit (idx x), by
    intro x y h
    have hm := dL_mono m.1 (List.mem_toFinset.1 m.2)
    exact Bool.le_iff_imp.2 (hm.2 _ (idx_lt x) _ (idx_lt y) ((le_iff_sub x y).1 h))⟩
  left_inv f := by
    apply Subtype.ext
    funext x
    simp [testBit_phi, idx_lt, pe_idx]
  right_inv m := by
    apply Subtype.ext
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [testBit_phi]
    by_cases hj : j < 16
    · simp [hj, idx_pe hj]
    · simp only [hj, decide_false, Bool.false_and]
      exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le (dL_lt _ (List.mem_toFinset.1 m.2))
        (by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.le_of_not_lt hj)))).symm

theorem E4_le (c d : M4) : c ≤ d ↔ sub (E4 c).1 (E4 d).1 = true := by
  rw [sub_iff]
  change (∀ x, c.1 x ≤ d.1 x) ↔ _
  constructor
  · intro h i hi
    simp only [E4, Equiv.coe_fn_mk, testBit_phi] at hi ⊢
    have hi16 : i < 16 := by by_contra h'; simp [h'] at hi
    simp only [hi16, decide_true, Bool.true_and] at hi ⊢
    exact Bool.le_iff_imp.1 (h _) hi
  · intro h x
    have := h (idx x)
    simp only [E4, Equiv.coe_fn_mk, testBit_phi, idx_lt, decide_true, Bool.true_and, pe_idx] at this
    exact Bool.le_iff_imp.2 this

/-! ## Two-variable split -/

abbrev M6 := {f : (Fin 6 → Bool) → Bool // Monotone f}

abbrev S6 := Σ p : M4 × M4, {x : M4 // p.1 ≤ x ∧ x ≤ p.2} × {x : M4 // p.1 ≤ x ∧ x ≤ p.2}

def sl (f : M6) (u v : Bool) : M4 :=
  ⟨fun z => f.1 (Fin.cons u (Fin.cons v z)),
    fun _ _ h => f.2 (Fin.cons_le_cons.2 ⟨le_rfl, Fin.cons_le_cons.2 ⟨le_rfl, h⟩⟩)⟩

theorem sl_mono (f : M6) {u u' v v' : Bool} (hu : u ≤ u') (hv : v ≤ v') : sl f u v ≤ sl f u' v' :=
  fun _ => f.2 (Fin.cons_le_cons.2 ⟨hu, Fin.cons_le_cons.2 ⟨hv, le_rfl⟩⟩)

def pick (c x y d : M4) (u v : Bool) : M4 := bif u then (bif v then d else x) else (bif v then y else c)

theorem pick_mono {c x y d : M4} (h1 : c ≤ x) (h2 : c ≤ y) (h3 : x ≤ d) (h4 : y ≤ d)
    {u u' v v' : Bool} (hu : u ≤ u') (hv : v ≤ v') : pick c x y d u v ≤ pick c x y d u' v' := by
  cases u <;> cases u' <;> cases v <;> cases v' <;> simp only [pick, cond_true, cond_false] <;>
    first | exact le_rfl | assumption | exact le_trans h1 h3 | exact absurd hu (by decide) | exact absurd hv (by decide)

theorem split6 (w : Fin 6 → Bool) : w = Fin.cons (w 0) (Fin.cons (w 1) (Fin.tail (Fin.tail w))) := by
  funext i; fin_cases i <;> rfl

def E6 : M6 ≃ S6 where
  toFun f := ⟨(sl f false false, sl f true true),
    ⟨sl f true false, sl_mono f (by decide) (by decide), sl_mono f (by decide) (by decide)⟩,
    ⟨sl f false true, sl_mono f (by decide) (by decide), sl_mono f (by decide) (by decide)⟩⟩
  invFun t := ⟨fun w => (pick t.1.1 t.2.1.1 t.2.2.1 t.1.2 (w 0) (w 1)).1 (Fin.tail (Fin.tail w)), by
    intro w w' h
    exact le_trans ((pick _ _ _ _ _ _).2 (fun i => h _))
      (pick_mono t.2.1.2.1 t.2.2.2.1 t.2.1.2.2 t.2.2.2.2 (h 0) (h 1) _)⟩
  left_inv f := by
    apply Subtype.ext
    funext w
    have key : ∀ a b z, (pick (sl f false false) (sl f true false) (sl f false true) (sl f true true)
        a b).1 z = f.1 (Fin.cons a (Fin.cons b z)) := by
      intro a b z; cases a <;> cases b <;> rfl
    change (pick _ _ _ _ (w 0) (w 1)).1 _ = _
    rw [key, ← split6]
  right_inv t := by
    obtain ⟨⟨c, d⟩, ⟨x, hx⟩, ⟨y, hy⟩⟩ := t
    rfl

theorem card_M6 : Nat.card M6 = ∑ p : M4 × M4, Nat.card {x : M4 // p.1 ≤ x ∧ x ≤ p.2} ^ 2 := by
  rw [Nat.card_congr E6, Nat.card_sigma]
  simp [Nat.card_prod, sq]

/-! ## Transfer to masks and evaluate -/

def cnt (a b : ℕ) : ℕ := (dL.filter (fun z => sub a z && sub z b)).length

theorem card_int (c d : M4) :
    Nat.card {x : M4 // c ≤ x ∧ x ≤ d} = cnt (E4 c).1 (E4 d).1 := by
  rw [Nat.card_congr (E4.subtypeEquiv (p := fun x => c ≤ x ∧ x ≤ d)
    (q := fun z => sub (E4 c).1 z.1 = true ∧ sub z.1 (E4 d).1 = true)
    (fun x => by rw [E4_le, E4_le])), cnt]
  rw [← List.toFinset_card_of_nodup (dL_nodup.filter _), List.toFinset_filter,
    ← Nat.card_eq_finsetCard]
  exact Nat.card_congr
    { toFun := fun z => ⟨z.1.1, Finset.mem_filter.2 ⟨z.1.2, by simp [z.2.1, z.2.2]⟩⟩
      invFun := fun z => ⟨⟨z.1, (Finset.mem_filter.1 z.2).1⟩, by
        have := (Finset.mem_filter.1 z.2).2; simpa using this⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext rfl }

theorem sum_T (G : ℕ → ℕ) : ∑ a : {m // m ∈ dL.toFinset}, G a.1 = (dL.map G).sum := by
  rw [Finset.sum_coe_sort dL.toFinset G, List.sum_toFinset _ dL_nodup]

/-- Fast form: only `b ⊇ a` contribute, and the interval sits inside the up-set of `a`. -/
def upL (a : ℕ) : List ℕ := dL.filter (sub a)

def lenF (b : ℕ) : List ℕ → ℕ := List.rec 0 (fun z _ r => bi (sub z b) (r + 1) r)
def sumB (U : List ℕ) : List ℕ → ℕ := List.rec 0 (fun b _ r => lenF b U * lenF b U + r)
def sumA : List ℕ → ℕ := List.rec 0 (fun a _ r => sumB (upL a) (upL a) + r)

theorem lenF_eq (b : ℕ) : ∀ U : List ℕ, lenF b U = (U.filter (fun z => sub z b)).length
  | [] => rfl
  | z :: U => by
    show bi (sub z b) (lenF b U + 1) (lenF b U) = _
    rw [List.filter_cons, lenF_eq b U]
    cases h : sub z b <;> simp [bi]

theorem cnt_eq (a b : ℕ) : cnt a b = lenF b (upL a) := by
  rw [lenF_eq, cnt, upL, List.filter_filter]
  congr 1
  apply List.filter_congr
  intro z _
  rw [Bool.and_comm]

theorem cnt_zero {a b : ℕ} (h : sub a b = false) : cnt a b = 0 := by
  rw [cnt, List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro z _ hz
  simp only [Bool.and_eq_true] at hz
  rw [sub_trans hz.1 hz.2] at h
  exact Bool.noConfusion h

theorem sumB_eq (a : ℕ) : ∀ l : List ℕ,
    (l.map (fun b => cnt a b ^ 2)).sum = sumB (upL a) (l.filter (sub a))
  | [] => rfl
  | b :: l => by
    rw [List.map_cons, List.sum_cons, List.filter_cons, sumB_eq a l]
    cases h : sub a b
    · simp [cnt_zero h]
    · simp only [if_true]
      change _ = lenF b (upL a) * lenF b (upL a) + _
      rw [← cnt_eq, sq]
      rfl

theorem sumA_eq : ∀ l : List ℕ,
    (l.map (fun a => (dL.map (fun b => cnt a b ^ 2)).sum)).sum = sumA l
  | [] => rfl
  | a :: l => by
    rw [List.map_cons, List.sum_cons, sumA_eq l, sumB_eq]
    rfl

theorem sumA_val : sumA dL = 7828354 := by decide +kernel

end DedekindSix

open DedekindSix in
theorem solution : Nat.card {f : (Fin 6 → Bool) → Bool // Monotone f} = 7828354 := by
  rw [card_M6, Fintype.sum_equiv (E4.prodCongr E4) _ (fun q => cnt q.1.1 q.2.1 ^ 2)
    (fun p => by simp [card_int]), Fintype.sum_prod_type]
  have h1 : ∀ a : {m // m ∈ dL.toFinset},
      ∑ b : {m // m ∈ dL.toFinset}, cnt a.1 b.1 ^ 2 = (dL.map (fun b => cnt a.1 b ^ 2)).sum :=
    fun a => sum_T (fun b => cnt a.1 b ^ 2)
  simp only [h1]
  rw [sum_T (fun a => (dL.map (fun b => cnt a b ^ 2)).sum), sumA_eq, sumA_val]
