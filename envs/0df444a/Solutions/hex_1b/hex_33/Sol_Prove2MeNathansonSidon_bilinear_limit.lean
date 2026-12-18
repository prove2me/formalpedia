-- Prove2me | solution 1 for Prove2MeNathansonSidon.bilinear_limit
-- status  : ACCEPTED   (prove)
-- author  : @soup
-- created : 2026-12-18T04:18:10.634473+00:00
-- url     : https://prove2.me/submissions/53fe21c9-78e4-4c2b-a2da-f8c2d8076526

import Definitions.hex_5c.hex_b5.Def_Prove2MeNathansonSidon

open Prove2MeNathansonSidon

open scoped BigOperators

private def Direct (a b : ℕ) (X Y : Finset ℕ) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, ∀ x' ∈ X, ∀ y' ∈ Y,
    a*x + b*y = a*x' + b*y' → x = x' ∧ y = y'

private def SignedDirect (u v : ℤ) (X Y : Finset ℕ) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, ∀ x' ∈ X, ∀ y' ∈ Y,
    u*x + v*y = u*x' + v*y' → x = x' ∧ y = y'

-- Changing a sign just exchanges that coordinate between two colliding pairs.
private lemma signed_abs (u v : ℤ) (X Y : Finset ℕ) :
    SignedDirect u v X Y ↔ SignedDirect u.natAbs v.natAbs X Y := by
  have left (s t : ℤ) : SignedDirect (-s) t X Y ↔ SignedDirect s t X Y := by
    constructor <;> intro h x hx y hy x' hx' y' hy' e
    all_goals
      obtain ⟨ex, ey⟩ := h x' hx' y hy x hx y' hy' (by linarith only [e])
      exact ⟨ex.symm, ey⟩
  have right (s t : ℤ) : SignedDirect s (-t) X Y ↔ SignedDirect s t X Y := by
    constructor <;> intro h x hx y hy x' hx' y' hy' e
    all_goals
      obtain ⟨ex, ey⟩ := h x hx y' hy' x' hx' y hy (by linarith only [e])
      exact ⟨ex, ey.symm⟩
  refine Iff.trans (b := SignedDirect u.natAbs v X Y) ?_ ?_
  · rcases Int.natAbs_eq u with e | e
    · exact iff_of_eq (congrArg (fun z => SignedDirect z v X Y) e)
    · exact (iff_of_eq (congrArg (fun z => SignedDirect z v X Y) e)).trans (left _ _)
  · rcases Int.natAbs_eq v with e | e
    · exact iff_of_eq (congrArg (fun z => SignedDirect u.natAbs z X Y) e)
    · exact (iff_of_eq (congrArg (fun z => SignedDirect u.natAbs z X Y) e)).trans (right _ _)

private lemma system_iff {c : Fin 2 → ℤ} {a b g N q : ℕ} (hg : 0 < g)
    (ha : g*a = (c 0).natAbs) (hb : g*b = (c 1).natAbs) (A : Fin 2 → Finset ℕ) :
    IsSystem c N q A ↔
      (∀ i, A i ⊆ Finset.Icc 1 N ∧ (A i).card = q) ∧ Direct a b (A 0) (A 1) := by
  unfold IsSystem
  apply and_congr_right'
  refine Iff.trans (b := SignedDirect (c 0) (c 1) (A 0) (A 1)) ?_ ?_
  · constructor
    · intro h x hx y hy x' hx' y' hy' e
      have eq := h (x₁ := ![x,y]) (x₂ := ![x',y'])
        (Fin.forall_fin_two.mpr ⟨hx, hy⟩) (Fin.forall_fin_two.mpr ⟨hx', hy'⟩)
        (by simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using e)
      exact ⟨congrFun eq 0, congrFun eq 1⟩
    · intro h x hx y hy e
      simp only [Fin.sum_univ_two] at e
      exact funext (Fin.forall_fin_two.mpr
        (h _ (hx 0) _ (hx 1) _ (hy 0) _ (hy 1) e))
  · rw [signed_abs, ← ha, ← hb]
    simp only [SignedDirect, Direct, ← Nat.cast_mul, ← Nat.cast_add, Int.natCast_inj,
      mul_assoc, ← mul_add, Nat.mul_right_inj hg.ne']

private lemma sizes_bdd (c : Fin 2 → ℤ) (N : ℕ) :
    BddAbove {q : ℕ | ∃ A, IsSystem c N q A} := by
  refine ⟨N, ?_⟩
  rintro q ⟨A, h⟩
  rw [← (h.1 0).2]
  simpa using Finset.card_le_card (h.1 0).1

private lemma upper_bound {c : Fin 2 → ℤ} {a b g : ℕ} (hg : 0 < g) (ha : 0 < a)
    (ea : g*a = (c 0).natAbs) (eb : g*b = (c 1).natAbs) (N : ℕ) :
    maxSize c N ^ 2 ≤ (a+b)*N := by
  have h0 : 0 ∈ {q : ℕ | ∃ A, IsSystem c N q A} :=
    ⟨fun _ => ∅, (system_iff hg ea eb _).mpr (by simp [Direct])⟩
  have hm : ∃ A, IsSystem c N (maxSize c N) A :=
    Nat.sSup_mem ⟨0, h0⟩ (sizes_bdd c N)
  obtain ⟨A, hA⟩ := hm
  obtain ⟨h, hd⟩ := (system_iff hg ea eb A).mp hA
  have hc : ((A 0) ×ˢ (A 1)).card ≤ (Finset.Icc 1 ((a+b)*N)).card := by
    apply Finset.card_le_card_of_injOn (fun p => a*p.1 + b*p.2)
    · intro p hp
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hp
      obtain ⟨hx1, hxN⟩ := Finset.mem_Icc.mp ((h 0).1 hx)
      have hyN := (Finset.mem_Icc.mp ((h 1).1 hy)).2
      apply Finset.mem_Icc.mpr
      rw [add_mul]
      exact ⟨(Nat.mul_pos ha hx1).trans_le (Nat.le_add_right _ _),
        Nat.add_le_add (Nat.mul_le_mul_left a hxN) (Nat.mul_le_mul_left b hyN)⟩
    · intro p hp p' hp' e
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hp
      obtain ⟨hx', hy'⟩ := Finset.mem_product.mp hp'
      exact Prod.ext (hd _ hx _ hy _ hx' _ hy' e).1 (hd _ hx _ hy _ hx' _ hy' e).2
  simpa [Finset.card_product, (h 0).2, (h 1).2, pow_two] using hc

-- Bounds m,n are exclusive; p,q are the two cardinalities.
private def Pack (a b m n p q : ℕ) : Prop :=
  ∃ X Y : Finset ℕ, (∀ x ∈ X, x < m) ∧ (∀ y ∈ Y, y < n) ∧
    X.card = p ∧ Y.card = q ∧ Direct a b X Y

private lemma Pack.realize {c : Fin 2 → ℤ} {a b g m n q N : ℕ} (h : Pack a b m n q q)
    (hg : 0 < g) (ea : g*a = (c 0).natAbs) (eb : g*b = (c 1).natAbs)
    (hm : m ≤ N) (hn : n ≤ N) : q ≤ maxSize c N := by
  obtain ⟨X, Y, hX, hY, cx, cy, hd⟩ := h
  apply le_csSup (sizes_bdd c N)
  refine ⟨![X.image Nat.succ, Y.image Nat.succ], (system_iff hg ea eb _).mpr ?_⟩
  have shift {Z : Finset ℕ} {l : ℕ} (hz : ∀ z ∈ Z, z < l) (hl : l ≤ N)
      (cz : Z.card = q) : Z.image Nat.succ ⊆ Finset.Icc 1 N ∧ (Z.image Nat.succ).card = q := by
    refine ⟨?_, (Finset.card_image_of_injective _ Nat.succ_injective).trans cz⟩
    intro w hw
    obtain ⟨z, hz', rfl⟩ := Finset.mem_image.mp hw
    exact Finset.mem_Icc.mpr ⟨Nat.succ_pos _, (hz z hz').trans_le hl⟩
  refine ⟨Fin.forall_fin_two.mpr ⟨shift hX hm cx, shift hY hn cy⟩, ?_⟩
  change Direct a b (X.image Nat.succ) (Y.image Nat.succ)
  intro x hx y hy x' hx' y' hy' e
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨i', hi', rfl⟩ := Finset.mem_image.mp hx'
  obtain ⟨j', hj', rfl⟩ := Finset.mem_image.mp hy'
  simp only [Nat.mul_succ] at e
  obtain ⟨rfl, rfl⟩ := hd i hi j hj i' hi' j' hj' (by omega)
  exact ⟨rfl, rfl⟩

private lemma Pack.swap {a b m n p q : ℕ} (h : Pack a b m n p q) : Pack b a n m q p := by
  obtain ⟨X, Y, hX, hY, cx, cy, hd⟩ := h
  refine ⟨Y, X, hY, hX, cy, cx, ?_⟩
  intro y hy x hx y' hy' x' hx' e
  exact (hd x hx y hy x' hx' y' hy' (by rwa [add_comm, add_comm (a*x')])).symm

-- Prepend a freely chosen digit of radix r.
private def block (r : ℕ) (X : Finset ℕ) : Finset ℕ :=
  (Finset.range r ×ˢ X).image (fun p => p.1 + r*p.2)

private lemma mem_block {r w : ℕ} {X : Finset ℕ} (hw : w ∈ block r X) :
    ∃ i < r, ∃ x ∈ X, i + r*x = w := by
  obtain ⟨⟨i, x⟩, h, rfl⟩ := Finset.mem_image.mp hw
  exact ⟨i, Finset.mem_range.mp (Finset.mem_product.mp h).1, x, (Finset.mem_product.mp h).2, rfl⟩

private lemma block_lt {m : ℕ} {X : Finset ℕ} (hx : ∀ x ∈ X, x < m) (r : ℕ) :
    ∀ w ∈ block r X, w < r*m := by
  intro w hw
  obtain ⟨i, hi, x, hx', rfl⟩ := mem_block hw
  have h := Nat.mul_le_mul_left r (show x+1 ≤ m from hx x hx')
  rw [Nat.mul_succ] at h
  omega

private lemma digit_unique {r i j x y : ℕ} (hi : i < r) (hj : j < r)
    (e : i + r*x = j + r*y) : i = j ∧ x = y := by
  have hij : i = j := by
    simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj]
      using congrArg (· % r) e
  subst j
  exact ⟨rfl, Nat.mul_left_cancel (by omega : 0 < r) (Nat.add_left_cancel e)⟩

private lemma card_block (r : ℕ) (X : Finset ℕ) : (block r X).card = r * X.card := by
  unfold block
  rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range]
  intro p hp q hq e
  obtain ⟨hi, hx⟩ := digit_unique (Finset.mem_range.mp (Finset.mem_product.mp hp).1)
    (Finset.mem_range.mp (Finset.mem_product.mp hq).1) e
  exact Prod.ext hi hx

-- Both coordinates shift one place, but only the first gets the low digit.
private lemma Pack.radix {m n p q r l : ℕ} (h : Pack 1 1 m n p q)
    (hr : 0 < r) (hl : r*n < l+r) : Pack 1 1 (r*m) l (r*p) q := by
  obtain ⟨X, Y, hX, hY, cx, cy, hd⟩ := h
  refine ⟨block r X, Y.image (r * ·), block_lt hX r, ?_, by rw [card_block, cx], ?_, ?_⟩
  · intro w hw
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw
    have h := Nat.mul_le_mul_left r (show y+1 ≤ n from hY y hy)
    rw [Nat.mul_succ] at h
    omega
  · exact (Finset.card_image_of_injective _ (fun _ _ e => Nat.mul_left_cancel hr e)).trans cy
  · simp only [Direct, one_mul] at hd ⊢
    intro u hu v hv u' hu' v' hv' e
    obtain ⟨i, hi, x, hx, rfl⟩ := mem_block hu
    obtain ⟨i', hi', x', hx', rfl⟩ := mem_block hu'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hv'
    rw [add_assoc, ← mul_add, add_assoc i', ← mul_add] at e
    obtain ⟨rfl, es⟩ := digit_unique hi hi' e
    obtain ⟨rfl, rfl⟩ := hd x hx y hy x' hx' y' hy' es
    exact ⟨rfl, rfl⟩

-- Split the binary places: the two maximal digits m-1,n-1 are complementary.
private lemma binary_pack (j m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hs : m+n = 2^j + 1) : ∃ p q, p*q = 2^j ∧ Pack 1 1 m n p q := by
  induction j generalizing m n with
  | zero =>
    rw [pow_zero] at hs
    refine ⟨1, 1, by simp, {0}, {0}, ?_⟩
    simp [hm, hn, Direct]
  | succ j ih =>
    rw [pow_succ] at hs ⊢
    have step (u v : ℕ) (hu : 0 < u) (hv : 0 < v) (hs' : u+v = 2^j*2+1)
        (he : u % 2 = 0) : ∃ p q, p*q = 2^j*2 ∧ Pack 1 1 u v p q := by
      obtain ⟨p, q, hpq, h⟩ := ih (u/2) (v/2+1) (by omega) (by omega) (by omega)
      have h' := h.radix (r := 2) (l := v) (by decide) (by omega)
      rw [show 2*(u/2) = u by omega] at h'
      exact ⟨2*p, q, by rw [mul_assoc, hpq, mul_comm], h'⟩
    by_cases he : m % 2 = 0
    · exact step m n hm hn hs he
    · obtain ⟨p, q, hpq, h⟩ := step n m hn hm (by omega) (by omega)
      exact ⟨q, p, by rw [mul_comm, hpq], h.swap⟩

private lemma residue_unique {a b i i' x x' y y' : ℕ} (hab : a.Coprime b)
    (hi : i < b) (hi' : i' < b)
    (e : a*(i+b*x) + b*y = a*(i'+b*x') + b*y') : i = i' := by
  have he : a*(i+b*x) ≡ a*(i'+b*x') [MOD b] := by
    simpa only [Nat.ModEq, Nat.add_mul_mod_self_left] using congrArg (· % b) e
  have hm : i ≡ i' [MOD b] := by
    simpa only [Nat.ModEq, Nat.add_mul_mod_self_left] using
      Nat.ModEq.cancel_left_of_coprime hab.symm he
  exact hm.eq_of_lt_of_lt hi hi'

-- The two low digits are independently visible modulo b and a, respectively.
private lemma Pack.weighted {a b m n p q : ℕ} (h : Pack 1 1 m n p q)
    (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) :
    Pack a b (b*m) (a*n) (b*p) (a*q) := by
  obtain ⟨X, Y, hX, hY, cx, cy, hd⟩ := h
  refine ⟨block b X, block a Y, block_lt hX b, block_lt hY a,
    by rw [card_block, cx], by rw [card_block, cy], ?_⟩
  intro u hu v hv u' hu' v' hv' e
  obtain ⟨i, hi, x, hx, rfl⟩ := mem_block hu
  obtain ⟨i', hi', x', hx', rfl⟩ := mem_block hu'
  obtain ⟨j, hj, y, hy, rfl⟩ := mem_block hv
  obtain ⟨j', hj', y', hy', rfl⟩ := mem_block hv'
  have ei := residue_unique hab hi hi' e
  rw [add_comm, add_comm (a * (i'+b*x'))] at e
  have ej := residue_unique hab.symm hj hj' e
  subst i' j'
  have es : x+y = x'+y' := by
    apply Nat.mul_left_cancel (Nat.mul_pos ha hb)
    nlinarith only [e]
  simp only [Direct, one_mul] at hd
  obtain ⟨rfl, rfl⟩ := hd x hx y hy x' hx' y' hy' es
  exact ⟨rfl, rfl⟩

-- Choose the binary split at floor(a*K/(a+b)), K = 2^j. The two middle
-- radices balance the counts, and their product is a*b*K*t^2.
private lemma progression {c : Fin 2 → ℤ} {a b g : ℕ} (hg : 0 < g)
    (ea : g*a = (c 0).natAbs) (eb : g*b = (c 1).natAbs)
    (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (j : ℕ) :
    ∃ C : ℕ, 2^j ≤ 2*C ∧ (a+b)*C ≤ a*b*2^j + (a+b)^2 ∧
      ∀ t N : ℕ, 0 < t → t^2 * (a*b*2^j*C) ≤ N → a*b*2^j*t ≤ maxSize c N := by
  let d := a*2^j / (a+b)
  have hs : 0 < a+b := by omega
  have hk : 0 < 2^j := by positivity
  have hd : d < 2^j := by
    apply (Nat.div_lt_iff_lt_mul hs).mpr
    linarith only [Nat.mul_pos hb hk]
  obtain ⟨n, en⟩ := Nat.exists_eq_add_of_le hd.le
  have hn : 0 < n := by omega
  refine ⟨max (b*(d+1)) (a*n), ?_, ?_, ?_⟩
  · have hx := Nat.le_mul_of_pos_left (d+1) hb
    have hy := Nat.le_mul_of_pos_left n ha
    omega
  · have hdm : (a+b)*(d+1) ≤ a*2^j + (a+b) := by
      rw [Nat.mul_succ]
      exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
    have hdn : (a+b)*n ≤ b*2^j + (a+b) := by
      have hlt : a*2^j < (a+b)*(d+1) := Nat.lt_mul_div_succ _ hs
      linarith only [hlt, congrArg (fun z => (a+b)*z) en]
    rw [mul_max_of_nonneg _ _ (Nat.zero_le _)]
    apply max_le
    · linarith only [Nat.mul_le_mul_left b hdm, Nat.mul_le_mul_left (a+b) (Nat.le_add_left b a)]
    · linarith only [Nat.mul_le_mul_left a hdn, Nat.mul_le_mul_left (a+b) (Nat.le_add_right a b)]
  · obtain ⟨p, q, hpq, h⟩ := binary_pack j (d+1) n (Nat.succ_pos d) hn (by omega)
    have hp := Nat.pos_of_mul_pos_right (hpq.symm ▸ hk : 0 < p*q)
    have hq := Nat.pos_of_mul_pos_left (hpq.symm ▸ hk : 0 < p*q)
    intro t N ht hN
    let r := a*q*t
    let s := b*p*t
    have hr : 0 < r := by unfold r; positivity
    have hsp : 0 < s := by unfold s; positivity
    have h₁ := h.radix hr (l := r*n) (by omega)
    have h₂ := h₁.swap.radix hsp (l := s*(r*(d+1))) (by omega)
    have h₃ := h₂.swap.weighted ha hb hab
    have cx : b*(r*p) = a*b*2^j*t := by rw [← hpq]; unfold r; ring
    have cy : a*(s*q) = a*b*2^j*t := by rw [← hpq]; unfold s; ring
    rw [cx, cy] at h₃
    apply h₃.realize hg ea eb
    · calc
        b*(s*(r*(d+1))) = t^2 * (a*b*2^j*(b*(d+1))) := by rw [← hpq]; unfold r s; ring
        _ ≤ N := (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (le_max_left _ _))).trans hN
    · calc
        a*(s*(r*n)) = t^2 * (a*b*2^j*(a*n)) := by rw [← hpq]; unfold r s; ring
        _ ≤ N := (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (le_max_right _ _))).trans hN

-- Between successive thresholds L*C*t^2 the last available size is L*t.
private lemma round_down {f : ℕ → ℕ} {L C : ℕ} {d : ℝ}
    (hL : 0 < L) (hC : 0 < C) (hd : d*C < L)
    (h : ∀ t N : ℕ, 0 < t → t^2 * (L*C) ≤ N → L*t ≤ f N) :
    ∀ᶠ N : ℕ in Filter.atTop, d < (f N : ℝ)^2 / N := by
  rcases lt_or_ge d 0 with hd0 | hd0
  · exact Filter.Eventually.of_forall fun N => hd0.trans_le (by positivity)
  have hLC := Nat.mul_pos hL hC
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  obtain ⟨k, hk⟩ := exists_nat_gt (2*L / ((L : ℝ) - d*C))
  refine Filter.eventually_atTop.mpr ⟨(k+1)^2 * (L*C), ?_⟩
  intro N hN
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  let t := (N / (L*C)).sqrt
  have ht : k+1 ≤ t := Nat.le_sqrt'.mpr ((Nat.le_div_iff_mul_le hLC).mpr hN)
  have hsize := h t N (by omega) ((Nat.le_div_iff_mul_le hLC).mp (Nat.sqrt_le' _))
  have hnext : N < (t+1)^2 * (L*C) :=
    (Nat.div_lt_iff_lt_mul hLC).mp (Nat.lt_succ_sqrt' _)
  have ht' : (k : ℝ) < t+1 := by exact_mod_cast (show k < t+1 by omega)
  have he := (div_lt_iff₀ (sub_pos.mpr hd)).mp (hk.trans ht')
  have hgap : d*C*((t : ℝ)+1)^2 < L*(t : ℝ)^2 := by
    linarith only [mul_lt_mul_of_pos_right he (by positivity : (0 : ℝ) < t+1), hL']
  apply (lt_div_iff₀ (by exact_mod_cast hN0 : 0 < (N : ℝ))).mpr
  calc
    d*N ≤ d * (((t : ℝ)+1)^2 * (L*C)) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hnext.le) hd0
    _ < ((L : ℝ)*t)^2 := by linarith only [mul_lt_mul_of_pos_left hgap hL']
    _ ≤ (f N : ℝ)^2 := by exact_mod_cast Nat.pow_le_pow_left hsize 2

private lemma limit_of_packs {f : ℕ → ℕ} {S B : ℕ} (hB : 0 < B)
    (upper : ∀ N, f N ^ 2 ≤ S*N)
    (lower : ∀ j : ℕ, ∃ C : ℕ, 2^j ≤ 2*C ∧ S*C ≤ B*2^j + S^2 ∧
      ∀ t N : ℕ, 0 < t → t^2 * (B*2^j*C) ≤ N → B*2^j*t ≤ f N) :
    Filter.Tendsto (fun N : ℕ => (f N : ℝ)^2 / N) Filter.atTop (nhds (S : ℝ)) := by
  apply tendsto_order.mpr
  constructor
  · intro d hd
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (2*(S : ℝ)^2 / (S-d)) (by norm_num : (1 : ℝ) < 2)
    obtain ⟨C, hc, hwidth, h⟩ := lower j
    have hC : 0 < C := by
      have : 0 < (2 : ℕ)^j := by positivity
      omega
    apply round_down (by positivity : 0 < B*2^j) hC _ h
    have h₁ : (2 : ℝ)^j ≤ 2*C := by exact_mod_cast hc
    have h₂ : (S : ℝ)*C ≤ ((B*2^j : ℕ) : ℝ) + (S : ℝ)^2 := by exact_mod_cast hwidth
    have h₃ := (div_lt_iff₀ (sub_pos.mpr hd)).mp (hj.trans_le h₁)
    linarith only [h₂, h₃]
  · intro d hd
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    apply lt_of_le_of_lt _ hd
    apply (div_le_iff₀ (by exact_mod_cast (show 0 < N from hN) : 0 < (N : ℝ))).mpr
    exact_mod_cast upper N

theorem solution(c : Fin 2 → ℤ) (_hnz : ∀ i, c i ≠ 0) :
    Filter.Tendsto (fun N : ℕ => (maxSize c N : ℝ)^2/(N : ℝ)) Filter.atTop
      (nhds (((c 0).natAbs + (c 1).natAbs : ℕ) /
        (Nat.gcd (c 0).natAbs (c 1).natAbs : ℝ))) := by
  let g := Nat.gcd (c 0).natAbs (c 1).natAbs
  let a := (c 0).natAbs / g
  let b := (c 1).natAbs / g
  have h0 := Int.natAbs_pos.mpr (_hnz 0)
  have h1 := Int.natAbs_pos.mpr (_hnz 1)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ h0
  have ea : g*a = (c 0).natAbs := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have eb : g*b = (c 1).natAbs := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have ha : 0 < a := Nat.pos_of_mul_pos_left (ea.symm ▸ h0 : 0 < g*a)
  have hb : 0 < b := Nat.pos_of_mul_pos_left (eb.symm ▸ h1 : 0 < g*b)
  have hab : a.Coprime b := Nat.coprime_div_gcd_div_gcd hg
  have val : (((c 0).natAbs + (c 1).natAbs : ℕ) : ℝ) / g = ((a+b : ℕ) : ℝ) := by
    apply (div_eq_iff (by positivity : (g : ℝ) ≠ 0)).mpr
    exact_mod_cast (show (c 0).natAbs + (c 1).natAbs = (a+b)*g by
      rw [mul_comm, mul_add, ea, eb])
  rw [val]
  exact limit_of_packs (Nat.mul_pos ha hb) (upper_bound hg ha ea eb)
    (progression hg ea eb ha hb hab)
