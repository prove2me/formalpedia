-- Prove2me | solution 1 for RadoSquare.valid_colorings
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-16T02:06:14.541329+00:00
-- url     : https://prove2.me/submissions/ce9f3183-ffc6-4a69-a3ba-c5433e496f08

import Mathlib

/- Alexander Richard Towell, v3, Proposition 15 and Corollary 17, pp. 9–11,
https://doi.org/10.5281/zenodo.20636185 (CC BY 4.0). Lean with OpenAI Codex.
Replayed the following accepted proof by queelius with one shared import
and its original theorem name in place of the submission name.
https://prove2.me/submissions/5b41ef26-2e1c-492f-b7ee-e3a1263e5603
-/

/- Alexander Richard Towell, The Perfect Square Law for Distinct-Variable Rado
Numbers, v3, Lemma 5, pp. 4–9, https://doi.org/10.5281/zenodo.20636185
(CC BY 4.0). Lean adaptation with substantial OpenAI Codex assistance. -/
namespace TowellSquare

def Free (b : ℕ) (c : ℕ → Bool) : Prop :=
  ¬ ∃ x y z : ℕ, x ∈ Set.Ico 1 (b ^ 2) ∧ y ∈ Set.Ico 1 (b ^ 2) ∧
    z ∈ Set.Ico 1 (b ^ 2) ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
    x + b * y = b * z ∧ c x = c y ∧ c y = c z

variable {b k : ℕ} {c : ℕ → Bool}

theorem edge (h : Free b c) (x y z : ℕ)
    (ok : 1 ≤ x ∧ x < b ^ 2 ∧ 1 ≤ y ∧ y < b ^ 2 ∧ 1 ≤ z ∧ z < b ^ 2 ∧
            x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ x + b * y = b * z) :
    ¬ (c x = c y ∧ c y = c z) := by
  obtain ⟨hx, hx', hy, hy', hz, hz', hxy, hxz, hyz, e⟩ := ok
  exact fun hk => h ⟨x, y, z, ⟨hx,hx'⟩, ⟨hy,hy'⟩, ⟨hz,hz'⟩, hxy,hxz,hyz,e,hk⟩

theorem eitherColor {A B : Bool} (d : A ≠ B) (v : Bool) :
    v = A ∨ v = B := by
  cases A <;> cases B <;> cases v <;> simp_all

theorem colored (h : Free b c) (x y z : ℕ)
    (ok : 1 ≤ x ∧ x < b ^ 2 ∧ 1 ≤ y ∧ y < b ^ 2 ∧ 1 ≤ z ∧ z < b ^ 2 ∧
            x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ x + b * y = b * z) :
    (c x = true ∨ c y = true ∨ c z = true) ∧
    (c x = false ∨ c y = false ∨ c z = false) := by
  have eq := edge h x y z ok
  revert eq
  generalize c x = X
  generalize c y = Y
  generalize c z = Z
  cases X <;> cases Y <;> cases Z <;> decide

theorem four (h : Free 4 c) : c 4 = c 8 ∧ c 8 = c 12 := by
  have e1 := colored h 4 1 2 (by decide)
  have e2 := colored h 12 1 4 (by decide)
  have e3 := colored h 12 2 5 (by decide)
  have e4 := colored h 4 5 6 (by decide)
  have e5 := colored h 12 6 9 (by decide)
  have e6 := colored h 4 9 10 (by decide)
  have e7 := colored h 8 10 12 (by decide)
  have e8 := colored h 8 1 3 (by decide)
  have e9 := colored h 4 2 3 (by decide)
  have e10 := colored h 12 4 7 (by decide)
  have e11 := colored h 8 7 9 (by decide)
  have e12 := colored h 4 11 12 (by decide)
  have e13 := colored h 8 11 13 (by decide)
  have e14 := colored h 4 12 13 (by decide)
  have e15 := colored h 12 3 6 (by decide)
  have e16 := colored h 8 5 7 (by decide)
  have e17 := colored h 8 4 6 (by decide)
  have e18 := colored h 8 2 4 (by decide)
  have e19 := colored h 8 3 5 (by decide)
  grind (splits := 100)

theorem five (h : Free 5 c) : c 5 = c 10 := by
  have e1 := colored h 5 1 2 (by decide)
  have e2 := colored h 10 2 4 (by decide)
  have e3 := colored h 5 3 4 (by decide)
  have e4 := colored h 15 1 4 (by decide)
  have e5 := colored h 20 1 5 (by decide)
  have e6 := colored h 15 3 6 (by decide)
  have e7 := colored h 20 3 7 (by decide)
  have e8 := colored h 5 6 7 (by decide)
  have e9 := colored h 10 1 3 (by decide)
  have e10 := colored h 5 2 3 (by decide)
  grind (splits := 100)

/-- Along a short interval, two successive distances cannot be excluded in
opposite colors. Both branches of the alternating argument use the same step. -/
theorem cascade (A B : Bool) (hk : 1 ≤ k)
    (ha : ∀ t : ℕ, 1 ≤ t → t + k ≤ 3 * k + 2 →
      c t = A → c (t + k) ≠ A)
    (hb : ∀ t : ℕ, 1 ≤ t → t + (k + 1) ≤ 3 * k + 2 →
      c t = B → c (t + (k + 1)) ≠ B) : A = B := by
  by_contra hd
  have exclude (s : ℕ) (hs : 1 ≤ s) (hs' : s ≤ k + 1) : c s ≠ B := by
    intro start
    have run : ∀ i : ℕ, i ≤ k + 1 → c (s + i) = B := by
      intro i
      induction i with
      | zero => intro _; exact start
      | succ i ih =>
        intro hi
        have q := hb (s + i) (by omega) (by omega) (ih (by omega))
        rcases eitherColor hd (c (s + i.succ)) with bad | good
        · have p := ha (s + i.succ) (by omega) (by omega) bad
          rw [show s + i.succ + k = s + i + (k + 1) by omega] at p
          exact ((eitherColor hd _).elim p q).elim
        · exact good
    exact hb s hs (by omega) start (run (k + 1) le_rfl)
  have col (s : ℕ) (hs : 1 ≤ s) (hs' : s ≤ k + 1) : c s = A :=
    (eitherColor hd _).resolve_right (exclude s hs hs')
  exact ha 1 le_rfl (by omega) (col 1 le_rfl (by omega)) (col _ (by omega) (by omega))

theorem distance (h : Free b c) (hi : 1 ≤ k) (hx : k * b < b ^ 2)
    (t : ℕ) (ht : 1 ≤ t)
    (hz : t + k < k * b) (eq : c t = c (k * b)) :
    c (t + k) ≠ c (k * b) := by
  intro ez
  apply edge h (k * b) t (t + k) _ ⟨eq.symm,eq.trans ez.symm⟩
  · exact ⟨by omega, hx, ht, by omega, by omega, by omega,
      by omega, by omega, by omega, by ring⟩

theorem adjacent (h : Free b c) (hb : 4 ≤ b) (hk : 1 ≤ k) (hkb : k + 1 < b) :
    c (k * b) = c ((k + 1) * b) := by
  by_cases reg : 3 * k + 2 < k * b
  · have hx : (k + 1) * b < b ^ 2 := by
      rw [sq]
      exact Nat.mul_lt_mul_of_pos_right hkb (by omega)
    have hy : k * b < (k + 1) * b := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    apply cascade (c (k * b)) (c ((k + 1) * b)) hk (c := c)
    · exact fun t ht hz => distance h hk (hy.trans hx) t ht (by omega)
    · exact fun t ht hz => distance h (by omega) hx t ht (by omega)
  · have lo : 4 * k ≤ k * b := by rw [Nat.mul_comm k b]; exact Nat.mul_le_mul_right k hb
    have kp : k = 1 ∨ k = 2 := by omega
    rcases kp with rfl | rfl
    · rw [one_mul] at reg
      have e : b = 4 ∨ b = 5 := by omega
      rcases e with rfl | rfl
      · exact (four h).1
      · exact five h
    · have e : b = 4 := by omega
      subst b
      exact (four h).2

theorem rigid (h : Free b c) (hb : 4 ≤ b) :
    (∀ i : ℕ, 1 ≤ i → i < b → c (i * b) = c b) ∧
    c 1 = (!(c b)) ∧ c (b + 1) = (!(c b)) := by
  have common : ∀ i : ℕ, 1 ≤ i → i < b → c (i * b) = c b := by
    intro i
    induction i with
    | zero => omega
    | succ i ih =>
      intro hi hi'
      by_cases hz : i = 0
      · subst i
        simp
      exact (adjacent h hb (by omega) hi').symm.trans (ih (by omega) (by omega))
  refine ⟨common, ?_⟩
  have hp : 0 < b := by omega
  have left : 2 * b < (b - 1) * b := Nat.mul_lt_mul_of_pos_right (by omega) hp
  have right : (b - 1) * b < b ^ 2 := by rw [sq];exact Nat.mul_lt_mul_of_pos_right (by omega) hp
  have last := common (b - 1) (by omega) (by omega)
  have block (t : ℕ) (ht : 1 ≤ t) (hz : t + (b - 1) ≤ 2 * b)
      (hc : c (t + (b - 1)) = c b) : c t = (!(c b)) := by
    have ne : c t ≠ c b := fun eq =>
      distance h (by omega) right t ht (by omega) (eq.trans last.symm) (hc.trans last.symm)
    revert ne
    cases c t <;> cases c b <;> decide
  constructor
  · apply block 1 le_rfl (by omega)
    rw [show 1 + (b - 1) = b by omega]
  · apply block (b + 1) (by omega) (by omega)
    rw [show b + 1 + (b - 1) = 2 * b by omega]
    exact common 2 (by omega) (by omega)

end TowellSquare

theorem RadoSquare.rigidity (b : ℕ) (hb : 4 ≤ b) (c : ℕ → Bool)
    (h : ¬ ∃ x y z : ℕ, x ∈ Set.Ico 1 (b ^ 2) ∧ y ∈ Set.Ico 1 (b ^ 2) ∧
      z ∈ Set.Ico 1 (b ^ 2) ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      x + b * y = b * z ∧ c x = c y ∧ c y = c z) :
    (∀ i : ℕ, 1 ≤ i → i < b → c (i * b) = c b) ∧
    c 1 = (!(c b)) ∧ c (b + 1) = (!(c b)) := by
  exact TowellSquare.rigid h hb


/- Alexander Richard Towell, v3, Proposition 15 and Corollary 17, pp. 9–11,
https://doi.org/10.5281/zenodo.20636185 (CC BY 4.0).
Lean formalization with substantial OpenAI Codex assistance. -/
namespace TowellSquare

variable {b n k q r : ℕ} {c : ℕ → Bool}

def special (b n : ℕ) : Prop :=
  n + 1 = b ∨ n + 1 = b ^ 2 ∨ 2 * n + 1 = b ^ 2

theorem carry {w : ℕ} (hr : 0 < r) (hs : r < 2 * b)
    (h : q * b + r = w * b) : q + 1 = w ∧ r = b := by
  have lo : q < w := Nat.lt_of_mul_lt_mul_right (show q * b < w * b by omega)
  have hi : w < q + 2 := Nat.lt_of_mul_lt_mul_right (show w * b < (q + 2) * b by
    rw [Nat.add_mul]
    omega)
  have hw : q + 1 = w := by omega
  rw [← hw, Nat.add_mul, one_mul] at h
  exact ⟨hw, by omega⟩

theorem digits (hb : 4 ≤ b) (hr : 0 < r) (hrb : r < b)
    (eq : n = q * b + r) :
    special b n ↔ (q = 0 ∨ r = q) ∧ (q + 1 = b ∨ r + q + 1 = b) := by
  unfold special
  constructor
  · rintro (h | h | h)
    · have e := carry (b:=b) (q:=q) (r:=r+1) (w:=1) (by omega) (by omega)
        (by rw [one_mul]; omega)
      omega
    · rw [sq] at h
      have e := carry (b:=b) (q:=q) (r:=r+1) (w:=b) (by omega) (by omega) (by omega)
      omega
    · rw [sq] at h
      have e := carry (b:=b) (q:=2*q) (r:=2*r+1) (w:=b) (by omega) (by omega)
        (by rw [Nat.mul_assoc];omega)
      omega
  · rintro ⟨h₁,h₂⟩
    rcases h₁ with h | h
    · subst q
      simp only [zero_mul, zero_add] at eq
      omega
    · rcases h₂ with h' | h'
      · right;left
        rw [eq,h,sq]
        calc
          q * b + q + 1 = (q + 1) * b := by rw [Nat.add_mul,one_mul];omega
          _ = b * b := by rw [h']
      · right;right
        rw [eq,h,sq]
        calc
          2 * (q * b + q) + 1 = (2 * q + 1) * b := by
            rw [Nat.add_mul,one_mul,Nat.mul_assoc]
            omega
          _ = b * b := by rw [show 2 * q + 1 = b by omega]

theorem window (hb : 4 ≤ b) (hk : 1 ≤ k) (hkb : k < b) :
    k * b ∈ Set.Ico 1 (b ^ 2) := by
  constructor
  · exact Nat.mul_pos hk (by omega)
  · rw [sq];exact Nat.mul_lt_mul_of_pos_right hkb (by omega)

theorem multiple_parts (hn : n ∈ Set.Ico 1 (b ^ 2)) (d : b ∣ n) :
    ∃ i : ℕ, 1 ≤ i ∧ i < b ∧ n = i * b := by
  obtain ⟨i, rfl⟩ := d
  rw [Nat.mul_comm] at hn ⊢
  obtain ⟨hl,hu⟩ := hn
  rw [sq] at hu
  exact ⟨i, by by_contra! e;rw [show i = 0 by omega,zero_mul] at hl;omega,
    Nat.lt_of_mul_lt_mul_right hu,rfl⟩

theorem mixed {u v : ℕ} (h : Free b c) (hb : 4 ≤ b)
    (hm : ∀ i : ℕ, 1 ≤ i → i < b → c (i * b) = c b)
    (hk : 1 ≤ k) (hkb : k < b)
    (hu : u ∈ Set.Ico 1 (b ^ 2)) (hv : v ∈ Set.Ico 1 (b ^ 2))
    (hku : k * b ≠ u) (hkv : k * b ≠ v) (he : u + k = v)
    (cu : c u = c b) (cv : c v = c b) : False := by
  have hx := window hb hk hkb
  exact h ⟨k*b,u,v,hx,hu,hv,hku,hkv,by omega,by rw [← he]; ring,
    (hm k hk hkb).trans cu.symm, cu.trans cv.symm⟩

theorem forced (h : Free b c) (hb : 4 ≤ b)
    (hn : n ∈ Set.Ico 1 (b ^ 2)) (cn : c n = c b) (nd : ¬ b ∣ n) :
    special b n := by
  have hm := (RadoSquare.rigidity b hb c h).1
  let q := n / b
  let r := n % b
  have hq : q < b := (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).mpr (by simpa [sq] using hn.2)
  have hrb : r < b := Nat.mod_lt _ (by omega)
  have hr : 0 < r := Nat.pos_of_ne_zero (fun e => nd (Nat.dvd_of_mod_eq_zero e))
  have eq : n = q * b + r := by
    rw [Nat.mul_comm, Nat.add_comm]
    exact (Nat.mod_add_div n b).symm
  have miss (i : ℕ) : i * b ≠ n := fun e => nd (e ▸ dvd_mul_left b i)
  have hq0 : 0 ≤ q := Nat.zero_le q
  rw [digits hb hr hrb eq]
  constructor
  · by_contra! p
    exact mixed h hb hm hr hrb (window hb (by omega : 1 ≤ q) hq) hn
      (fun e => p.2 (Nat.mul_right_cancel (by omega) e)) (miss r) eq.symm (hm q (by omega) hq) cn
  · by_contra! p
    have hl : 1 ≤ b - r := by omega
    have he : n + (b - r) = (q + 1) * b := by rw [Nat.add_mul,one_mul];omega
    exact mixed h hb hm hl (by omega) hn (window hb (by omega : 1 ≤ q+1) (by omega))
      (miss _) (fun e => p.2 (by have := Nat.mul_right_cancel (by omega) e; omega))
      he cn (hm _ (by omega) (by omega))

theorem separate (hb : 4 ≤ b) {a d : ℕ} (ha : special b a) (hd : special b d)
    (hlt : a < d) : a + b ≤ d := by
  have bound : 4 * b ≤ b ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right b hb
  unfold special at *
  omega

theorem no_pair (hb : 4 ≤ b) (hk : 1 ≤ k) (hkb : k < b) {u v : ℕ}
    (hu : u ∈ Set.Ico 1 (b ^ 2)) (hv : v ∈ Set.Ico 1 (b ^ 2))
    (hku : k * b ≠ u) (hkv : k * b ≠ v) (he : u + k = v)
    (cu : b ∣ u ∨ special b u) (cv : b ∣ v ∨ special b v) : False := by
  rcases cu with du|su <;> rcases cv with dv|sv
  · have dk := (Nat.dvd_add_iff_right du).mpr (he.symm ▸ dv)
    exact (not_le.mpr hkb) (Nat.le_of_dvd hk dk)
  · obtain ⟨j,hj,_,eu⟩ := multiple_parts hu du
    have z := ((digits hb hk hkb (show v = j * b + k by rw [← he, eu])).mp sv).1
    exact hku (by rw [show k = j by omega,eu])
  · obtain ⟨j,hj,hjb,ev⟩ := multiple_parts hv dv
    have hu' : u = (j - 1) * b + (b - k) := by
      have aux : (j - 1) * b + b = j * b := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hj]
      omega
    have z := ((digits hb (by omega) (by omega) hu').mp su).2
    exact hkv (by rw [show k = j by omega,ev])
  · have := separate hb su sv (by omega)
    omega

def rule (b : ℕ) (c : ℕ → Bool) : Prop :=
  ∀ i ∈ Set.Ico 1 (b ^ 2),
    (b ∣ i → c i = c b) ∧ (c i = c b → b ∣ i ∨ special b i)

theorem characterize (hb : 4 ≤ b) (f : ℕ → Bool) : Free b f ↔ rule b f := by
  constructor
  · intro h n hn
    constructor
    · intro nd
      obtain ⟨i,hi,hb',rfl⟩ := multiple_parts hn nd
      exact (RadoSquare.rigidity b hb f h).1 i hi hb'
    · intro cn
      exact or_iff_not_imp_left.mpr (forced h hb hn cn)
  · rintro law ⟨x,y,z,hx,hy,hz,xy,xz,_,e,fxy,fyz⟩
    have dx : b ∣ x := by
      apply (Nat.dvd_add_iff_left (dvd_mul_right b y)).2
      rw [e]
      exact dvd_mul_right b z
    have eq : f y = f b := fxy.symm.trans ((law x hx).1 dx)
    obtain ⟨i,hi,hib,rfl⟩ := multiple_parts hx dx
    have shift : y + i = z := Nat.mul_left_cancel (by omega : 0 < b)
      (calc b * (y+i) = i*b + b*y := by ring
            _ = b*z := e)
    exact no_pair hb hi hib hy hz xy xz shift ((law y hy).2 eq) ((law z hz).2 (fyz.symm.trans eq))

theorem special_not_dvd (hb : 4 ≤ b) (s : special b n) : ¬ b ∣ n := by
  intro d
  have bad : ¬ b ∣ 1 := by simp only [Nat.dvd_one];omega
  have dp : b ∣ b ^ 2 := by rw [sq];exact dvd_mul_right b b
  apply bad
  rcases s with e|e|e
  · apply (Nat.dvd_add_iff_right d).2
    rw [e]
  · apply (Nat.dvd_add_iff_right d).2
    rwa [e]
  · apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right d 2)).2
    rwa [e]

def paint (b : ℕ) (base low high mid : Bool) (n : ℕ) : Bool :=
  if n ∈ Set.Ico 1 (b ^ 2) then
    if b ∣ n then base
    else if n + 1 = b then low
    else if n + 1 = b ^ 2 then high
    else if 2 * n + 1 = b ^ 2 then mid
    else !base
  else false

def normalized (b : ℕ) : Set (ℕ → Bool) :=
  {c | Free b c ∧ ∀ n : ℕ, n ∉ Set.Ico 1 (b ^ 2) → c n = false}

theorem square_bound (hb : 4 ≤ b) : 4 * b ≤ b ^ 2 := by
  rw [sq]
  exact Nat.mul_le_mul_right b hb

theorem paint_base (hb : 4 ≤ b) (a l h m : Bool) : paint b a l h m b = a := by
  have bound := square_bound hb
  have hi : b ∈ Set.Ico 1 (b ^ 2) := ⟨by omega,by omega⟩
  simp [paint,hi]

theorem paint_low (hb : 4 ≤ b) (a l h m : Bool) : paint b a l h m (b-1) = l := by
  have bound := square_bound hb
  have hi : b-1 ∈ Set.Ico 1 (b ^ 2) := ⟨by omega,by omega⟩
  have hl : b - 1 + 1 = b := by omega
  have nd := special_not_dvd hb (Or.inl hl : special b (b - 1))
  simp only [paint, if_pos hi, if_neg nd, if_pos hl]

theorem paint_high (hb : 4 ≤ b) (a l h m : Bool) : paint b a l h m (b^2-1) = h := by
  have bound := square_bound hb
  have hi : b^2-1 ∈ Set.Ico 1 (b ^ 2) := ⟨by omega,by omega⟩
  have hl : b^2 - 1 + 1 ≠ b := by omega
  have hh : b^2 - 1 + 1 = b ^ 2 := by omega
  have nd := special_not_dvd hb (Or.inr (Or.inl hh) : special b (b^2 - 1))
  simp only [paint, if_pos hi, if_neg nd, if_neg hl, if_pos hh]

theorem paint_mid (hb : 4 ≤ b) (a l h m : Bool) (hn : 2*n+1 = b^2) :
    paint b a l h m n = m := by
  have bound := square_bound hb
  have hi : n ∈ Set.Ico 1 (b ^ 2) := ⟨by omega,by omega⟩
  have hl : n + 1 ≠ b := by omega
  have hh : n + 1 ≠ b ^ 2 := by omega
  have nd := special_not_dvd hb (Or.inr (Or.inr hn) : special b n)
  simp only [paint, if_pos hi, if_neg nd, if_neg hl, if_neg hh, if_pos hn]

theorem paint_mem (hb : 4 ≤ b) (a l h m : Bool) :
    paint b a l h m ∈ normalized b := by
  constructor
  · apply (characterize hb _).2
    intro i hi
    rw [paint_base hb]
    constructor
    · intro d
      simp only [paint, if_pos hi, if_pos d]
    · intro eq
      by_contra bad
      unfold special at bad
      push Not at bad
      obtain ⟨nd,hl,hh,hm⟩ := bad
      simp only [paint, if_pos hi, if_neg nd, if_neg hl, if_neg hh, if_neg hm] at eq
      cases a <;> contradiction
  · intro i hi
    simp only [paint, if_neg hi]

theorem reconstruct (hb : 4 ≤ b) (hc : c ∈ normalized b) (m : Bool)
    (mid : ∀ i : ℕ, 2 * i + 1 = b ^ 2 → c i = m) :
    paint b (c b) (c (b-1)) (c (b^2-1)) m = c := by
  funext i
  by_cases hi : i ∈ Set.Ico 1 (b ^ 2)
  · obtain ⟨one,two⟩ := (characterize hb c).mp hc.1 i hi
    simp only [paint, if_pos hi]
    split
    · exact (one (by assumption)).symm
    · rename_i nd
      split
      · congr 1; omega
      · rename_i lo
        split
        · congr 1; omega
        · rename_i high
          split
          · exact (mid _ (by assumption)).symm
          · rename_i md
            have ne : c i ≠ c b := by
              intro e
              rcases two e with p|p
              · exact nd p
              · unfold special at p
                omega
            revert ne
            cases c i <;> cases c b <;> decide
  · simp only [paint, if_neg hi, hc.2 i hi]

theorem count (hb : 4 ≤ b) :
    (normalized b).ncard = if b % 2 = 0 then 8 else 16 := by
  have parity : b ^ 2 % 2 = b % 2 := by
    rw [sq, Nat.mul_mod]
    rcases Nat.mod_two_eq_zero_or_one b with e|e <;> rw [e]
  split
  · rename_i even
    let enc : Bool × Bool × Bool → (ℕ → Bool) :=
      fun t => paint b t.1 t.2.1 t.2.2 false
    have inj : Function.Injective enc := by
      rintro ⟨a,l,h⟩ ⟨a',l',h'⟩ e
      have ea := congrFun e b
      have el := congrFun e (b-1)
      have eh := congrFun e (b^2-1)
      simp only [enc, paint_base hb, paint_low hb, paint_high hb] at ea el eh
      exact Prod.ext ea (Prod.ext el eh)
    have full : normalized b = Set.range enc := by
      ext f
      constructor
      · intro hf
        refine ⟨(f b, f (b - 1), f (b^2 - 1)), reconstruct hb hf false ?_⟩
        intro i hi
        omega
      · rintro ⟨t,rfl⟩
        exact paint_mem hb _ _ _ _
    rw [full, Set.ncard_range_of_injective inj, Nat.card_eq_fintype_card]
    decide
  · rename_i odd
    let p := (b ^ 2 - 1)/2
    have ep : 2 * p + 1 = b ^ 2 := by dsimp [p];omega
    let enc : Bool × Bool × Bool × Bool → (ℕ → Bool) :=
      fun t => paint b t.1 t.2.1 t.2.2.1 t.2.2.2
    have inj : Function.Injective enc := by
      rintro ⟨a,l,h,m⟩ ⟨a',l',h',m'⟩ e
      have ea := congrFun e b
      have el := congrFun e (b-1)
      have eh := congrFun e (b^2-1)
      have em := congrFun e p
      simp only [enc, paint_base hb, paint_low hb, paint_high hb, paint_mid hb _ _ _ _ ep] at ea el eh em
      exact Prod.ext ea (Prod.ext el (Prod.ext eh em))
    have full : normalized b = Set.range enc := by
      ext f
      constructor
      · intro hf
        refine ⟨(f b, f (b-1), f (b^2-1), f p), reconstruct hb hf (f p) ?_⟩
        intro i hi
        rw [show i = p by omega]
      · rintro ⟨t,rfl⟩
        exact paint_mem hb _ _ _ _
    rw [full, Set.ncard_range_of_injective inj, Nat.card_eq_fintype_card]
    decide

end TowellSquare

theorem solution (b : ℕ) (hb : 4 ≤ b) :
    let good := fun c : ℕ → Bool =>
      ¬ ∃ x y z : ℕ, x ∈ Set.Ico 1 (b ^ 2) ∧ y ∈ Set.Ico 1 (b ^ 2) ∧
        z ∈ Set.Ico 1 (b ^ 2) ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
        x + b * y = b * z ∧ c x = c y ∧ c y = c z
    (∀ c : ℕ → Bool, good c ↔ ∀ n ∈ Set.Ico 1 (b ^ 2),
      (b ∣ n → c n = c b) ∧
      (c n = c b → b ∣ n ∨ n + 1 = b ∨ n + 1 = b ^ 2 ∨ 2 * n + 1 = b ^ 2)) ∧
    {c : ℕ → Bool | good c ∧ ∀ n : ℕ, n ∉ Set.Ico 1 (b ^ 2) → c n = false}.ncard =
      if b % 2 = 0 then 8 else 16 := by
  exact ⟨TowellSquare.characterize hb, TowellSquare.count hb⟩
