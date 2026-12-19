-- Prove2me | solution 1 for JwsEd25519Verify.smul_B_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-19T09:31:39.37008+00:00
-- url     : https://prove2.me/submissions/e4ef270e-3802-4dce-b5a8-662604680711

import Mathlib
import Definitions.hex_b3.hex_2b.Def_JwsEd25519Verify

namespace PrattLib

/-- Square-and-multiply modular power with a fuel bound; kernel-evaluable. -/
def pmAux : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, acc => acc
  | f + 1, b, e, m, acc =>
      if e = 0 then acc
      else pmAux f (b * b % m) (e / 2) m (if e % 2 = 1 then acc * b % m else acc)

def powMod (b e m : ℕ) : ℕ := pmAux 300 b e m 1

theorem pmAux_spec (m : ℕ) : ∀ (f b e acc : ℕ), e < 2 ^ f →
    pmAux f b e m acc % m = acc * b ^ e % m
  | 0, b, e, acc, h => by
      have : e = 0 := by simpa using h
      subst this
      simp [pmAux]
  | f + 1, b, e, acc, h => by
      unfold pmAux
      by_cases he : e = 0
      · subst he; simp
      · rw [if_neg he]
        have hlt : e / 2 < 2 ^ f := by
          have : e < 2 * 2 ^ f := by rw [pow_succ] at h; omega
          omega
        have ih := pmAux_spec m f (b * b % m) (e / 2) (if e % 2 = 1 then acc * b % m else acc) hlt
        refine ih.trans ?_
        have hb : (b * b % m) ^ (e / 2) ≡ (b * b) ^ (e / 2) [MOD m] :=
          (Nat.mod_modEq _ _).pow _
        have he2 : e = 2 * (e / 2) + e % 2 := (Nat.div_add_mod e 2).symm
        by_cases h2 : e % 2 = 1
        · rw [if_pos h2]
          have h1 : acc * b % m ≡ acc * b [MOD m] := Nat.mod_modEq _ _
          have := h1.mul hb
          refine this.trans ?_
          have : acc * b ^ e = acc * b * (b * b) ^ (e / 2) := by
            conv_lhs => rw [he2, h2]
            rw [pow_add, pow_mul]
            ring
          rw [this]
        · rw [if_neg h2]
          have h2' : e % 2 = 0 := by omega
          have := (Nat.ModEq.refl acc).mul hb
          refine this.trans ?_
          have : acc * b ^ e = acc * (b * b) ^ (e / 2) := by
            conv_lhs => rw [he2, h2']
            rw [add_zero, pow_mul]
            ring
          rw [this]

theorem powMod_spec (b e m : ℕ) (he : e < 2 ^ 300) : powMod b e m % m = b ^ e % m := by
  unfold powMod
  rw [pmAux_spec m 300 b e 1 he]
  simp

theorem cover_aux (r : ℕ) (hr : r.Prime) : ∀ (l : List (ℕ × ℕ)), (∀ x ∈ l, x.1.Prime) →
    r ∣ (l.map fun x => x.1 ^ x.2).prod → ∃ x ∈ l, r = x.1
  | [], _, h => by
      simp at h
      exact absurd h hr.one_lt.ne'
  | x :: l, hp, h => by
      simp only [List.map_cons, List.prod_cons] at h
      rcases (Nat.Prime.dvd_mul hr).1 h with h1 | h1
      · have := (Nat.prime_dvd_prime_iff_eq hr (hp x (by simp))).1 (hr.dvd_of_dvd_pow h1)
        exact ⟨x, by simp, this⟩
      · obtain ⟨y, hy, hry⟩ := cover_aux r hr l (fun z hz => hp z (by simp [hz])) h1
        exact ⟨y, by simp [hy], hry⟩

theorem pratt_step (n a : ℕ) (fe : List (ℕ × ℕ)) (hn : 1 < n)
    (hprod : n - 1 = (fe.map fun x => x.1 ^ x.2).prod)
    (hq : ∀ x ∈ fe, x.1.Prime) (hone : powMod a (n - 1) n % n = 1)
    (hne : ∀ x ∈ fe, powMod a ((n - 1) / x.1) n % n ≠ 1) (hbig : n - 1 < 2 ^ 300) :
    n.Prime := by
  have h1 : (a : ZMod n) ^ (n - 1) = 1 := by
    have h := powMod_spec a (n - 1) n hbig
    rw [hone] at h
    have h' : ((a ^ (n - 1) : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) := by
      rw [ZMod.natCast_eq_natCast_iff', ← h, Nat.mod_eq_of_lt hn]
    simpa using h'
  apply lucas_primality n (a : ZMod n) h1
  intro r hr hdvd h
  have hdvd' : r ∣ (fe.map fun x => x.1 ^ x.2).prod := hprod ▸ hdvd
  obtain ⟨x, hx, hrx⟩ := cover_aux r hr fe hq hdvd'
  have hlt : (n - 1) / r < 2 ^ 300 := lt_of_le_of_lt (Nat.div_le_self _ _) hbig
  have h' : ((a ^ ((n - 1) / r) : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) := by simpa using h
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hn] at h'
  have hspec := powMod_spec a ((n - 1) / r) n hlt
  rw [h'] at hspec
  subst hrx
  exact hne x hx hspec


theorem pr0 : Nat.Prime 2 := by norm_num

theorem pr1 : Nat.Prime 3 := by norm_num

theorem pr2 : Nat.Prime 65147 := by norm_num

theorem pr3 : Nat.Prime 353 := by norm_num

theorem pr4 : Nat.Prime 57467 := by norm_num

theorem pr5 : Nat.Prime 132049 := by norm_num

theorem pr6 : Nat.Prime 1923133 := by norm_num

theorem pr7 : Nat.Prime 31 := by norm_num

theorem pr8 : Nat.Prime 107 := by norm_num

theorem pr9 : Nat.Prime 223 := by norm_num

theorem pr10 : Nat.Prime 4153 := by norm_num

theorem pr11 : Nat.Prime 430751 := by norm_num

theorem pr12 : Nat.Prime 31757755568855353 := by
  refine pratt_step 31757755568855353 10 [(2, 3), (3, 1), (31, 1), (107, 1), (223, 1), (4153, 1), (430751, 1)] (by norm_num) (by decide +kernel) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr0
  · exact pr1
  · exact pr7
  · exact pr8
  · exact pr9
  · exact pr10
  · exact pr11

theorem pr13 : Nat.Prime 5 := by norm_num

theorem pr14 : Nat.Prime 75707 := by norm_num

theorem pr15 : Nat.Prime 13 := by norm_num

theorem pr16 : Nat.Prime 2437 := by norm_num

theorem pr17 : Nat.Prime 569003 := by norm_num

theorem pr18 : Nat.Prime 2773320623 := by
  refine pratt_step 2773320623 5 [(2, 1), (2437, 1), (569003, 1)] (by norm_num) (by decide +kernel) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact pr0
  · exact pr16
  · exact pr17

theorem pr19 : Nat.Prime 72106336199 := by
  refine pratt_step 72106336199 7 [(2, 1), (13, 1), (2773320623, 1)] (by norm_num) (by decide +kernel) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact pr0
  · exact pr15
  · exact pr18

theorem pr20 : Nat.Prime 7 := by norm_num

theorem pr21 : Nat.Prime 19 := by norm_num

theorem pr22 : Nat.Prime 47 := by norm_num

theorem pr23 : Nat.Prime 127 := by norm_num

theorem pr24 : Nat.Prime 8574133 := by norm_num

theorem pr25 : Nat.Prime 1919519569386763 := by
  refine pratt_step 1919519569386763 2 [(2, 1), (3, 1), (7, 1), (19, 1), (47, 2), (127, 1), (8574133, 1)] (by norm_num) (by decide +kernel) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr0
  · exact pr1
  · exact pr20
  · exact pr21
  · exact pr22
  · exact pr23
  · exact pr24

theorem pr26 : Nat.Prime 75445702479781427272750846543864801 := by
  refine pratt_step 75445702479781427272750846543864801 7 [(2, 5), (3, 2), (5, 2), (75707, 1), (72106336199, 1), (1919519569386763, 1)] (by norm_num) (by decide +kernel) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr0
  · exact pr1
  · exact pr13
  · exact pr14
  · exact pr19
  · exact pr25

theorem pr27 : Nat.Prime 74058212732561358302231226437062788676166966415465897661863160754340907 := by
  refine pratt_step 74058212732561358302231226437062788676166966415465897661863160754340907 2 [(2, 1), (3, 1), (353, 1), (57467, 1), (132049, 1), (1923133, 1), (31757755568855353, 1), (75445702479781427272750846543864801, 1)] (by norm_num) (by decide +kernel) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr0
  · exact pr1
  · exact pr3
  · exact pr4
  · exact pr5
  · exact pr6
  · exact pr12
  · exact pr26

theorem prime_p_aux : Nat.Prime (2 ^ 255 - 19) := by
  refine pratt_step (2 ^ 255 - 19) 2 [(2, 2), (3, 1), (65147, 1), (74058212732561358302231226437062788676166966415465897661863160754340907, 1)] (by norm_num) (by decide +kernel) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact pr0
  · exact pr1
  · exact pr2
  · exact pr27

end PrattLib

namespace PrattLib

theorem prL0 : Nat.Prime (2) := by norm_num

theorem prL1 : Nat.Prime (3) := by norm_num

theorem prL2 : Nat.Prime (11) := by norm_num

theorem prL3 : Nat.Prime (23) := by norm_num

theorem prL4 : Nat.Prime (14741173) := by norm_num

theorem prL5 : Nat.Prime (58964693) := by
  refine pratt_step (58964693) 2 [(2, 2), (14741173, 1)] (by norm_num) (by decide +kernel) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact prL0
  · exact prL4

theorem prL6 : Nat.Prime (30703) := by norm_num

theorem prL7 : Nat.Prime (82163) := by norm_num

theorem prL8 : Nat.Prime (22111) := by norm_num

theorem prL9 : Nat.Prime (132667) := by
  refine pratt_step (132667) 5 [(2, 1), (3, 1), (22111, 1)] (by norm_num) (by decide +kernel) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact prL0
  · exact prL1
  · exact prL8

theorem prL10 : Nat.Prime (17231) := by norm_num

theorem prL11 : Nat.Prime (137849) := by
  refine pratt_step (137849) 3 [(2, 3), (17231, 1)] (by norm_num) (by decide +kernel) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact prL0
  · exact prL10

theorem prL12 : Nat.Prime (3044861653679985063343) := by
  refine pratt_step (3044861653679985063343) 5 [(2, 1), (3, 1), (11, 1), (30703, 1), (82163, 1), (132667, 1), (137849, 1)] (by norm_num) (by decide +kernel) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prL0
  · exact prL1
  · exact prL2
  · exact prL6
  · exact prL7
  · exact prL9
  · exact prL11

theorem prL13 : Nat.Prime (198211423230930754013084525763697) := by
  refine pratt_step (198211423230930754013084525763697) 5 [(2, 4), (3, 1), (23, 1), (58964693, 1), (3044861653679985063343, 1)] (by norm_num) (by decide +kernel) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact prL0
  · exact prL1
  · exact prL3
  · exact prL5
  · exact prL12

theorem prL14 : Nat.Prime (7) := by norm_num

theorem prL15 : Nat.Prime (269) := by norm_num

theorem prL16 : Nat.Prime (5) := by norm_num

theorem prL17 : Nat.Prime (73) := by norm_num

theorem prL18 : Nat.Prime (307) := by norm_num

theorem prL19 : Nat.Prime (5879) := by norm_num

theorem prL20 : Nat.Prime (292386187) := by
  refine pratt_step (292386187) 2 [(2, 1), (3, 4), (307, 1), (5879, 1)] (by norm_num) (by decide +kernel) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact prL0
  · exact prL1
  · exact prL18
  · exact prL19

theorem prL21 : Nat.Prime (213441916511) := by
  refine pratt_step (213441916511) 13 [(2, 1), (5, 1), (73, 1), (292386187, 1)] (by norm_num) (by decide +kernel) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact prL0
  · exact prL16
  · exact prL17
  · exact prL20

theorem prL22 : Nat.Prime (1361) := by norm_num

theorem prL23 : Nat.Prime (2851) := by norm_num

theorem prL24 : Nat.Prime (41) := by norm_num

theorem prL25 : Nat.Prime (43) := by norm_num

theorem prL26 : Nat.Prime (3797) := by norm_num

theorem prL27 : Nat.Prime (531581) := by
  refine pratt_step (531581) 2 [(2, 2), (5, 1), (7, 1), (3797, 1)] (by norm_num) (by decide +kernel) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact prL0
  · exact prL16
  · exact prL14
  · exact prL26

theorem prL28 : Nat.Prime (2551) := by norm_num

theorem prL29 : Nat.Prime (1224481) := by
  refine pratt_step (1224481) 13 [(2, 5), (3, 1), (5, 1), (2551, 1)] (by norm_num) (by decide +kernel) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact prL0
  · exact prL1
  · exact prL16
  · exact prL28

theorem prL30 : Nat.Prime (1257559732178653) := by
  refine pratt_step (1257559732178653) 2 [(2, 2), (3, 1), (7, 1), (23, 1), (531581, 1), (1224481, 1)] (by norm_num) (by decide +kernel) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prL0
  · exact prL1
  · exact prL14
  · exact prL3
  · exact prL27
  · exact prL29

theorem prL31 : Nat.Prime (4434155615661930479) := by
  refine pratt_step (4434155615661930479) 17 [(2, 1), (41, 1), (43, 1), (1257559732178653, 1)] (by norm_num) (by decide +kernel) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact prL0
  · exact prL24
  · exact prL25
  · exact prL30

theorem prL32 : Nat.Prime (172054593956031949258510691) := by
  refine pratt_step (172054593956031949258510691) 2 [(2, 1), (5, 1), (1361, 1), (2851, 1), (4434155615661930479, 1)] (by norm_num) (by decide +kernel) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact prL0
  · exact prL16
  · exact prL22
  · exact prL23
  · exact prL31

theorem prL33 : Nat.Prime (19757330305831588566944191468367130476339) := by
  refine pratt_step (19757330305831588566944191468367130476339) 2 [(2, 1), (269, 1), (213441916511, 1), (172054593956031949258510691, 1)] (by norm_num) (by decide +kernel) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact prL0
  · exact prL15
  · exact prL21
  · exact prL32

theorem prL34 : Nat.Prime (276602624281642239937218680557139826668747) := by
  refine pratt_step (276602624281642239937218680557139826668747) 2 [(2, 1), (7, 1), (19757330305831588566944191468367130476339, 1)] (by norm_num) (by decide +kernel) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact prL0
  · exact prL14
  · exact prL33

theorem prime_L_aux : Nat.Prime (2 ^ 252 + 27742317777372353535851937790883648493) := by
  refine pratt_step (2 ^ 252 + 27742317777372353535851937790883648493) 2 [(2, 2), (3, 1), (11, 1), (198211423230930754013084525763697, 1), (276602624281642239937218680557139826668747, 1)] (by norm_num) (by decide +kernel) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact prL0
  · exact prL1
  · exact prL2
  · exact prL13
  · exact prL34

end PrattLib

namespace EdAlg

variable {K : Type} [Field K]

/-- If d x1 x2 y1 y2 = ε with ε² = 1 on the curve -x² + y² = 1 + d x² y², i² = -1 and 2 ≠ 0,
then d is a square. -/
theorem e_eq_sign_square (d i : K) (hi : i * i = -1) (h2ne : (2 : K) ≠ 0) (ε : K) (hε : ε * ε = 1)
    (x1 y1 x2 y2 : K)
    (h1 : -x1 ^ 2 + y1 ^ 2 = 1 + d * x1 ^ 2 * y1 ^ 2)
    (h2 : -x2 ^ 2 + y2 ^ 2 = 1 + d * x2 ^ 2 * y2 ^ 2)
    (he : d * x1 * x2 * y1 * y2 = ε) : IsSquare d := by
  have hε0 : ε ≠ 0 := by
    intro h; rw [h] at hε; simp at hε
  have hi0 : i ≠ 0 := by
    intro h; rw [h] at hi; simp at hi
  have hm1 : x1 * y1 ≠ 0 := by
    intro h
    apply hε0
    rw [← he]
    have : d * x1 * x2 * y1 * y2 = d * (x1 * y1) * x2 * y2 := by ring
    rw [this, h]; simp
  have key : ∀ (s : K), s * s = 1 →
      d * (x1 * y1) ^ 2 * (i * x2 + s * y2) ^ 2 = (i * x1 + s * ε * y1) ^ 2 := by
    intro s hs
    have hs' : s ^ 2 = 1 := by simpa [sq] using hs
    have hi' : i ^ 2 = -1 := by simpa [sq] using hi
    have hε' : ε ^ 2 = 1 := by simpa [sq] using hε
    grind
  have fin : ∀ (s : K), s * s = 1 → i * x2 + s * y2 ≠ 0 → IsSquare d := by
    intro s hs hA
    refine ⟨(i * x1 + s * ε * y1) / ((x1 * y1) * (i * x2 + s * y2)), ?_⟩
    have k := key s hs
    have hden : (x1 * y1) * (i * x2 + s * y2) ≠ 0 := mul_ne_zero hm1 hA
    rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hden hden)]
    linear_combination k
  by_cases hA : i * x2 + y2 = 0
  · apply fin (-1) (by simp)
    intro hB
    have hB' : i * x2 + (-1) * y2 = i * x2 - y2 := by ring
    rw [hB'] at hB
    have h2x : (2 : K) * (i * x2) = 0 := by linear_combination hA + hB
    have hix : i * x2 = 0 := by
      rcases mul_eq_zero.1 h2x with h | h
      · exact absurd h h2ne
      · exact h
    have hx2 : x2 = 0 := by
      rcases mul_eq_zero.1 hix with h | h
      · exact absurd h hi0
      · exact h
    have hy2 : y2 = 0 := by
      rw [hix] at hA; simpa using hA
    rw [hx2, hy2] at h2
    simp at h2
  · exact fin 1 (by simp) (by simpa using hA)


/-- the curve -x² + y² = 1 + d x² y² -/
def OnC (d : K) (P : K × K) : Prop := -P.1 ^ 2 + P.2 ^ 2 = 1 + d * P.1 ^ 2 * P.2 ^ 2

/-- affine addition -/
def addK (d : K) (P Q : K × K) : K × K :=
  ((P.1 * Q.2 + Q.1 * P.2) * (1 + d * P.1 * Q.1 * P.2 * Q.2)⁻¹,
   (P.2 * Q.2 + P.1 * Q.1) * (1 - d * P.1 * Q.1 * P.2 * Q.2)⁻¹)

theorem complete (d i : K) (hd : ¬ IsSquare d) (hi : i * i = -1) (h2 : (2 : K) ≠ 0)
    (P Q : K × K) (hP : OnC d P) (hQ : OnC d Q) :
    1 + d * P.1 * Q.1 * P.2 * Q.2 ≠ 0 ∧ 1 - d * P.1 * Q.1 * P.2 * Q.2 ≠ 0 := by
  constructor
  · intro h
    apply hd
    refine e_eq_sign_square d i hi h2 (-1) (by simp) P.1 P.2 Q.1 Q.2 hP hQ ?_
    linear_combination h
  · intro h
    apply hd
    refine e_eq_sign_square d i hi h2 1 (by simp) P.1 P.2 Q.1 Q.2 hP hQ ?_
    linear_combination -h

theorem add_onC (d i : K) (hd : ¬ IsSquare d) (hi : i * i = -1) (h2 : (2 : K) ≠ 0)
    (P Q : K × K) (hP : OnC d P) (hQ : OnC d Q) : OnC d (addK d P Q) := by
  obtain ⟨hp, hm⟩ := complete d i hd hi h2 P Q hP hQ
  obtain ⟨x1, y1⟩ := P
  obtain ⟨x2, y2⟩ := Q
  simp only [OnC, addK] at hP hQ hp hm ⊢
  generalize hA : 1 + d * x1 * x2 * y1 * y2 = A at *
  generalize hB : 1 - d * x1 * x2 * y1 * y2 = B at *
  field_simp
  grind

theorem key_x (d x1 y1 x2 y2 x3 y3 : K)
    (h1 : -x1 ^ 2 + y1 ^ 2 = 1 + d * x1 ^ 2 * y1 ^ 2)
    (h2 : -x2 ^ 2 + y2 ^ 2 = 1 + d * x2 ^ 2 * y2 ^ 2)
    (h3 : -x3 ^ 2 + y3 ^ 2 = 1 + d * x3 ^ 2 * y3 ^ 2) :
    ((x1 * y2 + x2 * y1) * (1 - d * x1 * x2 * y1 * y2) * y3
        + x3 * (y1 * y2 + x1 * x2) * (1 + d * x1 * x2 * y1 * y2)) *
      ((1 + d * x2 * x3 * y2 * y3) * (1 - d * x2 * x3 * y2 * y3)
        + d * x1 * y1 * (x2 * y3 + x3 * y2) * (y2 * y3 + x2 * x3))
    = (x1 * (y2 * y3 + x2 * x3) * (1 + d * x2 * x3 * y2 * y3)
        + (x2 * y3 + x3 * y2) * (1 - d * x2 * x3 * y2 * y3) * y1) *
      ((1 + d * x1 * x2 * y1 * y2) * (1 - d * x1 * x2 * y1 * y2)
        + d * (x1 * y2 + x2 * y1) * (y1 * y2 + x1 * x2) * x3 * y3) := by
  grind

theorem key_y (d x1 y1 x2 y2 x3 y3 : K)
    (h1 : -x1 ^ 2 + y1 ^ 2 = 1 + d * x1 ^ 2 * y1 ^ 2)
    (h2 : -x2 ^ 2 + y2 ^ 2 = 1 + d * x2 ^ 2 * y2 ^ 2)
    (h3 : -x3 ^ 2 + y3 ^ 2 = 1 + d * x3 ^ 2 * y3 ^ 2) :
    ((y1 * y2 + x1 * x2) * (1 + d * x1 * x2 * y1 * y2) * y3
        + (x1 * y2 + x2 * y1) * (1 - d * x1 * x2 * y1 * y2) * x3) *
      ((1 + d * x2 * x3 * y2 * y3) * (1 - d * x2 * x3 * y2 * y3)
        - d * x1 * y1 * (x2 * y3 + x3 * y2) * (y2 * y3 + x2 * x3))
    = (y1 * (y2 * y3 + x2 * x3) * (1 + d * x2 * x3 * y2 * y3)
        + x1 * (x2 * y3 + x3 * y2) * (1 - d * x2 * x3 * y2 * y3)) *
      ((1 + d * x1 * x2 * y1 * y2) * (1 - d * x1 * x2 * y1 * y2)
        - d * (x1 * y2 + x2 * y1) * (y1 * y2 + x1 * x2) * x3 * y3) := by
  grind


theorem addK_comm (d : K) (P Q : K × K) : addK d P Q = addK d Q P := by
  unfold addK
  ext <;> simp only <;> ring

theorem addK_zero (d : K) (P : K × K) : addK d P (0, 1) = P := by
  unfold addK
  ext <;> simp

theorem addK_neg (d i : K) (hd : ¬ IsSquare d) (hi : i * i = -1) (h2 : (2 : K) ≠ 0)
    (P : K × K) (hP : OnC d P) : addK d P (-P.1, P.2) = (0, 1) := by
  have hQ : OnC d (-P.1, P.2) := by
    simp only [OnC] at hP ⊢; simpa using hP
  obtain ⟨hp, hm⟩ := complete d i hd hi h2 P (-P.1, P.2) hP hQ
  unfold addK
  simp only [OnC] at hP
  ext
  · simp only; ring_nf
  · simp only at hm ⊢
    have e : (P.2 * P.2 + P.1 * -P.1) = (1 - d * P.1 * -P.1 * P.2 * P.2) := by
      linear_combination hP
    rw [e]
    exact mul_inv_cancel₀ hm

theorem addK_assoc (d i : K) (hd : ¬ IsSquare d) (hi : i * i = -1) (h2 : (2 : K) ≠ 0)
    (P Q R : K × K) (hP : OnC d P) (hQ : OnC d Q) (hR : OnC d R) :
    addK d (addK d P Q) R = addK d P (addK d Q R) := by
  obtain ⟨x1, y1⟩ := P
  obtain ⟨x2, y2⟩ := Q
  obtain ⟨x3, y3⟩ := R
  have hS := add_onC d i hd hi h2 _ _ hP hQ
  have hT := add_onC d i hd hi h2 _ _ hQ hR
  obtain ⟨a12, b12⟩ := complete d i hd hi h2 _ _ hP hQ
  obtain ⟨a23, b23⟩ := complete d i hd hi h2 _ _ hQ hR
  obtain ⟨cL, dL⟩ := complete d i hd hi h2 _ _ hS hR
  obtain ⟨cR, dR⟩ := complete d i hd hi h2 _ _ hP hT
  have kx := key_x d x1 y1 x2 y2 x3 y3 hP hQ hR
  have ky := key_y d x1 y1 x2 y2 x3 y3 hP hQ hR
  simp only [addK] at a12 b12 a23 b23 cL dL cR dR ⊢
  simp only [OnC] at hP hQ hR
  generalize hA : 1 + d * x1 * x2 * y1 * y2 = A at *
  generalize hB : 1 - d * x1 * x2 * y1 * y2 = B at *
  generalize hA' : 1 + d * x2 * x3 * y2 * y3 = A' at *
  generalize hB' : 1 - d * x2 * x3 * y2 * y3 = B' at *
  generalize hC : 1 + d * ((x1 * y2 + x2 * y1) * A⁻¹) * x3 * ((y1 * y2 + x1 * x2) * B⁻¹) * y3 = C at *
  generalize hD : 1 - d * ((x1 * y2 + x2 * y1) * A⁻¹) * x3 * ((y1 * y2 + x1 * x2) * B⁻¹) * y3 = D at *
  generalize hC' : 1 + d * x1 * ((x2 * y3 + x3 * y2) * A'⁻¹) * y1 * ((y2 * y3 + x2 * x3) * B'⁻¹) = C' at *
  generalize hD' : 1 - d * x1 * ((x2 * y3 + x3 * y2) * A'⁻¹) * y1 * ((y2 * y3 + x2 * x3) * B'⁻¹) = D' at *
  field_simp at hC hD hC' hD'
  ext
  · simp only
    field_simp
    linear_combination (-((x1 * y2 + x2 * y1) * y3 * B + A * x3 * (y2 * y1 + x1 * x2))) * hC'
      + kx + (x1 * (y2 * y3 + x2 * x3) * A' + y1 * B' * (x2 * y3 + y2 * x3)) * hC
  · simp only
    field_simp
    linear_combination (-((y1 * y2 + x1 * x2) * A * y3 + (x1 * y2 + x2 * y1) * B * x3)) * hD'
      + ky + (y1 * (y2 * y3 + x2 * x3) * A' + x1 * (x2 * y3 + y2 * x3) * B') * hD

end EdAlg

namespace JwsEd25519Curve

open JwsEd25519Enc

theorem aux_p_eq : p = 2 ^ 255 - 19 := rfl

theorem aux_p_prime : Nat.Prime p := by
  rw [aux_p_eq]; exact PrattLib.prime_p_aux

instance aux_fact : Fact (Nat.Prime p) := ⟨aux_p_prime⟩

theorem aux_two_ne : (2 : Fp) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : Fp) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  have := Nat.le_of_dvd (by norm_num) h'
  have hp : 2 ^ 254 < p := by unfold p; norm_num
  have : (2:ℕ) < 2 ^ 254 := by norm_num
  omega

theorem aux_sqrtm1 : ∃ i : Fp, i * i = -1 := by
  have : IsSquare (-1 : Fp) := by
    rw [ZMod.exists_sq_eq_neg_one_iff]
    unfold p; norm_num
  obtain ⟨r, hr⟩ := this
  exact ⟨r, hr.symm⟩

theorem aux_c_ne : (121666 : Fp) ≠ 0 := by
  intro h
  have h' : ((121666 : ℕ) : Fp) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  have := Nat.le_of_dvd (by norm_num) h'
  have hp : 2 ^ 254 < p := by unfold p; norm_num
  have : (121666:ℕ) < 2 ^ 254 := by norm_num
  omega

/-- The natural number `(p - 121665) * 121666`, congruent to `-121665 * 121666`. -/
def aux_M : ℕ := (p - 121665) * 121666

theorem aux_M_cast : ((aux_M : ℕ) : Fp) = -121665 * 121666 := by
  unfold aux_M
  have hle : 121665 ≤ p := by unfold p; norm_num
  push_cast [Nat.cast_sub hle]
  rw [ZMod.natCast_self]
  ring

theorem aux_M_pow : ((aux_M : ℕ) : Fp) ^ (p / 2) = -1 := by
  have hbig : p / 2 < 2 ^ 300 := by unfold p; decide +kernel
  have hcalc : PrattLib.powMod aux_M (p / 2) p % p = p - 1 := by
    unfold aux_M p; decide +kernel
  have hs := PrattLib.powMod_spec aux_M (p / 2) p hbig
  rw [hcalc] at hs
  have h' : (((aux_M ^ (p / 2) : ℕ)) : Fp) = ((p - 1 : ℕ) : Fp) := by
    rw [ZMod.natCast_eq_natCast_iff']
    rw [← hs]
    have : 1 < p := aux_p_prime.one_lt
    rw [Nat.mod_eq_of_lt (by omega : p - 1 < p)]
  push_cast at h'
  rw [h']
  have hp1 : 1 ≤ p := aux_p_prime.one_lt.le
  rw [Nat.cast_sub hp1, ZMod.natCast_self]; simp

theorem aux_d_nonsquare : ¬ IsSquare d := by
  rintro ⟨r, hr⟩
  have hc := aux_c_ne
  have hM : ((aux_M : ℕ) : Fp) = (r * 121666) * (r * 121666) := by
    rw [aux_M_cast]
    have : d * 121666 ^ 2 = -121665 * 121666 := by
      unfold d; field_simp
    rw [← this, hr]; ring
  have hne : ((aux_M : ℕ) : Fp) ≠ 0 := by
    intro h0
    have := aux_M_pow
    rw [h0, zero_pow (by unfold p; norm_num)] at this
    simp at this
  have hsq : IsSquare ((aux_M : ℕ) : Fp) := ⟨r * 121666, hM⟩
  have := (ZMod.euler_criterion p hne).1 hsq
  rw [aux_M_pow] at this
  have h2 := aux_two_ne
  have : (2 : Fp) = 0 := by linear_combination -this
  exact h2 this

theorem aux_main_p_prime : Nat.Prime p := aux_p_prime

theorem aux_main_d_nonsquare : ¬ IsSquare d := aux_d_nonsquare

theorem aux_main_neg_one_square : ∃ i : Fp, i * i = -1 := aux_sqrtm1

end JwsEd25519Curve

namespace JwsEd25519Curve

open JwsEd25519Enc

theorem aux_main_add_complete (P Q : Fp × Fp) (hP : OnCurve P) (hQ : OnCurve Q) :
    1 + d * P.1 * Q.1 * P.2 * Q.2 ≠ 0 ∧ 1 - d * P.1 * Q.1 * P.2 * Q.2 ≠ 0 := by
  obtain ⟨i, hi⟩ := aux_sqrtm1
  exact EdAlg.complete d i aux_d_nonsquare hi aux_two_ne P Q hP hQ

theorem aux_main_add_onCurve (P Q : Fp × Fp) (hP : OnCurve P) (hQ : OnCurve Q) :
    OnCurve (add P Q) := by
  obtain ⟨i, hi⟩ := aux_sqrtm1
  exact EdAlg.add_onC d i aux_d_nonsquare hi aux_two_ne P Q hP hQ

theorem aux_main_zero_onCurve : OnCurve zero := by
  unfold OnCurve zero; simp

theorem aux_main_neg_onCurve (P : Fp × Fp) (hP : OnCurve P) : OnCurve (neg P) := by
  unfold OnCurve neg at *; simpa using hP

theorem aux_main_add_comm (P Q : Fp × Fp) : add P Q = add Q P :=
  EdAlg.addK_comm d P Q

theorem aux_main_add_zero (P : Fp × Fp) : add P zero = P :=
  EdAlg.addK_zero d P

theorem aux_main_add_neg (P : Fp × Fp) (hP : OnCurve P) : add P (neg P) = zero := by
  obtain ⟨i, hi⟩ := aux_sqrtm1
  exact EdAlg.addK_neg d i aux_d_nonsquare hi aux_two_ne P hP

theorem aux_main_add_assoc (P Q R : Fp × Fp) (hP : OnCurve P) (hQ : OnCurve Q)
    (hR : OnCurve R) : add (add P Q) R = add P (add Q R) := by
  obtain ⟨i, hi⟩ := aux_sqrtm1
  exact EdAlg.addK_assoc d i aux_d_nonsquare hi aux_two_ne P Q R hP hQ hR

theorem aux_main_B_onCurve : OnCurve B := by
  have hc := aux_c_ne
  have hd : d * 121666 = -121665 := by unfold d; field_simp
  have key : 121666 * (-(15112221349535400772501151409588531511454012693041857206046113283949847762202 : Fp) ^ 2
      + (46316835694926478169428394003475163141307993866256225615783033603165251855960 : Fp) ^ 2)
      = 121666 + (-121665) * (15112221349535400772501151409588531511454012693041857206046113283949847762202 : Fp) ^ 2
        * (46316835694926478169428394003475163141307993866256225615783033603165251855960 : Fp) ^ 2 := by
    decide +kernel
  unfold OnCurve B
  simp only
  apply mul_left_cancel₀ hc
  rw [key, ← hd]; ring

end JwsEd25519Curve

namespace JwsEd25519Verify

open JwsEd25519Enc JwsEd25519Curve

theorem aux_main_L_prime : Nat.Prime L := by
  have := PrattLib.prime_L_aux
  unfold L; exact this

end JwsEd25519Verify

namespace JwsEd25519Verify

open JwsEd25519Enc JwsEd25519Curve

abbrev aux_G : Type := {P : Fp × Fp // OnCurve P}

instance aux_commGroup : CommGroup aux_G where
  mul P Q := ⟨add P.1 Q.1, aux_main_add_onCurve _ _ P.2 Q.2⟩
  one := ⟨zero, aux_main_zero_onCurve⟩
  inv P := ⟨neg P.1, aux_main_neg_onCurve _ P.2⟩
  mul_assoc P Q R := Subtype.ext (aux_main_add_assoc _ _ _ P.2 Q.2 R.2)
  one_mul P := Subtype.ext (by
    show add zero P.1 = P.1
    rw [aux_main_add_comm]; exact aux_main_add_zero _)
  mul_one P := Subtype.ext (aux_main_add_zero _)
  inv_mul_cancel P := Subtype.ext (by
    show add (neg P.1) P.1 = zero
    rw [aux_main_add_comm]; exact aux_main_add_neg _ P.2)
  mul_comm P Q := Subtype.ext (aux_main_add_comm _ _)

theorem aux_smul_G (g : aux_G) : ∀ n : ℕ, smul n g.1 = (g ^ n).1
  | 0 => by rw [pow_zero]; rfl
  | n + 1 => by
      rw [pow_succ']
      show add g.1 (smul n g.1) = add g.1 (g ^ n).1
      rw [aux_smul_G g n]

theorem aux_main_smul_onCurve (n : ℕ) (P : Fp × Fp) (hP : OnCurve P) : OnCurve (smul n P) := by
  have := (( (⟨P, hP⟩ : aux_G)) ^ n).2
  rwa [← aux_smul_G ⟨P, hP⟩ n] at this

theorem aux_main_smul_add (m n : ℕ) (P : Fp × Fp) (hP : OnCurve P) :
    smul (m + n) P = add (smul m P) (smul n P) := by
  have h1 := aux_smul_G ⟨P, hP⟩ (m + n)
  have h2 := aux_smul_G ⟨P, hP⟩ m
  have h3 := aux_smul_G ⟨P, hP⟩ n
  simp only at h1 h2 h3
  rw [h1, h2, h3, pow_add]; rfl

theorem aux_main_smul_mul (m n : ℕ) (P : Fp × Fp) (hP : OnCurve P) :
    smul (m * n) P = smul m (smul n P) := by
  have e1 := aux_smul_G ⟨P, hP⟩ (m * n)
  have e3 := aux_smul_G ⟨P, hP⟩ n
  have e2 := aux_smul_G ((⟨P, hP⟩ : aux_G) ^ n) m
  show smul (m * n) (⟨P, hP⟩ : aux_G).1 = smul m (smul n (⟨P, hP⟩ : aux_G).1)
  rw [e1, e3, e2, pow_mul']

theorem aux_main_smul_add_point (n : ℕ) (P Q : Fp × Fp) (hP : OnCurve P) (hQ : OnCurve Q) :
    smul n (add P Q) = add (smul n P) (smul n Q) := by
  have e1 := aux_smul_G ((⟨P, hP⟩ : aux_G) * ⟨Q, hQ⟩) n
  have e2 := aux_smul_G ⟨P, hP⟩ n
  have e3 := aux_smul_G ⟨Q, hQ⟩ n
  show smul n ((⟨P, hP⟩ * ⟨Q, hQ⟩ : aux_G).1) = add (smul n (⟨P, hP⟩ : aux_G).1) (smul n (⟨Q, hQ⟩ : aux_G).1)
  rw [e1, e2, e3, mul_pow]
  rfl

end JwsEd25519Verify

namespace JwsEd25519Verify

open JwsEd25519Enc JwsEd25519Curve

/-- Double-and-add with a fuel bound, evaluated by the kernel. -/
def aux_fast : ℕ → ℕ → Fp × Fp → Fp × Fp → Fp × Fp
  | 0, _, _, acc => acc
  | f + 1, n, P, acc =>
      if n = 0 then acc else aux_fast f (n / 2) (add P P) (if n % 2 = 1 then add acc P else acc)

theorem aux_fast_spec : ∀ (f n : ℕ) (g acc : aux_G), n < 2 ^ f →
    aux_fast f n g.1 acc.1 = (acc * g ^ n).1
  | 0, n, g, acc, h => by
      have : n = 0 := by simpa using h
      subst this; simp [aux_fast]
  | f + 1, n, g, acc, h => by
      unfold aux_fast
      by_cases hn : n = 0
      · subst hn; simp
      · rw [if_neg hn]
        have hlt : n / 2 < 2 ^ f := by
          have : n < 2 * 2 ^ f := by rw [pow_succ] at h; omega
          omega
        have hg : (add g.1 g.1) = (g * g).1 := rfl
        have hgn : g ^ n = (g * g) ^ (n / 2) * g ^ (n % 2) := by
          conv_lhs => rw [← Nat.div_add_mod n 2, pow_add, pow_mul, pow_two]
        by_cases h2 : n % 2 = 1
        · rw [if_pos h2]
          have hacc : add acc.1 g.1 = (acc * g).1 := rfl
          rw [hg, hacc, aux_fast_spec f (n / 2) (g * g) (acc * g) hlt, hgn, h2, pow_one]
          rw [mul_assoc, mul_comm g]
        · rw [if_neg h2, hg, aux_fast_spec f (n / 2) (g * g) acc hlt, hgn]
          have : n % 2 = 0 := by omega
          rw [this, pow_zero, mul_one]

theorem aux_B_G_pow (n : ℕ) : smul n B = ((⟨B, aux_main_B_onCurve⟩ : aux_G) ^ n).1 :=
  aux_smul_G ⟨B, aux_main_B_onCurve⟩ n

theorem aux_L_lt_300 : L < 2 ^ 300 := by unfold L; decide +kernel

theorem aux_kernel_L : aux_fast 300 L B zero = zero := by
  unfold L B; decide +kernel

theorem aux_main_smul_L_B : smul L B = zero := by
  have h := aux_fast_spec 300 L ⟨B, aux_main_B_onCurve⟩ 1 aux_L_lt_300
  have e : (1 : aux_G).1 = zero := rfl
  rw [e] at h
  rw [aux_B_G_pow]
  have h2 : aux_fast 300 L B zero = zero := aux_kernel_L
  have : ((1 : aux_G) * (⟨B, aux_main_B_onCurve⟩ : aux_G) ^ L).1 = zero := by
    rw [← h]; exact h2
  rw [one_mul] at this
  exact this

end JwsEd25519Verify

namespace JwsEd25519Verify

open JwsEd25519Enc JwsEd25519Curve

theorem aux_gB_pow_L : (⟨B, aux_main_B_onCurve⟩ : aux_G) ^ L = 1 := by
  apply Subtype.ext
  rw [← aux_B_G_pow]
  exact aux_main_smul_L_B


theorem aux_gB_ne_one : (⟨B, aux_main_B_onCurve⟩ : aux_G) ≠ 1 := by
  intro h
  have h' : B = zero := congrArg Subtype.val h
  revert h'
  unfold B zero; decide +kernel

theorem aux_orderOf_gB : orderOf (⟨B, aux_main_B_onCurve⟩ : aux_G) = L := by
  have hd : orderOf (⟨B, aux_main_B_onCurve⟩ : aux_G) ∣ L := orderOf_dvd_of_pow_eq_one aux_gB_pow_L
  rcases aux_main_L_prime.eq_one_or_self_of_dvd _ hd with h | h
  · exact absurd (orderOf_eq_one_iff.1 h) aux_gB_ne_one
  · exact h

theorem aux_main_smul_B_eq_zero_iff (n : ℕ) : smul n B = zero ↔ L ∣ n := by
  rw [aux_B_G_pow, ← aux_orderOf_gB, orderOf_dvd_iff_pow_eq_one]
  constructor
  · intro h; exact Subtype.ext h
  · intro h; exact congrArg Subtype.val h

theorem aux_key (r s k : ℕ) :
    (⟨B, aux_main_B_onCurve⟩ : aux_G) ^ ((r + k * s) % L)
      = (⟨B, aux_main_B_onCurve⟩ : aux_G) ^ r * ((⟨B, aux_main_B_onCurve⟩ : aux_G) ^ s) ^ k := by
  set g : aux_G := ⟨B, aux_main_B_onCurve⟩ with hg
  have h1 : g ^ ((r + k * s) % L) = g ^ (r + k * s) := by
    conv_rhs => rw [← Nat.div_add_mod (r + k * s) L, pow_add, pow_mul, aux_gB_pow_L, one_pow, one_mul]
  rw [h1, pow_add, mul_comm k s, pow_mul]

end JwsEd25519Verify

open JwsEd25519Verify JwsEd25519Curve JwsEd25519Enc

theorem solution (n : ℕ) :
    smul n B = zero ↔ L ∣ n :=
  JwsEd25519Verify.aux_main_smul_B_eq_zero_iff n
