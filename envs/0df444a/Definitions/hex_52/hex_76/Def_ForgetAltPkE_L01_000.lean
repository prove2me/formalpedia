-- Prove2me | Definitions.hex_52.hex_76.Def_ForgetAltPkE_L01_000
-- name    : ForgetAltPkE_L01_000
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T10:59:17.497894+00:00
-- url     : https://prove2.me/theorems/5276ae7a-770c-4ba0-8cf5-2813729734f8
-- title:
--   Forgetting Alternation packaged proof, part 01_000
-- statement:
--   Packaged Lean module bundle of the verified reduction from shortest augmenting paths to double paths (Izumi–Kitamura–Yamaguchi, *Forgetting Alternation and Blossoms*, Theorem 1.1): Light-language programs, their specifications and correctness proofs, the word-RAM emulator, and the glue to the word RAM `EndStatement`. This bundle is part `ForgetAltPkE_L01_000` of a dependency-ordered chain; it contains only definitions and proved lemmas (no `sorry`).
-- source:
--   Izumi–Kitamura–Yamaguchi, Forgetting Alternation and Blossoms, STOC 2027 submission #1676, Theorem 1.1 (pp. 3–4) and Section 3

import Definitions.hex_3d.hex_43.Def_ForgetAltPkA_L01_000
set_option autoImplicit false
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace ForgetAlt.FA.EMU
open EndStatement ThreeSumApsp.WordRam
def upd {W : ℕ} (m : ℤ → BitVec W) (i : ℤ) (v : BitVec W) : ℤ → BitVec W :=
  fun x => if x = i then v else m x
theorem upd_apply {W : ℕ} (m : ℤ → BitVec W) (i : ℤ) (v : BitVec W) (x : ℤ) :
    upd m i v x = if x = i then v else m x := rfl
@[simp] theorem upd_same {W : ℕ} (m : ℤ → BitVec W) (i : ℤ) (v : BitVec W) : upd m i v i = v := by
  simp [upd]
theorem upd_ne {W : ℕ} (m : ℤ → BitVec W) {i x : ℤ} (v : BitVec W) (h : x ≠ i) :
    upd m i v x = m x := by simp [upd, h]
def eff1 {W : ℕ} : Instr → (ℤ → BitVec W) → (ℤ → BitVec W)
  | .one i, m => upd m i 1
  | .add i j k, m => upd m i (m j + m k)
  | .sub i j k, m => upd m i (m j - m k)
  | .mul i j k, m => upd m i (m j * m k)
  | .load i j, m => upd m i (m (m j).toInt)
  | .store i j, m => upd m (m i).toInt (m j)
  | _, m => m
def eff {W : ℕ} : List Instr → (ℤ → BitVec W) → (ℤ → BitVec W)
  | [], m => m
  | x :: l, m => eff l (eff1 x m)
def isStraight : Instr → Bool
  | .one _ | .add _ _ _ | .sub _ _ _ | .mul _ _ _ | .load _ _ | .store _ _ => true
  | _ => false
variable {W : ℕ} {code : List Instr}
theorem steps_trans {n k : ℕ} {c c₁ c₂ : Cfg W} (h₁ : Steps code n c c₁) (h₂ : Steps code k c₁ c₂) :
    Steps code (n + k) c c₂ := by
  induction n generalizing c with
  | zero =>
    have : c = c₁ := h₁
    subst this; simpa using h₂
  | succ n ih =>
    obtain ⟨c', hs, hr⟩ := h₁
    rw [show n + 1 + k = (n + k) + 1 by omega]
    exact ⟨c', hs, ih hr⟩
theorem steps_zero (c : Cfg W) : Steps code 0 c c := rfl
theorem codeAt_getD {p : ℕ} {x : Instr} {r : List Instr} (h : CodeAt code p (x :: r)) :
    code.getD p .reject = x := by
  obtain ⟨t, ht⟩ := h
  have h1 : (code.drop p)[0]? = some x := by rw [← ht]; simp
  rw [List.getElem?_drop, Nat.add_zero] at h1
  simp [List.getD_eq_getElem?_getD, h1]
theorem codeAt_append {p : ℕ} {l₁ l₂ : List Instr} (h : CodeAt code p (l₁ ++ l₂)) :
    CodeAt code p l₁ ∧ CodeAt code (p + l₁.length) l₂ := by
  obtain ⟨t, ht⟩ := h
  refine ⟨⟨l₂ ++ t, by rw [← ht]; simp⟩, ⟨t, ?_⟩⟩
  rw [← List.drop_drop, ← ht]; simp
theorem codeAt_left {p : ℕ} {l₁ l₂ : List Instr} (h : CodeAt code p (l₁ ++ l₂)) :
    CodeAt code p l₁ := (codeAt_append h).1
theorem codeAt_right {p : ℕ} {l₁ l₂ : List Instr} (h : CodeAt code p (l₁ ++ l₂)) :
    CodeAt code (p + l₁.length) l₂ := (codeAt_append h).2
theorem codeAt_cons {p : ℕ} {x : Instr} {r : List Instr} (h : CodeAt code p (x :: r)) :
    CodeAt code (p + 1) r := codeAt_right (l₁ := [x]) h
theorem codeAt_right' {p q : ℕ} {l₁ l₂ : List Instr} (h : CodeAt code p (l₁ ++ l₂))
    (hq : q = p + l₁.length) : CodeAt code q l₂ := hq ▸ codeAt_right h
theorem step_straight {p : ℕ} {x : Instr} {r : List Instr} (h : CodeAt code p (x :: r))
    (hx : isStraight x = true) (m : ℤ → BitVec W) :
    step code ⟨p, m⟩ = .inl ⟨p + 1, eff1 x m⟩ := by
  unfold step; rw [codeAt_getD h]
  cases x <;> simp [isStraight] at hx <;> rfl
theorem steps_list {p : ℕ} (l : List Instr) (h : CodeAt code p l) (hs : l.all isStraight = true)
    (m : ℤ → BitVec W) : Steps code l.length ⟨p, m⟩ ⟨p + l.length, eff l m⟩ := by
  induction l generalizing p m with
  | nil => rfl
  | cons x l ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hs
    have h1 := step_straight h hs.1 m
    have h2 := ih (codeAt_cons h) hs.2 (eff1 x m)
    rw [show p + 1 + l.length = p + (x :: l).length by simp; omega] at h2
    exact ⟨_, h1, h2⟩
theorem steps_bltz {p l : ℕ} {i : ℤ} {r : List Instr} (h : CodeAt code p (.bltz i l :: r))
    (m : ℤ → BitVec W) :
    Steps code 1 ⟨p, m⟩ ⟨if (m i).toInt < 0 then l else p + 1, m⟩ := by
  refine ⟨_, ?_, rfl⟩
  unfold step; rw [codeAt_getD h]
theorem steps_bltz_t {p l : ℕ} {i : ℤ} {r : List Instr} (h : CodeAt code p (.bltz i l :: r))
    (m : ℤ → BitVec W) (hi : (m i).toInt < 0) : Steps code 1 ⟨p, m⟩ ⟨l, m⟩ := by
  have := steps_bltz h m; rwa [if_pos hi] at this
theorem steps_bltz_f {p l : ℕ} {i : ℤ} {r : List Instr} (h : CodeAt code p (.bltz i l :: r))
    (m : ℤ → BitVec W) (hi : 0 ≤ (m i).toInt) : Steps code 1 ⟨p, m⟩ ⟨p + 1, m⟩ := by
  have := steps_bltz h m; rwa [if_neg (by omega)] at this
theorem step_accept' {p : ℕ} {r : List Instr} (h : CodeAt code p (.accept :: r)) (m : ℤ → BitVec W) :
    step code ⟨p, m⟩ = .inr true := by
  unfold step; rw [codeAt_getD h]
theorem exec_succ_of_step {c c₁ : Cfg W} (h : step code c = .inl c₁) (t : ℕ) :
    exec code (t + 1) c.pc c.mem = exec code t c₁.pc c₁.mem := by
  obtain ⟨pc, m⟩ := c
  unfold step at h
  simp only at h
  conv_lhs => unfold exec
  cases hg : code.getD pc .reject <;> rw [hg] at h <;> simp at h <;> subst h <;> rfl
theorem exec_of_steps' {n : ℕ} {c c' : Cfg W} {v : Bool} (h : Steps code n c c')
    (hv : step code c' = .inr v) : exec code (n + 1) c.pc c.mem = some (v, c'.mem) := by
  induction n generalizing c with
  | zero =>
    have : c = c' := h
    subst this
    obtain ⟨pc, m⟩ := c
    unfold step at hv; simp only at hv
    conv_lhs => unfold exec
    cases hg : code.getD pc .reject <;> rw [hg] at hv <;> simp at hv <;> subst hv <;> rfl
  | succ n ih =>
    obtain ⟨c₁, hs, hr⟩ := h
    rw [exec_succ_of_step hs]; exact ih hr
def Reach (code : List Instr) (T : ℕ) (p : ℕ) (m : ℤ → BitVec W) (q : ℕ)
    (Q : (ℤ → BitVec W) → Prop) : Prop :=
  ∃ t ≤ T, ∃ m', Steps code t ⟨p, m⟩ ⟨q, m'⟩ ∧ Q m'
theorem reach_of_steps {T t p q : ℕ} {m m' : ℤ → BitVec W} {Q : (ℤ → BitVec W) → Prop}
    (h : Steps code t ⟨p, m⟩ ⟨q, m'⟩) (ht : t ≤ T) (hq : Q m') : Reach code T p m q Q :=
  ⟨t, ht, m', h, hq⟩
theorem reach_seq {t T p p₁ q : ℕ} {m m₁ : ℤ → BitVec W} {Q : (ℤ → BitVec W) → Prop}
    (h : Steps code t ⟨p, m⟩ ⟨p₁, m₁⟩) (h2 : Reach code T p₁ m₁ q Q) :
    Reach code (t + T) p m q Q := by
  obtain ⟨t', ht', m', hs, hq⟩ := h2
  exact ⟨t + t', by omega, m', steps_trans h hs, hq⟩
theorem reach_bind {T₁ T₂ p p₁ q : ℕ} {m : ℤ → BitVec W} {R Q : (ℤ → BitVec W) → Prop}
    (h : Reach code T₁ p m p₁ R) (h2 : ∀ m₁, R m₁ → Reach code T₂ p₁ m₁ q Q) :
    Reach code (T₁ + T₂) p m q Q := by
  obtain ⟨t, ht, m₁, hs, hr⟩ := h
  obtain ⟨t', ht', m', hs', hq⟩ := h2 m₁ hr
  exact ⟨t + t', by omega, m', steps_trans hs hs', hq⟩
theorem reach_mono {T T' p q : ℕ} {m : ℤ → BitVec W} {Q Q' : (ℤ → BitVec W) → Prop}
    (h : Reach code T p m q Q) (hT : T ≤ T') (hQ : ∀ m', Q m' → Q' m') : Reach code T' p m q Q' := by
  obtain ⟨t, ht, m', hs, hq⟩ := h
  exact ⟨t, by omega, m', hs, hQ m' hq⟩
theorem reach_refl {T p : ℕ} {m : ℤ → BitVec W} {Q : (ℤ → BitVec W) → Prop} (hq : Q m) :
    Reach code T p m p Q := ⟨0, Nat.zero_le _, m, rfl, hq⟩
theorem reach_pos {T p q q' : ℕ} {m : ℤ → BitVec W} {Q : (ℤ → BitVec W) → Prop}
    (h : Reach code T p m q Q) (hq : q = q') : Reach code T p m q' Q := hq ▸ h
theorem loop_rule {Inv : ℕ → (ℤ → BitVec W) → Prop} {Q : (ℤ → BitVec W) → Prop} {p q N c c' : ℕ}
    (hstep : ∀ i < N, ∀ m, Inv i m → Reach code c p m p (Inv (i + 1)))
    (hexit : ∀ m, Inv N m → Reach code c' p m q Q) :
    ∀ m, Inv 0 m → Reach code (N * c + c') p m q Q := by
  have key : ∀ j ≤ N, ∀ m, Inv (N - j) m → Reach code (j * c + c') p m q Q := by
    intro j
    induction j with
    | zero => intro _ m hm; simpa using hexit m hm
    | succ j ih =>
      intro hj m hm
      have h1 := hstep (N - (j + 1)) (by omega) m hm
      rw [show N - (j + 1) + 1 = N - j by omega] at h1
      have := reach_bind h1 (fun m₁ h => ih (by omega) m₁ h)
      exact reach_mono this (by rw [Nat.succ_mul]; omega) (fun _ h => h)
  intro m hm
  simpa using key N le_rfl m (by simpa using hm)
theorem wd_add (a b : ℤ) : wd W a + wd W b = wd W (a + b) := (BitVec.ofInt_add a b).symm
theorem wd_mul (a b : ℤ) : wd W a * wd W b = wd W (a * b) := (BitVec.ofInt_mul a b).symm
theorem wd_neg (a : ℤ) : -wd W a = wd W (-a) := BitVec.ofInt_neg.symm
theorem wd_sub (a b : ℤ) : wd W a - wd W b = wd W (a - b) := by
  rw [BitVec.sub_eq_add_neg, wd_neg, wd_add, sub_eq_add_neg]
theorem wd_one : (1 : BitVec W) = wd W 1 := by
  simp [wd]
theorem wd_zero : (0 : BitVec W) = wd W 0 := by
  simp [wd]
theorem wd_toInt (x : BitVec W) : wd W x.toInt = x := BitVec.ofInt_toInt
theorem toInt_wd' {v : ℤ} (hW : 0 < W) (h1 : -(2 : ℤ) ^ (W - 1) ≤ v) (h2 : v < 2 ^ (W - 1)) :
    (wd W v).toInt = v := BitVec.toInt_ofInt_eq_self hW h1 h2
theorem wd_eq_of_dvd {a b : ℤ} (h : (2 : ℤ) ^ W ∣ a - b) : wd W a = wd W b := by
  apply BitVec.eq_of_toInt_eq
  simp only [wd, BitVec.toInt_ofInt]
  rw [Int.bmod_eq_bmod_iff_bmod_sub_eq_zero]
  obtain ⟨c, hc⟩ := h
  rw [hc]
  have : ((2 ^ W : ℕ) : ℤ) = (2 : ℤ) ^ W := by push_cast; rfl
  rw [← this, Int.mul_comm]
  exact Int.mul_bmod_left c (2 ^ W)
theorem dvd_of_wd_eq {a b : ℤ} (h : wd W a = wd W b) : (2 : ℤ) ^ W ∣ a - b := by
  have h2 := congrArg BitVec.toInt h
  simp only [wd, BitVec.toInt_ofInt] at h2
  rw [Int.bmod_eq_bmod_iff_bmod_sub_eq_zero] at h2
  have := Int.emod_emod_of_dvd (a - b) (dvd_refl ((2 ^ W : ℕ) : ℤ))
  have h3 : (a - b) % ((2 ^ W : ℕ) : ℤ) = 0 := by
    rw [← Int.bmod_emod, h2]; simp
  have : ((2 ^ W : ℕ) : ℤ) = (2 : ℤ) ^ W := by push_cast; rfl
  rw [this] at h3
  exact Int.dvd_of_emod_eq_zero h3
theorem toInt_dvd_sub (x : BitVec W) (z : ℤ) (h : x = wd W z) : (2 : ℤ) ^ W ∣ x.toInt - z := by
  apply dvd_of_wd_eq; rw [wd_toInt, h]
end ForgetAlt.FA.EMU
end
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace ForgetAlt.FA.EMU
open EndStatement
def segS (E0 : ℕ) : List Instr :=
  [.one (-3), .sub (-3) 8 (-3), .bltz (-3) (E0 + 4), .accept]
def segP1 : List Instr :=
  [.one 64, .sub 66 66 66, .sub 66 66 64,
   .one 67, .add 67 67 67, .add 67 67 67, .add 67 67 67, .add 67 67 67, .add 67 67 67,
   .add 68 67 67,
   .add 69 2 3, .add 69 69 64, .add 69 69 64,
   .mul 70 69 69, .mul 70 70 69] ++ List.replicate 42 (.add 70 70 70) ++ [.one 65]
def segKL (p : ℕ) : List Instr :=
  [.sub 71 70 65, .bltz 71 (p + 4), .add 65 65 65, .bltz 66 p]
def segP2 : List Instr :=
  [.sub 0 0 0, .sub 1 1 1, .sub 72 72 72, .add 73 4 67, .sub 74 74 74]
def segLL (p : ℕ) : List Instr :=
  [.sub 71 9 72, .sub 71 71 64, .bltz 71 (p + 12),
   .load 75 73, .mul 76 75 65, .store 74 76, .add 76 74 64, .store 76 75,
   .add 73 73 68, .add 74 74 65, .add 72 72 64, .bltz 66 p]
def addr (c : ℤ) : List Instr :=
  [.sub 77 77 77] ++ List.replicate c.natAbs (if 0 ≤ c then .add 77 77 65 else .sub 77 77 65) ++
    [.add 78 77 64]
def fetch (c a b : ℤ) : List Instr := addr c ++ [.load a 77, .load b 78]
def put (c a b : ℤ) : List Instr := addr c ++ [.store 77 a, .store 78 b]
def body (tgt : ℕ → ℕ) (halt : ℕ) : Instr → List Instr
  | .one i => put i 65 64
  | .add i j k => fetch j 79 80 ++ fetch k 81 82 ++ [.add 79 79 81, .add 80 80 82] ++ put i 79 80
  | .sub i j k => fetch j 79 80 ++ fetch k 81 82 ++ [.sub 79 79 81, .sub 80 80 82] ++ put i 79 80
  | .mul i j k => fetch j 79 80 ++ fetch k 81 82 ++ [.mul 79 79 82, .mul 80 80 82] ++ put i 79 80
  | .load i j => fetch j 79 80 ++ [.add 80 79 64, .load 81 79, .load 82 80] ++ put i 81 82
  | .store i j => fetch i 79 80 ++ [.add 80 79 64] ++ fetch j 81 82 ++ [.store 79 81, .store 80 82]
  | .bltz i l => fetch i 79 80 ++ [.bltz 79 (tgt l)]
  | .accept => [.bltz 66 halt]
  | .reject => [.bltz 66 halt]
def bodyLen : Instr → ℕ
  | .one i => (put i 65 64).length
  | .add i j k => (fetch j 79 80).length + (fetch k 81 82).length + 2 + (put i 79 80).length
  | .sub i j k => (fetch j 79 80).length + (fetch k 81 82).length + 2 + (put i 79 80).length
  | .mul i j k => (fetch j 79 80).length + (fetch k 81 82).length + 2 + (put i 79 80).length
  | .load i j => (fetch j 79 80).length + 3 + (put i 81 82).length
  | .store i j => (fetch i 79 80).length + 1 + (fetch j 81 82).length + 2
  | .bltz i _ => (fetch i 79 80).length + 1
  | .accept => 1
  | .reject => 1
def blkL (A : List Instr) : ℕ := (A.map bodyLen).foldr max 1
def padTo (L : ℕ) (l : List Instr) : List Instr := l ++ List.replicate (L - l.length) (.one 83)
def bs0 (E0 : ℕ) : ℕ := E0 + 83
def tgtOf (A : List Instr) (E0 : ℕ) (l : ℕ) : ℕ := bs0 E0 + min l A.length * blkL A
def haltOf (A : List Instr) (E0 : ℕ) : ℕ := bs0 E0 + A.length * blkL A
def blocks (A : List Instr) (E0 : ℕ) : List Instr :=
  (A.map (fun ins => padTo (blkL A) (body (tgtOf A E0) (haltOf A E0) ins))).flatten
def segD1 : List Instr :=
  [.sub 84 84 84, .add 84 84 65, .sub 85 85 85, .add 85 85 64, .sub 72 72 72]
def segHL (p : ℕ) : List Instr :=
  [.sub 71 11 72, .sub 71 71 64, .bltz 71 (p + 7), .add 84 84 84, .add 85 85 85, .add 72 72 64,
   .bltz 66 p]
def segD2 : List Instr :=
  [.mul 73 9 65, .add 86 4 67, .add 86 86 64, .sub 87 87 87]
def segOL (p : ℕ) : List Instr :=
  [.sub 71 10 87, .sub 71 71 64, .bltz 71 (p + 29),
   .load 88 73, .bltz 88 (p + 7), .sub 71 88 84, .bltz 71 (p + 9),
   .store 86 85, .bltz 66 (p + 25),
   .sub 89 89 89, .add 89 89 88, .sub 90 90 90, .sub 91 91 91,
   .sub 71 11 91, .sub 71 71 64, .bltz 71 (p + 24),
   .add 89 89 89, .add 90 90 90, .sub 71 89 84, .bltz 71 (p + 22),
   .sub 89 89 84, .add 90 90 64,
   .add 91 91 64, .bltz 66 (p + 13),
   .store 86 90,
   .add 73 73 65, .add 86 86 68, .add 87 87 64, .bltz 66 p]
def zeroScr : List Instr := (List.range 64).map (fun i => .sub ((i : ℤ) + 64) ((i : ℤ) + 64) ((i : ℤ) + 64))
def segFIN : List Instr :=
  [.sub 0 0 0, .sub 1 1 1] ++ zeroScr ++
    [.sub (-3) (-3) (-3), .one (-4), .sub (-3) (-3) (-4), .one (-1), .bltz (-3) 0]
def emu (A : List Instr) (E0 : ℕ) : List Instr :=
  segS E0 ++ segP1 ++ segKL (E0 + 62) ++ segP2 ++ segLL (E0 + 71) ++ blocks A E0 ++
    segD1 ++ segHL (haltOf A E0 + 5) ++ segD2 ++ segOL (haltOf A E0 + 16) ++ segFIN
theorem segP1_length : segP1.length = 58 := rfl
end ForgetAlt.FA.EMU
end
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace ForgetAlt.FA.EMU
open EndStatement ThreeSumApsp.WordRam
theorem eff_append {W : ℕ} (l₁ l₂ : List Instr) (m : ℤ → BitVec W) :
    eff (l₁ ++ l₂) m = eff l₂ (eff l₁ m) := by
  induction l₁ generalizing m with
  | nil => rfl
  | cons x l ih => exact ih _
theorem upd_upd {W : ℕ} (m : ℤ → BitVec W) (i : ℤ) (v w : BitVec W) :
    upd (upd m i v) i w = upd m i w := by
  funext x; simp only [upd]; split_ifs <;> rfl
theorem upd_self {W : ℕ} (m : ℤ → BitVec W) (i : ℤ) : upd m i (m i) = m := by
  funext x; simp only [upd]; split_ifs with h <;> simp [h]
theorem eff_rep_add {W : ℕ} {c d : ℤ} (hcd : d ≠ c) (n : ℕ) (m : ℤ → BitVec W) (v e : ℤ)
    (hc : m c = wd W v) (hd : m d = wd W e) :
    eff (List.replicate n (.add c c d)) m = upd m c (wd W (v + n * e)) := by
  induction n generalizing m v with
  | zero => simp [eff, ← hc, upd_self]
  | succ n ih =>
    rw [List.replicate_succ]
    simp only [eff, eff1]
    rw [ih (upd m c (m c + m d)) (v + e) (by simp [hc, hd, wd_add]) (by simp [upd_ne _ _ hcd, hd]),
      upd_upd]
    congr 2; push_cast; ring
theorem eff_rep_sub {W : ℕ} {c d : ℤ} (hcd : d ≠ c) (n : ℕ) (m : ℤ → BitVec W) (v e : ℤ)
    (hc : m c = wd W v) (hd : m d = wd W e) :
    eff (List.replicate n (.sub c c d)) m = upd m c (wd W (v - n * e)) := by
  induction n generalizing m v with
  | zero => simp [eff, ← hc, upd_self]
  | succ n ih =>
    rw [List.replicate_succ]
    simp only [eff, eff1]
    rw [ih (upd m c (m c - m d)) (v - e) (by simp [hc, hd, wd_sub]) (by simp [upd_ne _ _ hcd, hd]),
      upd_upd]
    congr 2; push_cast; ring
theorem eff_rep_dbl {W : ℕ} {c : ℤ} (n : ℕ) (m : ℤ → BitVec W) (v : ℤ) (hc : m c = wd W v) :
    eff (List.replicate n (.add c c c)) m = upd m c (wd W (2 ^ n * v)) := by
  induction n generalizing m v with
  | zero => simp [eff, ← hc, upd_self]
  | succ n ih =>
    rw [List.replicate_succ]
    simp only [eff, eff1]
    rw [ih (upd m c (m c + m c)) (v + v) (by simp [hc, wd_add]), upd_upd]
    congr 2; ring
theorem all_replicate {n : ℕ} {x : Instr} (f : Instr → Bool) (h : f x = true) :
    (List.replicate n x).all f = true := by
  simp [h]
def KK (k : ℕ) : ℤ := 2 ^ k
structure Env (W W' k M : ℕ) : Prop where
  hW : W = W' + k
  hW' : 2 ≤ W'
  hk : 8 ≤ k
  hM : M + 2 ≤ 2 ^ (W' - 1)
def InR (W : ℕ) (v : ℤ) : Prop := -(2 : ℤ) ^ (W - 1) ≤ v ∧ v < 2 ^ (W - 1)
theorem toInt_wd {W : ℕ} {v : ℤ} (hW : 0 < W) (h : InR W v) : (wd W v).toInt = v :=
  toInt_wd' hW h.1 h.2
theorem toInt_wd_neg {W : ℕ} {v : ℤ} (hW : 0 < W) (h : InR W v) : (wd W v).toInt < 0 ↔ v < 0 := by
  rw [toInt_wd hW h]
section env
variable {W W' k M : ℕ} (E : Env W W' k M)
include E
theorem Env.W_pos : 0 < W := by have := E.hW; have := E.hW'; omega
theorem Env.K_ge : (256 : ℤ) ≤ KK k := by
  unfold KK
  calc (256 : ℤ) = 2 ^ 8 := by norm_num
    _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) E.hk
theorem Env.pow_W : (2 : ℤ) ^ (W - 1) = 2 ^ (W' - 1) * KK k := by
  unfold KK; rw [← pow_add]; congr 1; have := E.hW; have := E.hW'; omega
theorem Env.pow_W' : (2 : ℤ) ^ W = 2 ^ W' * KK k := by
  unfold KK; rw [← pow_add, E.hW]
theorem Env.inR_mulK {q : ℤ} (h1 : -(2 : ℤ) ^ (W' - 1) ≤ q) (h2 : q + 1 ≤ 2 ^ (W' - 1)) :
    InR W (q * KK k) ∧ InR W (q * KK k + 1) := by
  have hK := E.K_ge
  rw [InR, InR, E.pow_W]
  refine ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
theorem Env.inR_lit {c : ℤ} (hc : c.natAbs ≤ M) : InR W (c * KK k) ∧ InR W (c * KK k + 1) := by
  have hM : (M : ℤ) + 2 ≤ 2 ^ (W' - 1) := by exact_mod_cast E.hM
  apply E.inR_mulK <;> omega
theorem Env.inR_x (x : BitVec W') : InR W (x.toInt * KK k) ∧ InR W (x.toInt * KK k + 1) := by
  have h1 := BitVec.le_toInt x
  have h2 := BitVec.toInt_lt (x := x)
  exact E.inR_mulK h1 (by omega)
theorem Env.scr_ne {x : ℤ} (h1 : 2 ≤ x) (h2 : x < 256) (c : ℤ) :
    c * KK k ≠ x ∧ c * KK k + 1 ≠ x := by
  have hK := E.K_ge
  rcases lt_trichotomy c 0 with hc | hc | hc
  · have : c * KK k ≤ -KK k := by nlinarith
    constructor <;> omega
  · subst hc; constructor <;> omega
  · have : KK k ≤ c * KK k := by nlinarith
    constructor <;> omega
theorem Env.img_ne {a b : ℤ} (h : a ≠ b) :
    a * KK k ≠ b * KK k ∧ a * KK k ≠ b * KK k + 1 ∧ a * KK k + 1 ≠ b * KK k ∧
      a * KK k + 1 ≠ b * KK k + 1 := by
  have hK := E.K_ge
  rcases lt_or_gt_of_ne h with hab | hab
  · have : a * KK k + KK k ≤ b * KK k := by nlinarith
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  · have : b * KK k + KK k ≤ a * KK k := by nlinarith
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
theorem Env.wd_shift {a b : ℤ} (h : (2 : ℤ) ^ W' ∣ a - b) : wd W (a * KK k) = wd W (b * KK k) := by
  apply wd_eq_of_dvd
  rw [E.pow_W', ← sub_mul]
  exact mul_dvd_mul_right h _
theorem Env.lo_wd (z : ℤ) : wd W' (wd W z).toInt = wd W' z := by
  apply wd_eq_of_dvd
  have h := toInt_dvd_sub (wd W z) z rfl
  rw [E.pow_W'] at h
  exact dvd_trans (dvd_mul_right _ _) h
theorem Env.lo_add (u v : BitVec W) : wd W' (u + v).toInt = wd W' u.toInt + wd W' v.toInt := by
  rw [show u + v = wd W (u.toInt + v.toInt) by rw [← wd_add, wd_toInt, wd_toInt], E.lo_wd, wd_add]
theorem Env.lo_sub (u v : BitVec W) : wd W' (u - v).toInt = wd W' u.toInt - wd W' v.toInt := by
  rw [show u - v = wd W (u.toInt - v.toInt) by rw [← wd_sub, wd_toInt, wd_toInt], E.lo_wd, wd_sub]
theorem Env.lo_mul (u v : BitVec W) : wd W' (u * v).toInt = wd W' u.toInt * wd W' v.toInt := by
  rw [show u * v = wd W (u.toInt * v.toInt) by rw [← wd_mul, wd_toInt, wd_toInt], E.lo_wd, wd_mul]
end env
def RepCell {W W' : ℕ} (K : ℤ) (m : ℤ → BitVec W) (a : ℤ) (x : BitVec W') : Prop :=
  m (a * K) = wd W (x.toInt * K) ∧ wd W' (m (a * K + 1)).toInt = x
def Rep {W W' : ℕ} (K : ℤ) (m : ℤ → BitVec W) (mA : ℤ → BitVec W') : Prop := ∀ a, RepCell K m a (mA a)
def isScr (x : ℤ) : Prop := 64 ≤ x ∧ x < 128
def Keep (K a : ℤ) : Prop := -2 ≤ a ∧ ¬ isScr a ∧ ∀ b : ℤ, a ≠ b * K ∧ a ≠ b * K + 1
def Cst {W : ℕ} (K : ℤ) (m : ℤ → BitVec W) : Prop :=
  m 64 = wd W 1 ∧ m 65 = wd W K ∧ m 66 = wd W (-1) ∧ m 67 = wd W 32 ∧ m 68 = wd W 64
end ForgetAlt.FA.EMU
end
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace ForgetAlt.FA.EMU
open EndStatement ThreeSumApsp.WordRam
variable {W W' k M : ℕ} {code : List Instr}
theorem addr_length (c : ℤ) : (addr c).length = c.natAbs + 2 := by
  simp [addr]
theorem addr_straight (c : ℤ) : (addr c).all isStraight = true := by
  simp only [addr, List.all_append, Bool.and_eq_true]
  refine ⟨⟨rfl, all_replicate _ ?_⟩, rfl⟩
  split <;> rfl
theorem eff_addr (c K : ℤ) (m : ℤ → BitVec W) (hm64 : m 64 = wd W 1) (hm65 : m 65 = wd W K) :
    eff (addr c) m = upd (upd m 77 (wd W (c * K))) 78 (wd W (c * K + 1)) := by
  rw [addr, eff_append, eff_append]
  have h0 : eff [Instr.sub 77 77 77] m = upd m 77 (wd W 0) := by
    simp [eff, eff1, wd_zero]
  rw [h0]
  have h1 : eff (List.replicate c.natAbs (if 0 ≤ c then Instr.add 77 77 65 else Instr.sub 77 77 65))
      (upd m 77 (wd W 0)) = upd m 77 (wd W (c * K)) := by
    split_ifs with hc
    · rw [eff_rep_add (by norm_num) _ _ 0 K (by simp) (by rw [upd_ne _ _ (by norm_num)]; exact hm65),
        upd_upd]
      congr 2; push_cast; rw [abs_of_nonneg hc]; ring
    · rw [eff_rep_sub (by norm_num) _ _ 0 K (by simp) (by rw [upd_ne _ _ (by norm_num)]; exact hm65),
        upd_upd]
      congr 2; push_cast; rw [abs_of_neg (by omega)]; ring
  rw [h1]
  show upd (upd m 77 (wd W (c * K))) 78 (upd m 77 (wd W (c * K)) 77 + upd m 77 (wd W (c * K)) 64) = _
  rw [upd_same, upd_ne _ _ (show (64 : ℤ) ≠ 77 by norm_num), hm64, wd_add]
section env
variable (E : Env W W' k M)
include E
theorem run_fetch {p : ℕ} {c a b : ℤ} {r : List Instr} (h : CodeAt code p (fetch c a b ++ r))
    (hc : c.natAbs ≤ M) (m : ℤ → BitVec W) (hm64 : m 64 = wd W 1) (hm65 : m 65 = wd W (KK k))
    (ha : 2 ≤ a ∧ a < 256) (hb : 2 ≤ b ∧ b < 256) (ha' : a ≠ 77 ∧ a ≠ 78) (hb' : b ≠ 77 ∧ b ≠ 78)
    (hab : a ≠ b) :
    ∃ m', Steps code (c.natAbs + 4) ⟨p, m⟩ ⟨p + (c.natAbs + 4), m'⟩ ∧
      m' a = m (c * KK k) ∧ m' b = m (c * KK k + 1) ∧
      ∀ x, x ≠ 77 → x ≠ 78 → x ≠ a → x ≠ b → m' x = m x := by
  have hl : (fetch c a b).length = c.natAbs + 4 := by simp [fetch, addr_length]
  have hs := steps_list (fetch c a b) (codeAt_left h)
    (by simp only [fetch, List.all_append, addr_straight]; rfl) m
  rw [hl] at hs
  refine ⟨_, hs, ?_⟩
  have hK := E.inR_lit hc
  have hW := E.W_pos
  have hsa := E.scr_ne ha.1 ha.2 c
  have hsb := E.scr_ne hb.1 hb.2 c
  have h77 := E.scr_ne (x := 77) (by norm_num) (by norm_num) c
  have h78 := E.scr_ne (x := 78) (by norm_num) (by norm_num) c
  rw [fetch, eff_append, eff_addr c _ m hm64 hm65]
  simp only [eff, eff1, upd_apply, Int.reduceEq, ↓reduceIte,
    toInt_wd hW hK.1, toInt_wd hW hK.2, if_neg ha'.2.symm, if_neg h77.1, if_neg h78.1,
    if_neg h77.2, if_neg h78.2, if_neg hsa.2]
  refine ⟨by simp [hab], by simp, fun x h1 h2 h3 h4 => by simp [h1, h2, h3, h4]⟩
theorem run_put {p : ℕ} {c a b : ℤ} {r : List Instr} (h : CodeAt code p (put c a b ++ r))
    (hc : c.natAbs ≤ M) (m : ℤ → BitVec W) (hm64 : m 64 = wd W 1) (hm65 : m 65 = wd W (KK k))
    (ha : 2 ≤ a ∧ a < 256) (hb : 2 ≤ b ∧ b < 256) (ha' : a ≠ 77 ∧ a ≠ 78) (hb' : b ≠ 77 ∧ b ≠ 78) :
    ∃ m', Steps code (c.natAbs + 4) ⟨p, m⟩ ⟨p + (c.natAbs + 4), m'⟩ ∧
      m' (c * KK k) = m a ∧ m' (c * KK k + 1) = m b ∧
      ∀ x, x ≠ 77 → x ≠ 78 → x ≠ c * KK k → x ≠ c * KK k + 1 → m' x = m x := by
  have hl : (put c a b).length = c.natAbs + 4 := by simp [put, addr_length]
  have hs := steps_list (put c a b) (codeAt_left h)
    (by simp only [put, List.all_append, addr_straight]; rfl) m
  rw [hl] at hs
  refine ⟨_, hs, ?_⟩
  have hK := E.inR_lit hc
  have hW := E.W_pos
  have hsa := E.scr_ne ha.1 ha.2 c
  have hsb := E.scr_ne hb.1 hb.2 c
  have h77 := E.scr_ne (x := 77) (by norm_num) (by norm_num) c
  have h78 := E.scr_ne (x := 78) (by norm_num) (by norm_num) c
  have hne : c * KK k + 1 ≠ c * KK k := by omega
  rw [put, eff_append, eff_addr c _ m hm64 hm65]
  simp only [eff, eff1, upd_apply, Int.reduceEq, ↓reduceIte,
    toInt_wd hW hK.1, toInt_wd hW hK.2, if_neg ha'.2, if_neg ha'.1, if_neg hb'.1, if_neg hb'.2,
    if_neg (Ne.symm h78.1), if_neg (Ne.symm hsb.1), if_neg hne]
  refine ⟨by simp, by simp, fun x h1 h2 h3 h4 => by simp [h1, h2, h3, h4]⟩
end env
theorem eff_pad (n : ℕ) (m : ℤ → BitVec W) (x : ℤ) (hx : x ≠ 83) :
    eff (List.replicate n (Instr.one 83)) m x = m x := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]; simp only [eff, eff1]; rw [ih, upd_ne _ _ hx]
theorem run_pad {p n : ℕ} (h : CodeAt code p (List.replicate n (Instr.one 83))) (m : ℤ → BitVec W) :
    ∃ m', Steps code n ⟨p, m⟩ ⟨p + n, m'⟩ ∧ ∀ x, x ≠ 83 → m' x = m x := by
  have hs := steps_list _ h (all_replicate _ rfl) m
  rw [List.length_replicate] at hs
  exact ⟨_, hs, fun x hx => eff_pad n m x hx⟩
theorem body_length (tgt : ℕ → ℕ) (halt : ℕ) (ins : Instr) :
    (body tgt halt ins).length = bodyLen ins := by
  cases ins <;> simp [body, bodyLen] <;> omega
theorem bodyLen_le {A : List Instr} {ins : Instr} (h : ins ∈ A) : bodyLen ins ≤ blkL A := by
  unfold blkL
  induction A with
  | nil => simp at h
  | cons x l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.1 h with h | h
    · subst h; exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)
theorem one_le_blkL (A : List Instr) : 1 ≤ blkL A := by
  unfold blkL
  induction A with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.foldr_cons]; exact le_trans ih (le_max_right _ _)
theorem padTo_length {L : ℕ} {l : List Instr} (h : l.length ≤ L) : (padTo L l).length = L := by
  simp [padTo]; omega
theorem codeAt_flatten {L : ℕ} (f : Instr → List Instr) :
    ∀ (l : List Instr) (q i : ℕ), CodeAt code q (l.map f).flatten → (∀ x ∈ l, (f x).length = L) →
      (hi : i < l.length) → CodeAt code (q + i * L) (f l[i])
  | [], _, _, _, _, hi => by simp at hi
  | x :: l, q, 0, h, _, _ => by simpa using codeAt_left h
  | x :: l, q, i + 1, h, hL, hi => by
    have h2 := codeAt_right (l₁ := f x) (by simpa using h)
    rw [hL x (by simp)] at h2
    have := codeAt_flatten f l (q + L) i h2 (fun y hy => hL y (by simp [hy])) (by simpa using hi)
    simp only [List.getElem_cons_succ]
    rw [show q + (i + 1) * L = q + L + i * L by ring]
    exact this
theorem codeAt_block {A : List Instr} {E0 pc : ℕ} (h : CodeAt code (bs0 E0) (blocks A E0))
    (hpc : pc < A.length) :
    CodeAt code (bs0 E0 + pc * blkL A) (body (tgtOf A E0) (haltOf A E0) A[pc] ++
      List.replicate (blkL A - bodyLen A[pc]) (Instr.one 83)) := by
  have := codeAt_flatten (L := blkL A) _ A (bs0 E0) pc h (fun x hx => padTo_length
    (by rw [body_length]; exact bodyLen_le hx)) hpc
  simpa [padTo, body_length] using this
end ForgetAlt.FA.EMU
end
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace ForgetAlt.FA.EMU
open EndStatement ThreeSumApsp.WordRam
variable {W W' k M : ℕ} (E : Env W W' k M)
include E
theorem Env.S_add (x y : BitVec W') :
    wd W (x.toInt * KK k) + wd W (y.toInt * KK k) = wd W ((x + y).toInt * KK k) := by
  rw [wd_add, ← add_mul]
  apply E.wd_shift
  have := toInt_dvd_sub (x + y) (x.toInt + y.toInt) (by rw [← wd_add, wd_toInt, wd_toInt])
  rw [← dvd_neg]; simpa using this
theorem Env.S_sub (x y : BitVec W') :
    wd W (x.toInt * KK k) - wd W (y.toInt * KK k) = wd W ((x - y).toInt * KK k) := by
  rw [wd_sub, ← sub_mul]
  apply E.wd_shift
  have := toInt_dvd_sub (x - y) (x.toInt - y.toInt) (by rw [← wd_sub, wd_toInt, wd_toInt])
  rw [← dvd_neg]; simpa using this
theorem Env.S_mul (x y : BitVec W') (P : BitVec W) (hP : wd W' P.toInt = y) :
    wd W (x.toInt * KK k) * P = wd W ((x * y).toInt * KK k) := by
  rw [← wd_toInt P, wd_mul, show x.toInt * KK k * P.toInt = (x.toInt * P.toInt) * KK k by ring]
  apply E.wd_shift
  have h1 := toInt_dvd_sub (x * y) (x.toInt * y.toInt) (by rw [← wd_mul, wd_toInt, wd_toInt])
  have h2 : (2 : ℤ) ^ W' ∣ P.toInt - y.toInt := by
    apply dvd_of_wd_eq; rw [hP, wd_toInt]
  have : x.toInt * P.toInt - (x * y).toInt =
      x.toInt * (P.toInt - y.toInt) - ((x * y).toInt - x.toInt * y.toInt) := by ring
  rw [this]
  exact dvd_sub (dvd_mul_of_dvd_right h2 _) h1
theorem Env.S_one : wd W (KK k) = wd W ((1 : BitVec W').toInt * KK k) := by
  have : (1 : BitVec W').toInt = 1 := by
    have := E.hW'
    rw [show (1 : BitVec W') = 1#W' from rfl, BitVec.toInt_one (by omega)]
  rw [this, one_mul]
theorem Env.P_one : wd W' (wd W 1).toInt = (1 : BitVec W') := by
  rw [E.lo_wd]; simp [wd]
theorem Env.img_far (a : ℤ) : (a * KK k < 2 ∨ 255 < a * KK k) ∧ (a * KK k + 1 < 2 ∨ 255 < a * KK k + 1) := by
  have hK := E.K_ge
  rcases lt_trichotomy a 0 with h | h | h
  · have : a * KK k ≤ -KK k := by nlinarith
    omega
  · subst h; simp
  · have : KK k ≤ a * KK k := by nlinarith
    omega
theorem Env.img_far' (a : ℤ) : (a * KK k < 77 ∨ 83 < a * KK k) ∧ (a * KK k + 1 < 77 ∨ 83 < a * KK k + 1) := by
  have := E.img_far a; omega
theorem Env.post_write {m m' : ℤ → BitVec W} {mA : ℤ → BitVec W'} {i : ℤ} {v : BitVec W'}
    (hR : Rep (KK k) m mA) (hC : Cst (KK k) m)
    (hS : m' (i * KK k) = wd W (v.toInt * KK k)) (hP : wd W' (m' (i * KK k + 1)).toInt = v)
    (hfr : ∀ x, (x < 77 ∨ 83 < x) → x ≠ i * KK k → x ≠ i * KK k + 1 → m' x = m x) :
    Rep (KK k) m' (fun x => if x = i then v else mA x) ∧ Cst (KK k) m' ∧
      ∀ x, Keep (KK k) x → m' x = m x := by
  have hK := E.K_ge
  refine ⟨fun a => ?_, ?_, fun x hx => ?_⟩
  · by_cases ha : a = i
    · subst ha; simp only [if_true]; exact ⟨hS, hP⟩
    · simp only [if_neg ha]
      have hn := E.img_ne ha
      obtain ⟨h1, h2⟩ := hR a
      have hf := E.img_far' a
      exact ⟨by rw [hfr _ hf.1 hn.1 hn.2.1, h1], by rw [hfr _ hf.2 hn.2.2.1 hn.2.2.2, h2]⟩
  · obtain ⟨c1, c2, c3, c4, c5⟩ := hC
    have hs := fun (x : ℤ) (h1 : 2 ≤ x) (h2 : x < 256) => E.scr_ne h1 h2 i
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hfr 64 (by norm_num) (hs 64 (by norm_num) (by norm_num)).1.symm
        (hs 64 (by norm_num) (by norm_num)).2.symm, c1]
    · rw [hfr 65 (by norm_num) (hs 65 (by norm_num) (by norm_num)).1.symm
        (hs 65 (by norm_num) (by norm_num)).2.symm, c2]
    · rw [hfr 66 (by norm_num) (hs 66 (by norm_num) (by norm_num)).1.symm
        (hs 66 (by norm_num) (by norm_num)).2.symm, c3]
    · rw [hfr 67 (by norm_num) (hs 67 (by norm_num) (by norm_num)).1.symm
        (hs 67 (by norm_num) (by norm_num)).2.symm, c4]
    · rw [hfr 68 (by norm_num) (hs 68 (by norm_num) (by norm_num)).1.symm
        (hs 68 (by norm_num) (by norm_num)).2.symm, c5]
  · obtain ⟨_, hx2, hx3⟩ := hx
    apply hfr
    · unfold isScr at hx2; omega
    · exact (hx3 i).1
    · exact (hx3 i).2
end ForgetAlt.FA.EMU
end
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace ForgetAlt.FA.EMU
open EndStatement ThreeSumApsp.WordRam
def litOK (M : ℕ) : Instr → Prop
  | .one i => i.natAbs ≤ M
  | .add i j k => i.natAbs ≤ M ∧ j.natAbs ≤ M ∧ k.natAbs ≤ M
  | .sub i j k => i.natAbs ≤ M ∧ j.natAbs ≤ M ∧ k.natAbs ≤ M
  | .mul i j k => i.natAbs ≤ M ∧ j.natAbs ≤ M ∧ k.natAbs ≤ M
  | .load i j => i.natAbs ≤ M ∧ j.natAbs ≤ M
  | .store i j => i.natAbs ≤ M ∧ j.natAbs ≤ M
  | .bltz i _ => i.natAbs ≤ M
  | _ => True
theorem fetch_length (c a b : ℤ) : (fetch c a b).length = c.natAbs + 4 := by
  simp [fetch, addr_length]
theorem put_length (c a b : ℤ) : (put c a b).length = c.natAbs + 4 := by
  simp [put, addr_length]
theorem steps_cast {W : ℕ} {code : List Instr} {t t' p q q' : ℕ} {m m' : ℤ → BitVec W}
    (h : Steps code t ⟨p, m⟩ ⟨q, m'⟩) (ht : t = t') (hq : q = q') : Steps code t' ⟨p, m⟩ ⟨q', m'⟩ := by
  subst ht hq; exact h
variable {W W' k M : ℕ} (E : Env W W' k M) {code : List Instr}
include E
theorem run_arith {p n : ℕ} {i j kk : ℤ} {o₁ o₂ : Instr}
    (hb : CodeAt code p (fetch j 79 80 ++ (fetch kk 81 82 ++ ([o₁, o₂] ++
      (put i 79 80 ++ List.replicate n (Instr.one 83))))))
    (hst : isStraight o₁ = true ∧ isStraight o₂ = true)
    (F : BitVec W → BitVec W → BitVec W → BitVec W) (G : BitVec W → BitVec W → BitVec W)
    (hop : ∀ m₂ : ℤ → BitVec W, eff [o₁, o₂] m₂ =
      upd (upd m₂ 79 (F (m₂ 79) (m₂ 81) (m₂ 82))) 80 (G (m₂ 80) (m₂ 82)))
    (hl : i.natAbs ≤ M ∧ j.natAbs ≤ M ∧ kk.natAbs ≤ M)
    (m : ℤ → BitVec W) (hC : Cst (KK k) m) :
    ∃ m', Steps code (j.natAbs + 4 + (kk.natAbs + 4) + 2 + (i.natAbs + 4) + n) ⟨p, m⟩
      ⟨p + (j.natAbs + 4 + (kk.natAbs + 4) + 2 + (i.natAbs + 4) + n), m'⟩ ∧
      m' (i * KK k) = F (m (j * KK k)) (m (kk * KK k)) (m (kk * KK k + 1)) ∧
      m' (i * KK k + 1) = G (m (j * KK k + 1)) (m (kk * KK k + 1)) ∧
      ∀ x, (x < 77 ∨ 83 < x) → x ≠ i * KK k → x ≠ i * KK k + 1 → m' x = m x := by
  obtain ⟨c64, c65, -, -, -⟩ := hC
  obtain ⟨m1, s1, e1a, e1b, f1⟩ := run_fetch E hb hl.2.1 m c64 c65 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have hb2 := codeAt_right hb
  rw [fetch_length] at hb2
  obtain ⟨m2, s2, e2a, e2b, f2⟩ := run_fetch E hb2 hl.2.2 m1
    (by rw [f1 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact c64)
    (by rw [f1 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact c65)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb3 := codeAt_right hb2
  rw [fetch_length] at hb3
  have s3 := steps_list [o₁, o₂] (codeAt_left hb3) (by simp [hst]) m2
  have hb4 := codeAt_right hb3
  have hm3 := hop m2
  set m3 := eff [o₁, o₂] m2 with hm3d
  have m3f : ∀ x, x ≠ 79 → x ≠ 80 → m3 x = m2 x := fun x h1 h2 => by
    rw [hm3, upd_ne _ _ h2, upd_ne _ _ h1]
  have hf1 := fun x h1 h2 h3 h4 => f1 x h1 h2 h3 h4
  obtain ⟨m4, s4, e4a, e4b, f4⟩ := run_put E hb4 hl.1 m3
    (by rw [m3f _ (by norm_num) (by norm_num), f2 _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num), hf1 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact c64)
    (by rw [m3f _ (by norm_num) (by norm_num), f2 _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num), hf1 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact c65)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb5 := codeAt_right hb4
  rw [put_length] at hb5
  obtain ⟨m5, s5, f5⟩ := run_pad hb5 m4
  refine ⟨m5, steps_cast (steps_trans (steps_trans (steps_trans (steps_trans s1 s2) s3) s4) s5)
    (by simp) (by simp; omega), ?_, ?_, ?_⟩
  · have fj := E.img_far' j
    have fk := E.img_far' kk
    have fi := E.img_far' i
    rw [f5 _ (by omega), e4a, hm3]
    simp only [upd_apply, Int.reduceEq, ↓reduceIte]
    rw [e2b, e2a, f2 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num), e1a,
      f1 _ (by omega) (by omega) (by omega) (by omega), f1 _ (by omega) (by omega) (by omega) (by omega)]
  · have fj := E.img_far' j
    have fk := E.img_far' kk
    have fi := E.img_far' i
    rw [f5 _ (by omega), e4b, hm3]
    simp only [upd_apply, Int.reduceEq, ↓reduceIte]
    rw [e2b, f2 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num), e1b,
      f1 _ (by omega) (by omega) (by omega) (by omega)]
  · intro x hx h1 h2
    rw [f5 _ (by omega), f4 _ (by omega) (by omega) h1 h2, m3f _ (by omega) (by omega),
      f2 _ (by omega) (by omega) (by omega) (by omega), f1 _ (by omega) (by omega) (by omega) (by omega)]
end ForgetAlt.FA.EMU
namespace ForgetAlt.FA.EMU
open EndStatement ThreeSumApsp.WordRam
variable {W W' k M : ℕ} (E : Env W W' k M) {code : List Instr}
include E
theorem Env.post_scr {m m' : ℤ → BitVec W} {mA : ℤ → BitVec W'}
    (hR : Rep (KK k) m mA) (hC : Cst (KK k) m) (hfr : ∀ x, (x < 77 ∨ 83 < x) → m' x = m x) :
    Rep (KK k) m' mA ∧ Cst (KK k) m' ∧ ∀ x, Keep (KK k) x → m' x = m x := by
  refine ⟨fun a => ?_, ?_, fun x hx => hfr x ?_⟩
  · have hf := E.img_far' a
    rw [RepCell, hfr _ hf.1, hfr _ hf.2]; exact hR a
  · obtain ⟨c1, c2, c3, c4, c5⟩ := hC
    exact ⟨by rw [hfr _ (by norm_num), c1], by rw [hfr _ (by norm_num), c2],
      by rw [hfr _ (by norm_num), c3], by rw [hfr _ (by norm_num), c4], by rw [hfr _ (by norm_num), c5]⟩
  · obtain ⟨_, hx2, _⟩ := hx; unfold isScr at hx2; omega
section blocks
variable {A : List Instr} {E0 : ℕ} (hcode : CodeAt code (bs0 E0) (blocks A E0))
include hcode
def BlkPost (K : ℤ) (m : ℤ → BitVec W) (mA' : ℤ → BitVec W') (m' : ℤ → BitVec W) : Prop :=
  Rep K m' mA' ∧ Cst K m' ∧ ∀ x, Keep K x → m' x = m x
theorem blk_arith3 {pc : ℕ} (hpc : pc < A.length) {i j kk : ℤ} {o₁ o₂ : Instr}
    (hins : body (tgtOf A E0) (haltOf A E0) A[pc] =
      fetch j 79 80 ++ fetch kk 81 82 ++ [o₁, o₂] ++ put i 79 80)
    (hlen : bodyLen A[pc] = j.natAbs + 4 + (kk.natAbs + 4) + 2 + (i.natAbs + 4))
    (hst : isStraight o₁ = true ∧ isStraight o₂ = true)
    (F : BitVec W → BitVec W → BitVec W → BitVec W) (G : BitVec W → BitVec W → BitVec W)
    (hop : ∀ m₂ : ℤ → BitVec W, eff [o₁, o₂] m₂ =
      upd (upd m₂ 79 (F (m₂ 79) (m₂ 81) (m₂ 82))) 80 (G (m₂ 80) (m₂ 82)))
    (hl : i.natAbs ≤ M ∧ j.natAbs ≤ M ∧ kk.natAbs ≤ M)
    (m : ℤ → BitVec W) (hC : Cst (KK k) m) :
    ∃ m', Steps code (blkL A) ⟨bs0 E0 + pc * blkL A, m⟩ ⟨bs0 E0 + (pc + 1) * blkL A, m'⟩ ∧
      m' (i * KK k) = F (m (j * KK k)) (m (kk * KK k)) (m (kk * KK k + 1)) ∧
      m' (i * KK k + 1) = G (m (j * KK k + 1)) (m (kk * KK k + 1)) ∧
      ∀ x, (x < 77 ∨ 83 < x) → x ≠ i * KK k → x ≠ i * KK k + 1 → m' x = m x := by
  have hb := codeAt_block hcode hpc
  have hle := bodyLen_le (List.getElem_mem hpc)
  rw [hins] at hb
  simp only [List.append_assoc] at hb
  obtain ⟨m', s, h1, h2, h3⟩ := run_arith E hb hst F G hop hl m hC
  exact ⟨m', steps_cast s (by omega) (by rw [Nat.succ_mul]; omega), h1, h2, h3⟩
end blocks
end ForgetAlt.FA.EMU
end
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace ForgetAlt.FA.EMU
open EndStatement ThreeSumApsp.WordRam
variable {W W' k M : ℕ} (E : Env W W' k M) {code : List Instr}
  {A : List Instr} {E0 : ℕ} (hcode : CodeAt code (bs0 E0) (blocks A E0))
include E hcode
theorem blk_add {pc : ℕ} (hpc : pc < A.length) {i j kk : ℤ} (hA : A[pc] = .add i j kk)
    (hl : litOK M A[pc]) (m : ℤ → BitVec W) (mA : ℤ → BitVec W')
    (hR : Rep (KK k) m mA) (hC : Cst (KK k) m) :
    ∃ m', Steps code (blkL A) ⟨bs0 E0 + pc * blkL A, m⟩ ⟨bs0 E0 + (pc + 1) * blkL A, m'⟩ ∧
      BlkPost (KK k) m (fun x => if x = i then mA j + mA kk else mA x) m' := by
  rw [hA] at hl
  obtain ⟨m', s, h1, h2, h3⟩ := blk_arith3 E hcode hpc (i := i) (j := j) (kk := kk)
    (o₁ := .add 79 79 81) (o₂ := .add 80 80 82) (by rw [hA]; rfl)
    (by rw [hA]; try simp [bodyLen, fetch_length, put_length]) ⟨rfl, rfl⟩
    (fun a b _ => a + b) (fun a c => a + c)
    (fun m₂ => by simp only [eff, eff1]; congr 1; try simp [upd_apply]) hl m hC
  refine ⟨m', s, E.post_write hR hC ?_ ?_ h3⟩
  · rw [h1, (hR j).1, (hR kk).1, E.S_add]
  · rw [h2, E.lo_add, (hR j).2, (hR kk).2]
theorem blk_sub {pc : ℕ} (hpc : pc < A.length) {i j kk : ℤ} (hA : A[pc] = .sub i j kk)
    (hl : litOK M A[pc]) (m : ℤ → BitVec W) (mA : ℤ → BitVec W')
    (hR : Rep (KK k) m mA) (hC : Cst (KK k) m) :
    ∃ m', Steps code (blkL A) ⟨bs0 E0 + pc * blkL A, m⟩ ⟨bs0 E0 + (pc + 1) * blkL A, m'⟩ ∧
      BlkPost (KK k) m (fun x => if x = i then mA j - mA kk else mA x) m' := by
  rw [hA] at hl
  obtain ⟨m', s, h1, h2, h3⟩ := blk_arith3 E hcode hpc (i := i) (j := j) (kk := kk)
    (o₁ := .sub 79 79 81) (o₂ := .sub 80 80 82) (by rw [hA]; rfl)
    (by rw [hA]; try simp [bodyLen, fetch_length, put_length]) ⟨rfl, rfl⟩
    (fun a b _ => a - b) (fun a c => a - c)
    (fun m₂ => by simp only [eff, eff1]; congr 1; try simp [upd_apply]) hl m hC
  refine ⟨m', s, E.post_write hR hC ?_ ?_ h3⟩
  · rw [h1, (hR j).1, (hR kk).1, E.S_sub]
  · rw [h2, E.lo_sub, (hR j).2, (hR kk).2]
theorem blk_mul {pc : ℕ} (hpc : pc < A.length) {i j kk : ℤ} (hA : A[pc] = .mul i j kk)
    (hl : litOK M A[pc]) (m : ℤ → BitVec W) (mA : ℤ → BitVec W')
    (hR : Rep (KK k) m mA) (hC : Cst (KK k) m) :
    ∃ m', Steps code (blkL A) ⟨bs0 E0 + pc * blkL A, m⟩ ⟨bs0 E0 + (pc + 1) * blkL A, m'⟩ ∧
      BlkPost (KK k) m (fun x => if x = i then mA j * mA kk else mA x) m' := by
  rw [hA] at hl
  obtain ⟨m', s, h1, h2, h3⟩ := blk_arith3 E hcode hpc (i := i) (j := j) (kk := kk)
    (o₁ := .mul 79 79 82) (o₂ := .mul 80 80 82) (by rw [hA]; rfl)
    (by rw [hA]; try simp [bodyLen, fetch_length, put_length]) ⟨rfl, rfl⟩
    (fun a _ c => a * c) (fun a c => a * c)
    (fun m₂ => by simp only [eff, eff1]; congr 1; try simp [upd_apply]) hl m hC
  refine ⟨m', s, E.post_write hR hC ?_ ?_ h3⟩
  · rw [h1, (hR j).1, E.S_mul _ _ _ (hR kk).2]
  · rw [h2, E.lo_mul, (hR j).2, (hR kk).2]
theorem blk_one {pc : ℕ} (hpc : pc < A.length) {i : ℤ} (hA : A[pc] = .one i)
    (hl : litOK M A[pc]) (m : ℤ → BitVec W) (mA : ℤ → BitVec W')
    (hR : Rep (KK k) m mA) (hC : Cst (KK k) m) :
    ∃ m', Steps code (blkL A) ⟨bs0 E0 + pc * blkL A, m⟩ ⟨bs0 E0 + (pc + 1) * blkL A, m'⟩ ∧
      BlkPost (KK k) m (fun x => if x = i then 1 else mA x) m' := by
  rw [hA] at hl
  have hb := codeAt_block hcode hpc
  have hle := bodyLen_le (List.getElem_mem hpc)
  rw [hA] at hb hle
  simp only [body, List.append_assoc] at hb
  obtain ⟨c64, c65, -, -, -⟩ := id hC
  obtain ⟨m4, s4, e4a, e4b, f4⟩ := run_put E hb hl m c64 c65 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hb5 := codeAt_right hb
  rw [put_length] at hb5
  obtain ⟨m5, s5, f5⟩ := run_pad hb5 m4
  have fi := E.img_far' i
  refine ⟨m5, steps_cast (steps_trans s4 s5) ?_ ?_, E.post_write hR hC ?_ ?_ ?_⟩
  · simp only [bodyLen, put_length] at hle ⊢; omega
  · simp only [bodyLen, put_length] at hle ⊢; rw [Nat.succ_mul]; omega
  · rw [f5 _ (by omega), e4a, c65, E.S_one]
  · rw [f5 _ (by omega), e4b, c64, E.P_one]
  · intro x hx h1 h2
    rw [f5 _ (by omega), f4 _ (by omega) (by omega) h1 h2]
theorem blk_load {pc : ℕ} (hpc : pc < A.length) {i j : ℤ} (hA : A[pc] = .load i j)
    (hl : litOK M A[pc]) (m : ℤ → BitVec W) (mA : ℤ → BitVec W')
    (hR : Rep (KK k) m mA) (hC : Cst (KK k) m) :
    ∃ m', Steps code (blkL A) ⟨bs0 E0 + pc * blkL A, m⟩ ⟨bs0 E0 + (pc + 1) * blkL A, m'⟩ ∧
      BlkPost (KK k) m (fun x => if x = i then mA (mA j).toInt else mA x) m' := by
  rw [hA] at hl
  have hb := codeAt_block hcode hpc
  have hle := bodyLen_le (List.getElem_mem hpc)
  rw [hA] at hb hle
  simp only [body, List.append_assoc] at hb
  obtain ⟨c64, c65, -, -, -⟩ := id hC
  have hW := E.W_pos
  set a0 := (mA j).toInt with ha0
  have hin := E.inR_x (mA j)
  rw [← ha0] at hin
  have fa := E.img_far' a0
  obtain ⟨m1, s1, e1a, e1b, f1⟩ := run_fetch E hb hl.2 m c64 c65 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have hb2 := codeAt_right hb
  rw [fetch_length] at hb2
  have s2 := steps_list [.add 80 79 64, .load 81 79, .load 82 80] (codeAt_left hb2) rfl m1
  have m1_64 : m1 64 = wd W 1 := by
    rw [f1 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact c64
  have m1_65 : m1 65 = wd W (KK k) := by
    rw [f1 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact c65
  have m1_79 : m1 79 = wd W (a0 * KK k) := by rw [e1a, (hR j).1]
  have hm2 : eff [.add 80 79 64, .load 81 79, .load 82 80] m1 =
      upd (upd (upd m1 80 (wd W (a0 * KK k + 1))) 81 (m (a0 * KK k))) 82 (m (a0 * KK k + 1)) := by
    have e80 : m1 79 + m1 64 = wd W (a0 * KK k + 1) := by rw [m1_79, m1_64, wd_add]
    simp only [eff, eff1]
    rw [e80, upd_ne _ _ (show (79 : ℤ) ≠ 80 by norm_num), m1_79, toInt_wd hW hin.1,
      upd_ne _ _ (show a0 * KK k ≠ 80 by omega),
      f1 _ (by omega) (by omega) (by omega) (by omega),
      upd_ne _ _ (show (80 : ℤ) ≠ 81 by norm_num), upd_same, toInt_wd hW hin.2,
      upd_ne _ _ (show a0 * KK k + 1 ≠ 81 by omega), upd_ne _ _ (show a0 * KK k + 1 ≠ 80 by omega),
      f1 _ (by omega) (by omega) (by omega) (by omega)]
  rw [hm2] at s2
  have hb3 := codeAt_right hb2
  set m2 := upd (upd (upd m1 80 (wd W (a0 * KK k + 1))) 81 (m (a0 * KK k))) 82 (m (a0 * KK k + 1))
    with hm2d
  have m2f : ∀ x, x ≠ 80 → x ≠ 81 → x ≠ 82 → m2 x = m1 x := fun x h1 h2 h3 => by
    rw [hm2d, upd_ne _ _ h3, upd_ne _ _ h2, upd_ne _ _ h1]
  obtain ⟨m4, s4, e4a, e4b, f4⟩ := run_put E hb3 hl.1 m2
    (by rw [m2f _ (by norm_num) (by norm_num) (by norm_num)]; exact m1_64)
    (by rw [m2f _ (by norm_num) (by norm_num) (by norm_num)]; exact m1_65)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb5 := codeAt_right hb3
  rw [put_length] at hb5
  obtain ⟨m5, s5, f5⟩ := run_pad hb5 m4
  have fi := E.img_far' i
  refine ⟨m5, steps_cast (steps_trans (steps_trans (steps_trans s1 s2) s4) s5) ?_ ?_,
    E.post_write hR hC ?_ ?_ ?_⟩
  · simp only [bodyLen, put_length, fetch_length] at hle ⊢; simp; omega
  · simp only [bodyLen, put_length, fetch_length] at hle ⊢; simp; rw [Nat.succ_mul]; omega
  · rw [f5 _ (by omega), e4a, hm2d, upd_ne _ _ (by norm_num), upd_same, (hR a0).1]
  · rw [f5 _ (by omega), e4b, hm2d, upd_same, (hR a0).2]
  · intro x hx h1 h2
    rw [f5 _ (by omega), f4 _ (by omega) (by omega) h1 h2, m2f _ (by omega) (by omega) (by omega),
      f1 _ (by omega) (by omega) (by omega) (by omega)]
theorem blk_store {pc : ℕ} (hpc : pc < A.length) {i j : ℤ} (hA : A[pc] = .store i j)
    (hl : litOK M A[pc]) (m : ℤ → BitVec W) (mA : ℤ → BitVec W')
    (hR : Rep (KK k) m mA) (hC : Cst (KK k) m) :
    ∃ m', Steps code (blkL A) ⟨bs0 E0 + pc * blkL A, m⟩ ⟨bs0 E0 + (pc + 1) * blkL A, m'⟩ ∧
      BlkPost (KK k) m (fun x => if x = (mA i).toInt then mA j else mA x) m' := by
  rw [hA] at hl
  have hb := codeAt_block hcode hpc
  have hle := bodyLen_le (List.getElem_mem hpc)
  rw [hA] at hb hle
  simp only [body, List.append_assoc] at hb
  obtain ⟨c64, c65, -, -, -⟩ := id hC
  have hW := E.W_pos
  set a0 := (mA i).toInt with ha0
  have hin := E.inR_x (mA i)
  rw [← ha0] at hin
  have fa := E.img_far' a0
  have fj := E.img_far' j
  obtain ⟨m1, s1, e1a, e1b, f1⟩ := run_fetch E hb hl.1 m c64 c65 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have hb2 := codeAt_right hb
  rw [fetch_length] at hb2
  have s2 := steps_list [.add 80 79 64] (codeAt_left hb2) rfl m1
  have m1_64 : m1 64 = wd W 1 := by
    rw [f1 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact c64
  have m1_65 : m1 65 = wd W (KK k) := by
    rw [f1 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact c65
  have m1_79 : m1 79 = wd W (a0 * KK k) := by rw [e1a, (hR i).1]
  have hm2 : eff [.add 80 79 64] m1 = upd m1 80 (wd W (a0 * KK k + 1)) := by
    simp only [eff, eff1]; rw [m1_79, m1_64, wd_add]
  rw [hm2] at s2
  have hb3 := codeAt_right hb2
  set m2 := upd m1 80 (wd W (a0 * KK k + 1)) with hm2d
  obtain ⟨m3, s3, e3a, e3b, f3⟩ := run_fetch E hb3 hl.2 m2
    (by rw [hm2d, upd_ne _ _ (by norm_num)]; exact m1_64)
    (by rw [hm2d, upd_ne _ _ (by norm_num)]; exact m1_65)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb4 := codeAt_right hb3
  rw [fetch_length] at hb4
  have s4 := steps_list [.store 79 81, .store 80 82] (codeAt_left hb4) rfl m3
  have m3_79 : m3 79 = wd W (a0 * KK k) := by
    rw [f3 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num), hm2d, upd_ne _ _ (by norm_num),
      m1_79]
  have m3_80 : m3 80 = wd W (a0 * KK k + 1) := by
    rw [f3 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num), hm2d, upd_same]
  have hm4 : eff [.store 79 81, .store 80 82] m3 =
      upd (upd m3 (a0 * KK k) (m3 81)) (a0 * KK k + 1) (m3 82) := by
    simp only [eff, eff1]
    rw [m3_79, toInt_wd hW hin.1, upd_ne _ _ (show (80 : ℤ) ≠ a0 * KK k by omega), m3_80,
      toInt_wd hW hin.2, upd_ne _ _ (show (82 : ℤ) ≠ a0 * KK k by omega)]
  rw [hm4] at s4
  have hb5 := codeAt_right hb4
  set m4 := upd (upd m3 (a0 * KK k) (m3 81)) (a0 * KK k + 1) (m3 82) with hm4d
  obtain ⟨m5, s5, f5⟩ := run_pad hb5 m4
  have hne : a0 * KK k ≠ a0 * KK k + 1 := by omega
  have e81 : m3 81 = m (j * KK k) := by
    rw [e3a, hm2d, upd_ne _ _ (by omega), f1 _ (by omega) (by omega) (by omega) (by omega)]
  have e82 : m3 82 = m (j * KK k + 1) := by
    rw [e3b, hm2d, upd_ne _ _ (by omega), f1 _ (by omega) (by omega) (by omega) (by omega)]
  refine ⟨m5, steps_cast (steps_trans (steps_trans (steps_trans (steps_trans s1 s2) s3) s4) s5) ?_ ?_,
    E.post_write hR hC ?_ ?_ ?_⟩
  · simp only [bodyLen, put_length, fetch_length] at hle ⊢; simp; omega
  · simp only [bodyLen, put_length, fetch_length] at hle ⊢; simp; rw [Nat.succ_mul]; omega
  · rw [f5 _ (by omega), hm4d, upd_ne _ _ hne, upd_same, e81, (hR j).1]
  · rw [f5 _ (by omega), hm4d, upd_same, e82, (hR j).2]
  · intro x hx h1 h2
    rw [f5 _ (by omega), hm4d, upd_ne _ _ h2, upd_ne _ _ h1,
      f3 _ (by omega) (by omega) (by omega) (by omega), hm2d, upd_ne _ _ (by omega),
      f1 _ (by omega) (by omega) (by omega) (by omega)]
theorem blk_bltz {pc : ℕ} (hpc : pc < A.length) {i : ℤ} {l : ℕ} (hA : A[pc] = .bltz i l)
    (hl : litOK M A[pc]) (m : ℤ → BitVec W) (mA : ℤ → BitVec W')
    (hR : Rep (KK k) m mA) (hC : Cst (KK k) m) :
    ∃ t ≤ blkL A, ∃ m', Steps code t ⟨bs0 E0 + pc * blkL A, m⟩
      ⟨if (mA i).toInt < 0 then tgtOf A E0 l else bs0 E0 + (pc + 1) * blkL A, m'⟩ ∧
      BlkPost (KK k) m mA m' := by
  rw [hA] at hl
  have hb := codeAt_block hcode hpc
  have hle := bodyLen_le (List.getElem_mem hpc)
  rw [hA] at hb hle
  simp only [body, List.append_assoc] at hb
  have hC' := hC
  obtain ⟨c64, c65, -, -, -⟩ := id hC
  have hW := E.W_pos
  have hin := E.inR_x (mA i)
  obtain ⟨m1, s1, e1a, e1b, f1⟩ := run_fetch E hb hl m c64 c65 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have hb2 := codeAt_right hb
  rw [fetch_length] at hb2
  have m1_79 : (m1 79).toInt = (mA i).toInt * KK k := by
    rw [e1a, (hR i).1, toInt_wd hW hin.1]
  have hpost : BlkPost (KK k) m mA m1 :=
    E.post_scr hR hC' (fun x hx => f1 x (by omega) (by omega) (by omega) (by omega))
  have hK := E.K_ge
  simp only [bodyLen, fetch_length] at hle
  by_cases hneg : (mA i).toInt < 0
  · have s2 := steps_bltz_t hb2 m1 (by rw [m1_79]; nlinarith)
    exact ⟨_, by omega, m1, by rw [if_pos hneg]; exact steps_trans s1 s2, hpost⟩
  · have s2 := steps_bltz_f hb2 m1 (by rw [m1_79]; nlinarith)
    have hb3 := codeAt_right hb2
    obtain ⟨m5, s5, f5⟩ := run_pad hb3 m1
    refine ⟨blkL A, le_refl _, m5, ?_, ?_⟩
    · rw [if_neg hneg]
      refine steps_cast (steps_trans (steps_trans s1 s2) s5) ?_ ?_
      · simp only [bodyLen, fetch_length, List.length_singleton]; omega
      · simp only [bodyLen, fetch_length, List.length_singleton]; rw [Nat.succ_mul]; omega
    · obtain ⟨p1, p2, p3⟩ := hpost
      have := E.post_scr p1 p2 (fun x hx => f5 x (by omega))
      exact ⟨this.1, this.2.1, fun x hx => by rw [this.2.2 x hx, p3 x hx]⟩
theorem blk_halt {pc : ℕ} (hpc : pc < A.length) (hA : A[pc] = .accept ∨ A[pc] = .reject)
    (m : ℤ → BitVec W) (hC : Cst (KK k) m) :
    Steps code 1 ⟨bs0 E0 + pc * blkL A, m⟩ ⟨haltOf A E0, m⟩ := by
  have hb := codeAt_block hcode hpc
  have hW := E.W_pos
  have h66 : (m 66).toInt = -1 := by
    rw [hC.2.2.1]; apply toInt_wd hW; unfold InR
    have := E.hW'
    constructor
    · have : (1 : ℤ) ≤ 2 ^ (W - 1) := one_le_pow₀ (by norm_num)
      omega
    · have : (1 : ℤ) ≤ 2 ^ (W - 1) := one_le_pow₀ (by norm_num)
      omega
  rcases hA with hA | hA <;> rw [hA] at hb <;> simp only [body, List.singleton_append] at hb <;>
    exact steps_bltz_t hb m (by rw [h66]; norm_num)
end ForgetAlt.FA.EMU
end
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace ForgetAlt.FA.EMU
open EndStatement ThreeSumApsp.WordRam
variable {W W' k M : ℕ} (E : Env W W' k M) {code : List Instr}
  {A : List Instr} {E0 : ℕ} (hcode : CodeAt code (bs0 E0) (blocks A E0))
include E hcode
theorem blkPost_trans {m m' m'' : ℤ → BitVec W} {mA mA' : ℤ → BitVec W'}
    (h1 : BlkPost (KK k) m mA m') (h2 : BlkPost (KK k) m' mA' m'') : BlkPost (KK k) m mA' m'' :=
  ⟨h2.1, h2.2.1, fun x hx => by rw [h2.2.2 x hx, h1.2.2 x hx]⟩
theorem sim (hlit : ∀ ins ∈ A, litOK M ins) :
    ∀ (tA pc : ℕ) (mA : ℤ → BitVec W') (m : ℤ → BitVec W) (vA : Bool) (mA' : ℤ → BitVec W'),
      Rep (KK k) m mA → Cst (KK k) m → exec A tA pc mA = some (vA, mA') →
      Reach code (blkL A * tA) (tgtOf A E0 pc) m (haltOf A E0) (BlkPost (KK k) m mA') := by
  intro tA
  induction tA with
  | zero => intro _ _ _ _ _ _ _ h; simp [exec] at h
  | succ t ih =>
    intro pc mA m vA mA' hR hC h
    have hL := one_le_blkL A
    by_cases hpc : pc < A.length
    · have hg : A.getD pc .reject = A[pc] := by simp [List.getD_eq_getElem?_getD, hpc]
      have htg : tgtOf A E0 pc = bs0 E0 + pc * blkL A := by simp [tgtOf, min_eq_left hpc.le]
      have htg1 : tgtOf A E0 (pc + 1) = bs0 E0 + (pc + 1) * blkL A := by
        simp [tgtOf, min_eq_left (Nat.succ_le_of_lt hpc)]
      rw [htg]
      have hl := hlit _ (List.getElem_mem hpc)
      simp only [exec, hg] at h
      have hT : blkL A + blkL A * t = blkL A * (t + 1) := by ring
      have fin : ∀ {m' : ℤ → BitVec W} {mA₁ : ℤ → BitVec W'},
          Steps code (blkL A) ⟨bs0 E0 + pc * blkL A, m⟩ ⟨bs0 E0 + (pc + 1) * blkL A, m'⟩ →
          BlkPost (KK k) m mA₁ m' → exec A t (pc + 1) mA₁ = some (vA, mA') →
          Reach code (blkL A * (t + 1)) (bs0 E0 + pc * blkL A) m (haltOf A E0)
            (BlkPost (KK k) m mA') := by
        intro m' mA₁ s hp hx
        have := ih (pc + 1) mA₁ m' vA mA' hp.1 hp.2.1 hx
        rw [htg1] at this
        exact reach_mono (reach_seq s this) hT.le (fun _ hq => blkPost_trans E hcode hp hq)
      cases hA : A[pc] with
      | one i =>
        rw [hA] at h
        obtain ⟨m', s, hp⟩ := blk_one E hcode hpc hA hl m mA hR hC
        exact fin s hp h
      | add i j kk =>
        rw [hA] at h
        obtain ⟨m', s, hp⟩ := blk_add E hcode hpc hA hl m mA hR hC
        exact fin s hp h
      | sub i j kk =>
        rw [hA] at h
        obtain ⟨m', s, hp⟩ := blk_sub E hcode hpc hA hl m mA hR hC
        exact fin s hp h
      | mul i j kk =>
        rw [hA] at h
        obtain ⟨m', s, hp⟩ := blk_mul E hcode hpc hA hl m mA hR hC
        exact fin s hp h
      | load i j =>
        rw [hA] at h
        obtain ⟨m', s, hp⟩ := blk_load E hcode hpc hA hl m mA hR hC
        exact fin s hp h
      | store i j =>
        rw [hA] at h
        obtain ⟨m', s, hp⟩ := blk_store E hcode hpc hA hl m mA hR hC
        exact fin s hp h
      | bltz i l =>
        rw [hA] at h
        dsimp only at h
        obtain ⟨t1, ht1, m', s, hp⟩ := blk_bltz E hcode hpc hA hl m mA hR hC
        by_cases hneg : (mA i).toInt < 0
        · rw [if_pos hneg] at h s
          have := ih l mA m' vA mA' hp.1 hp.2.1 h
          exact reach_mono (reach_seq s this) (by rw [← hT]; omega)
            (fun _ hq => blkPost_trans E hcode hp hq)
        · rw [if_neg hneg] at h s
          have := ih (pc + 1) mA m' vA mA' hp.1 hp.2.1 h
          rw [htg1] at this
          exact reach_mono (reach_seq s this) (by rw [← hT]; omega)
            (fun _ hq => blkPost_trans E hcode hp hq)
      | accept =>
        rw [hA] at h
        dsimp only at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        exact reach_of_steps (blk_halt E hcode hpc (Or.inl hA) m hC)
          (by nlinarith) ⟨hR, hC, fun _ _ => rfl⟩
      | reject =>
        rw [hA] at h
        dsimp only at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        exact reach_of_steps (blk_halt E hcode hpc (Or.inr hA) m hC)
          (by nlinarith) ⟨hR, hC, fun _ _ => rfl⟩
    · have hg : A.getD pc .reject = .reject := List.getD_eq_default _ _ (by omega)
      simp only [exec, hg, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      have : tgtOf A E0 pc = haltOf A E0 := by
        simp [tgtOf, haltOf, min_eq_right (show A.length ≤ pc by omega)]
      rw [this]
      exact reach_refl ⟨hR, hC, fun _ _ => rfl⟩
end ForgetAlt.FA.EMU
end
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace ForgetAlt.FA.EMU
open EndStatement ThreeSumApsp.WordRam ForgetAlt.FA
theorem codeAt_sub {code : List Instr} {p : ℕ} {l : List Instr} (h : CodeAt code p l) (j n : ℕ) :
    CodeAt code (p + j) ((l.drop j).take n) := by
  by_cases hj : j ≤ l.length
  · have h1 : CodeAt code p (l.take j ++ l.drop j) := by rw [List.take_append_drop]; exact h
    have h2 := codeAt_right h1
    rw [List.length_take, min_eq_left hj] at h2
    exact (List.take_prefix n _).trans h2
  · rw [List.drop_eq_nil_of_le (by omega)]
    rw [List.take_nil]; exact List.nil_prefix
def dstAmong (S : List ℤ) : Instr → Bool
  | .one i => S.contains i
  | .add i _ _ => S.contains i
  | .sub i _ _ => S.contains i
  | .mul i _ _ => S.contains i
  | .load i _ => S.contains i
  | _ => false
theorem eff_frame {W : ℕ} (S : List ℤ) (l : List Instr) (hl : l.all (dstAmong S) = true)
    (m : ℤ → BitVec W) (x : ℤ) (hx : x ∉ S) : eff l m x = m x := by
  induction l generalizing m with
  | nil => rfl
  | cons y l ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hl
    simp only [eff]
    rw [ih hl.2]
    have hy := hl.1
    cases y <;> simp only [dstAmong, List.contains_iff_mem, decide_eq_true_eq] at hy <;>
      first
      | (simp only [eff1]; exact upd_ne _ _ (fun h => hx (h ▸ hy)))
      | simp at hy
structure Ctx0 (W W' k M nn mm s : ℕ) (μ3 : ℕ → ℤ) (m1 : ℤ → BitVec W) : Prop where
  E : Env W W' k M
  hs : s = nn + mm + 2
  hk : k = kof s
  hbig : 64 * (s + M + 1) ≤ 2 ^ (W' - 1)
  hμ : ∀ a, 0 ≤ μ3 a ∧ μ3 a ≤ 2 ^ 20 * (s : ℤ)
  h2 : μ3 2 = nn
  h3 : μ3 3 = mm
  h4 : μ3 4 = BASE mm
  h9 : μ3 9 ≤ 8 * (s : ℤ)
  h10 : μ3 10 ≤ 8 * (s : ℤ)
  h11 : 2 ^ (μ3 11).toNat ≤ 8 * s
  hm : ∀ a : ℕ, a < 2 ^ k → m1 a = wd W (μ3 a)
  hz : ∀ a : ℤ, (2 ^ k : ℤ) ≤ a ∨ 2 * a ≤ -(2 ^ k : ℤ) → m1 a = 0
section ctx
variable {W W' k M nn mm s : ℕ} {μ3 : ℕ → ℤ} {m1 : ℤ → BitVec W}
  (C : Ctx0 W W' k M nn mm s μ3 m1)
include C
theorem Ctx0.s_ge : 2 ≤ s := by have := C.hs; omega
theorem Ctx0.X_lt : 2 ^ 42 * s ^ 3 < 2 ^ k := by
  rw [C.hk, kof]; exact Nat.lt_pow_succ_log_self (by norm_num) _
theorem Ctx0.pow_le_X {i : ℕ} (hi : i < k) : 2 ^ i ≤ 2 ^ 42 * s ^ 3 := by
  rw [C.hk, kof] at hi
  apply Nat.pow_le_of_le_log
  · have := C.s_ge; positivity
  · omega
theorem Ctx0.k_le : k ≤ 3 * Nat.log 2 s + 45 := by
  rw [C.hk, kof]
  have h1 : s < 2 ^ (Nat.log 2 s + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have h2 : 2 ^ 42 * s ^ 3 < 2 ^ (42 + 3 * (Nat.log 2 s + 1)) := by
    have h3 : s ^ 3 < (2 ^ (Nat.log 2 s + 1)) ^ 3 := Nat.pow_lt_pow_left h1 (by norm_num)
    rw [show 2 ^ (42 + 3 * (Nat.log 2 s + 1)) = 2 ^ 42 * (2 ^ (Nat.log 2 s + 1)) ^ 3 by
      rw [pow_add, ← pow_mul, mul_comm 3]]
    exact (Nat.mul_lt_mul_left (by positivity)).2 h3
  have := Nat.log_lt_of_lt_pow (by have := C.s_ge; positivity) h2
  omega
theorem Ctx0.K_gtZ : (2 : ℤ) ^ 42 * (s : ℤ) ^ 3 < KK k := by
  have := C.X_lt; unfold KK; exact_mod_cast this
theorem Ctx0.s_lt_K : (2 : ℤ) ^ 30 * (s : ℤ) < KK k := by
  have h := C.K_gtZ
  have hs : (2 : ℤ) ≤ s := by exact_mod_cast C.s_ge
  have : (4 : ℤ) * s ≤ (s : ℤ) ^ 3 := by
    have h4 : (4 : ℤ) ≤ (s : ℤ) * s := by nlinarith
    calc (4 : ℤ) * s ≤ (s * s) * s := by nlinarith
      _ = (s : ℤ) ^ 3 := by ring
  nlinarith
theorem Ctx0.big : 64 * ((s : ℤ) + M + 1) * KK k ≤ 2 ^ (W - 1) := by
  rw [C.E.pow_W]
  have : (64 : ℤ) * (s + M + 1) ≤ 2 ^ (W' - 1) := by exact_mod_cast C.hbig
  have hK := C.E.K_ge
  nlinarith
theorem Ctx0.inR {v : ℤ} (h1 : -(64 * (s : ℤ) * KK k) ≤ v) (h2 : v < 64 * (s : ℤ) * KK k) : InR W v := by
  have := C.big
  have hK := C.E.K_ge
  have : (64 : ℤ) * s * KK k ≤ 64 * (s + M + 1) * KK k := by
    have : (0 : ℤ) ≤ M := by positivity
    nlinarith
  constructor <;> linarith
theorem Ctx0.toInt {v : ℤ} (h1 : -(64 * (s : ℤ) * KK k) ≤ v) (h2 : v < 64 * (s : ℤ) * KK k) :
    (wd W v).toInt = v := toInt_wd C.E.W_pos (C.inR h1 h2)
theorem Ctx0.small_lt {a : ℤ} (h : a ≤ 2 ^ 20 * (s : ℤ) * 1024) : a < 64 * (s : ℤ) * KK k := by
  have := C.s_lt_K
  have hs : (2 : ℤ) ≤ s := by exact_mod_cast C.s_ge
  nlinarith
theorem Ctx0.cell (a : ℕ) (ha : (a : ℤ) ≤ 2 ^ 20 * (s : ℤ)) : m1 a = wd W (μ3 a) := by
  apply C.hm
  have := C.s_lt_K
  have : (a : ℤ) < 2 ^ k := by unfold KK at this; nlinarith
  exact_mod_cast this
theorem Ctx0.mu_lt (a : ℕ) : μ3 a < KK k := by
  have := (C.hμ a).2
  have := C.s_lt_K
  have hs : (2 : ℤ) ≤ s := by exact_mod_cast C.s_ge
  nlinarith
end ctx
end ForgetAlt.FA.EMU
end
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace ForgetAlt.FA.EMU
open EndStatement ThreeSumApsp.WordRam ForgetAlt.FA
variable {W W' k M nn mm s : ℕ} {μ3 : ℕ → ℤ} {m1 : ℤ → BitVec W}
  (C : Ctx0 W W' k M nn mm s μ3 m1) {code : List Instr}
include C
theorem run_S2 {E0 : ℕ} (hc : CodeAt code E0 (segS E0)) :
    Steps code 2 ⟨E0, m1⟩ ⟨E0 + 2, upd m1 (-3) (wd W (μ3 8 - 1))⟩ := by
  have c0 : CodeAt code E0 [.one (-3), .sub (-3) 8 (-3)] := codeAt_sub hc 0 2
  have s0 := steps_list _ c0 rfl m1
  have h8 : m1 8 = wd W (μ3 8) := C.cell 8 (by have := C.s_ge; push_cast; nlinarith)
  have heq : eff [.one (-3), .sub (-3) 8 (-3)] m1 = upd m1 (-3) (wd W (μ3 8 - 1)) := by
    funext x
    simp only [eff, eff1, upd_apply, Int.reduceEq, ↓reduceIte, h8, wd_one, wd_sub]
    split_ifs <;> rfl
  rw [heq] at s0; exact s0
theorem toInt_S (h : μ3 8 = 0 ∨ μ3 8 = 1) :
    (wd W (μ3 8 - 1)).toInt = μ3 8 - 1 := by
  apply C.toInt
  · have := C.E.K_ge; have := C.s_ge; rcases h with h | h <;> rw [h] <;> nlinarith
  · have := C.E.K_ge; have := C.s_ge; rcases h with h | h <;> rw [h] <;> nlinarith
theorem run_S0 {E0 : ℕ} (hc : CodeAt code E0 (segS E0)) (h8 : μ3 8 = 0) :
    Steps code 3 ⟨E0, m1⟩ ⟨E0 + 4, upd m1 (-3) (wd W (μ3 8 - 1))⟩ := by
  have c2 : CodeAt code (E0 + 2) [.bltz (-3) (E0 + 4)] := codeAt_sub hc 2 1
  have s2 := steps_bltz_t c2 (upd m1 (-3) (wd W (μ3 8 - 1)))
    (by rw [upd_same, toInt_S C (Or.inl h8), h8]; norm_num)
  exact steps_trans (run_S2 C hc) s2
def segP1a : List Instr := [.one 64, .sub 66 66 66, .sub 66 66 64,
      .one 67, .add 67 67 67, .add 67 67 67, .add 67 67 67, .add 67 67 67, .add 67 67 67,
      .add 68 67 67, .add 69 2 3, .add 69 69 64, .add 69 69 64,
      .mul 70 69 69, .mul 70 70 69]
omit C in
theorem segP1_eq : segP1 = segP1a ++ List.replicate 42 (.add 70 70 70) ++ [.one 65] := by
  unfold segP1 segP1a; rfl
omit C in
theorem eff_P1a_64 (m : ℤ → BitVec W) : eff segP1a m 64 = wd W 1 := by
  simp only [segP1a, eff, eff1, upd_apply, Int.reduceEq, ↓reduceIte, wd_one]
omit C in
theorem eff_P1a_66 (m : ℤ → BitVec W) : eff segP1a m 66 = wd W (-1) := by
  simp only [segP1a, eff, eff1, upd_apply, Int.reduceEq, ↓reduceIte, wd_one, wd_sub, sub_self,
      wd_zero, Int.reduceSub]
omit C in
theorem eff_P1a_67 (m : ℤ → BitVec W) : eff segP1a m 67 = wd W 32 := by
  simp only [segP1a, eff, eff1, upd_apply, Int.reduceEq, ↓reduceIte, wd_one, wd_add, Int.reduceAdd]
omit C in
theorem eff_P1a_68 (m : ℤ → BitVec W) : eff segP1a m 68 = wd W 64 := by
  simp only [segP1a, eff, eff1, upd_apply, Int.reduceEq, ↓reduceIte, wd_one, wd_add, Int.reduceAdd]
theorem eff_P1a_70 (m : ℤ → BitVec W) (hm2 : m 2 = wd W nn) (hm3 : m 3 = wd W mm) :
    eff segP1a m 70 = wd W ((s : ℤ) ^ 3) := by
  have e : ((nn : ℤ) + mm + 1 + 1) * (nn + mm + 1 + 1) * (nn + mm + 1 + 1) = (s : ℤ) ^ 3 := by
    rw [C.hs]; push_cast; ring
  rw [← e]
  simp only [segP1a, eff, eff1, upd_apply, Int.reduceEq, ↓reduceIte, wd_one, wd_add, wd_mul, hm2, hm3]
theorem eff_P1a (m : ℤ → BitVec W) (hm2 : m 2 = wd W nn) (hm3 : m 3 = wd W mm) :
    eff segP1a m 64 = wd W 1 ∧ eff segP1a m 66 = wd W (-1) ∧ eff segP1a m 67 = wd W 32 ∧
      eff segP1a m 68 = wd W 64 ∧ eff segP1a m 70 = wd W ((s : ℤ) ^ 3) :=
  ⟨eff_P1a_64 m, eff_P1a_66 m, eff_P1a_67 m, eff_P1a_68 m, eff_P1a_70 C m hm2 hm3⟩
omit C in
theorem eff_P1_frame (m : ℤ → BitVec W) (x : ℤ) (hx : x ∉ [64, 65, 66, 67, 68, 69, 70]) :
    eff segP1 m x = m x :=
  eff_frame [64, 65, 66, 67, 68, 69, 70] _ (by simp [segP1, dstAmong]) m x hx
omit C in
theorem segP1_straight : segP1.all isStraight = true := by simp [segP1, isStraight]
theorem run_P1 {p : ℕ} (hc : CodeAt code p segP1) (m : ℤ → BitVec W)
    (hm2 : m 2 = wd W nn) (hm3 : m 3 = wd W mm) :
    ∃ m', Steps code 58 ⟨p, m⟩ ⟨p + 58, m'⟩ ∧ m' 64 = wd W 1 ∧ m' 65 = wd W 1 ∧
      m' 66 = wd W (-1) ∧ m' 67 = wd W 32 ∧ m' 68 = wd W 64 ∧
      m' 70 = wd W (2 ^ 42 * (s : ℤ) ^ 3) ∧ ∀ x, x ∉ [64, 65, 66, 67, 68, 69, 70] → m' x = m x := by
  have s0 := steps_list _ hc segP1_straight m
  rw [segP1_length] at s0
  refine ⟨_, s0, ?_⟩
  obtain ⟨a64, a66, a67, a68, a70⟩ := eff_P1a C m hm2 hm3
  have hfin : eff segP1 m = upd (upd (eff segP1a m) 70 (wd W (2 ^ 42 * (s : ℤ) ^ 3))) 65 1 := by
    rw [segP1_eq, eff_append, eff_append, eff_rep_dbl 42 _ _ a70]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, eff_P1_frame m⟩
  · rw [hfin, upd_ne _ _ (by norm_num), upd_ne _ _ (by norm_num), a64]
  · rw [hfin, upd_same, wd_one]
  · rw [hfin, upd_ne _ _ (by norm_num), upd_ne _ _ (by norm_num), a66]
  · rw [hfin, upd_ne _ _ (by norm_num), upd_ne _ _ (by norm_num), a67]
  · rw [hfin, upd_ne _ _ (by norm_num), upd_ne _ _ (by norm_num), a68]
  · rw [hfin, upd_ne _ _ (by norm_num), upd_same]
theorem run_KL {p : ℕ} (hc : CodeAt code p (segKL p)) (mb : ℤ → BitVec W)
    (h65 : mb 65 = wd W 1) (h66 : mb 66 = wd W (-1)) (h70 : mb 70 = wd W (2 ^ 42 * (s : ℤ) ^ 3)) :
    Reach code (k * 4 + 2) p mb (p + 4)
      (fun m => m 65 = wd W (KK k) ∧ ∀ x, x ≠ 65 → x ≠ 71 → m x = mb x) := by
  have c0 : CodeAt code p [.sub 71 70 65] := codeAt_sub hc 0 1
  have c1 : CodeAt code (p + 1) [.bltz 71 (p + 4)] := codeAt_sub hc 1 1
  have c2 : CodeAt code (p + 2) [.add 65 65 65] := codeAt_sub hc 2 1
  have c3 : CodeAt code (p + 3) [.bltz 66 p] := codeAt_sub hc 3 1
  have hK := C.K_gtZ
  have hs2 : (2 : ℤ) ≤ s := by exact_mod_cast C.s_ge
  have hX0 : (0 : ℤ) ≤ 2 ^ 42 * (s : ℤ) ^ 3 := by positivity
  have hKs : KK k ≤ 64 * (s : ℤ) * KK k := by
    have := C.E.K_ge; nlinarith
  let Inv : ℕ → (ℤ → BitVec W) → Prop := fun i m =>
    m 65 = wd W (2 ^ i) ∧ ∀ x, x ≠ 65 → x ≠ 71 → m x = mb x
  have key : ∀ i ≤ k, ∀ m, Inv i m →
      ∃ u, Steps code 1 ⟨p, m⟩ ⟨p + 1, u⟩ ∧ u = upd m 71 (wd W (2 ^ 42 * (s : ℤ) ^ 3 - 2 ^ i)) ∧
        (u 71).toInt = 2 ^ 42 * (s : ℤ) ^ 3 - 2 ^ i := by
    intro i hi m hm
    have s0 := steps_list _ c0 rfl m
    have hpi : (2 : ℤ) ^ i ≤ KK k := by
      unfold KK; exact pow_le_pow_right₀ (by norm_num) hi
    have hpi0 : (0 : ℤ) < 2 ^ i := by positivity
    refine ⟨_, s0, ?_, ?_⟩
    · simp only [eff, eff1]
      rw [hm.2 70 (by norm_num) (by norm_num), h70, hm.1, wd_sub]
    · simp only [eff, eff1, upd_same]
      rw [hm.2 70 (by norm_num) (by norm_num), h70, hm.1, wd_sub]
      apply C.toInt <;> nlinarith
  have hrun := loop_rule (code := code) (Inv := Inv) (p := p) (q := p + 4) (N := k) (c := 4) (c' := 2)
    (Q := fun m => m 65 = wd W (KK k) ∧ ∀ x, x ≠ 65 → x ≠ 71 → m x = mb x) ?_ ?_ mb
    ⟨by rw [h65]; simp, fun _ _ _ => rfl⟩
  · exact hrun
  · intro i hi m hm
    obtain ⟨u, s0, hu, hu71⟩ := key i hi.le m hm
    have hXi : (2 : ℤ) ^ i ≤ 2 ^ 42 * (s : ℤ) ^ 3 := by
      have := C.pow_le_X hi; exact_mod_cast this
    have s1 := steps_bltz_f c1 u (by rw [hu71]; linarith)
    obtain ⟨u2, hu2⟩ : ∃ u2, u2 = upd u 65 (u 65 + u 65) := ⟨_, rfl⟩
    have s2 := steps_list _ c2 rfl u
    rw [show eff [Instr.add 65 65 65] u = u2 by rw [hu2]; rfl] at s2
    have h66' : (u2 66).toInt = -1 := by
      rw [hu2, upd_ne _ _ (by norm_num), hu, upd_ne _ _ (by norm_num),
        hm.2 66 (by norm_num) (by norm_num), h66]
      apply C.toInt <;> nlinarith [C.E.K_ge]
    have s3 := steps_bltz_t c3 u2 (by rw [h66']; norm_num)
    refine reach_of_steps (steps_cast (steps_trans (steps_trans (steps_trans s0 s1) s2) s3) rfl rfl)
      le_rfl ⟨?_, fun x h1 h2 => ?_⟩
    · rw [hu2, upd_same, hu, upd_ne _ _ (by norm_num), hm.1, wd_add, pow_succ]; congr 1; ring
    · rw [hu2, upd_ne _ _ h1, hu, upd_ne _ _ h2, hm.2 x h1 h2]
  · intro m hm
    obtain ⟨u, s0, hu, hu71⟩ := key k le_rfl m hm
    have s1 := steps_bltz_t c1 u (by rw [hu71]; unfold KK at hK; linarith)
    refine reach_of_steps (steps_trans s0 s1) le_rfl ⟨?_, fun x h1 h2 => ?_⟩
    · rw [hu, upd_ne _ _ (by norm_num), hm.1]; rfl
    · rw [hu, upd_ne _ _ h2, hm.2 x h1 h2]
end ForgetAlt.FA.EMU
end


