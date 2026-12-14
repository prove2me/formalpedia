-- Prove2me | solution 1 for CatalyticNC2.l1_program_tradeoff
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T09:20:47.949737+00:00
-- url     : https://prove2.me/submissions/e942d29a-64fe-4fe9-a114-c2a4e607893b
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_13.hex_1d.Def_CatalyticNC2_Circuit
import Definitions.hex_66.hex_3f.Def_CMatch_IF
import Theorems.hex_7f.hex_f8.Thm_CatalyticNC2_l1_core_home

open CatalyticNC2 CatalyticMatching.General CatalyticMatching.Impl

namespace CatalyticNC2.SolProgTradeoff

variable {R : ℕ} {x : List Bool} {w : ℕ}

/-- `q := num / b`, clobbering `num`. -/
def divProg (num b q : Fin R) : Prog R :=
  .seq (.op (.clr q)) (.loop (.neg (.lt num b)) (.seq (.op (.sub num b)) (.op (.inc q))))

theorem divProg_spec (num b q : Fin R) (h1 : num ≠ q) (h2 : b ≠ q) (h3 : b ≠ num) (s : St R)
    (hb : 0 < s.reg b) (hv : s.reg num < 2 ^ w) :
    ∃ s' t, Exec x w (divProg num b q) s s' t ∧ s'.reg q = s.reg num / s.reg b ∧
      (∀ r, r ≠ q → r ≠ num → s'.reg r = s.reg r) ∧ s'.ih = s.ih ∧ s'.cat = s.cat ∧
      s'.out = s.out ∧ t ≤ 3 * s.reg num + 4 := by
  generalize hM : s.reg num = M at hv ⊢
  generalize hB : s.reg b = B at hb ⊢
  have hloop := Terminates.loop (x := x) (w := w) (c := .neg (.lt num b))
    (p := .seq (.op (.sub num b)) (.op (.inc q)))
    (fun s' => s'.reg num + s'.reg q * B = M ∧ s'.reg b = B ∧
      (∀ r, r ≠ q → r ≠ num → s'.reg r = s.reg r) ∧ s'.ih = s.ih ∧ s'.cat = s.cat ∧
      s'.out = s.out)
    (fun s' => s'.reg num) 2
    (by
      rintro s' ⟨hinv, hbb, hfr, hih, hcat, hout⟩ hc
      simp only [Cond.eval, Bool.not_eq_true', decide_eq_false_iff_not, not_lt, hbb] at hc
      have hq : s'.reg q ≤ s'.reg q * B := Nat.le_mul_of_pos_right _ hb
      have hmod : (s'.reg q + 1) % 2 ^ w = s'.reg q + 1 := Nat.mod_eq_of_lt (by omega)
      refine ⟨_, 2, .seq (.op _ _) (.op _ _), ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, le_rfl⟩
      · simp [Op.sem, setReg, Function.update_apply, h1, h1.symm, hbb, hmod]
        rw [add_one_mul]; omega
      · simp [Op.sem, setReg, Function.update_apply, h2, h3, hbb]
      · intro r hr1 hr2
        simp [Op.sem, setReg, Function.update_apply, hr1, hr2]
        exact hfr r hr1 hr2
      · simpa [Op.sem, setReg] using hih
      · simpa [Op.sem, setReg] using hcat
      · simpa [Op.sem, setReg] using hout
      · simp [Op.sem, setReg, Function.update_apply, h1, h1.symm, hbb]; omega)
  obtain ⟨s', t, he, ⟨⟨hinv, hbb, hfr, hih, hcat, hout⟩, hc⟩, ht⟩ := hloop
    (Op.sem x w (.clr q) s)
    ⟨by simp [Op.sem, setReg, Function.update_apply, h1, hM],
     by simp [Op.sem, setReg, Function.update_apply, h2, hB],
     by
      intro r hr1 hr2
      simp [Op.sem, setReg, Function.update_apply, hr1],
     by simp [Op.sem, setReg], by simp [Op.sem, setReg], by simp [Op.sem, setReg]⟩
  simp only [Cond.eval, Bool.not_eq_false', decide_eq_true_eq, hbb] at hc
  refine ⟨s', _, .seq (.op _ _) he, ?_, hfr, hih, hcat, hout, ?_⟩
  · rw [← hinv, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt hc, Nat.zero_add]
  · have h0 : (Op.sem x w (.clr q) s).reg num = M := by
      simp [Op.sem, setReg, Function.update_apply, h1, hM]
    rw [h0] at ht
    omega

/-- Count the run of `true`s under the input head into `r`, moving the head right. -/
def countProg (r : Fin R) : Prog R :=
  .loop (.inSym (some true)) (.seq (.op (.inc r)) (.op .inR))

theorem countProg_spec (r : Fin R) (s : St R) (p k : ℕ) (hp : s.ih = p + 1)
    (h1 : ∀ i < k, x[p + i]? = some true) (h2 : x[p + k]? ≠ some true)
    (hv : s.reg r + k < 2 ^ w) :
    ∃ s' t, Exec x w (countProg r) s s' t ∧ s'.reg r = s.reg r + k ∧ s'.ih = p + k + 1 ∧
      (∀ q, q ≠ r → s'.reg q = s.reg q) ∧ s'.cat = s.cat ∧ s'.out = s.out ∧
      t ≤ 3 * k + 3 := by
  have hloop := Terminates.loop (x := x) (w := w) (c := .inSym (some true))
    (p := .seq (.op (.inc r)) (.op .inR))
    (fun s' => ∃ j, j ≤ k ∧ s'.ih = p + j + 1 ∧ s'.reg r = s.reg r + j ∧
      (∀ q, q ≠ r → s'.reg q = s.reg q) ∧ s'.cat = s.cat ∧ s'.out = s.out)
    (fun s' => p + k + 1 - s'.ih) 2
    (by
      rintro s' ⟨j, hj, hih, hr, hfr, hcat, hout⟩ hc
      simp [Cond.eval, inSymAt, hih] at hc
      have hjk : j < k := by
        rcases Nat.lt_or_ge j k with h | h
        · exact h
        · have : j = k := le_antisymm hj h
          subst this; exact absurd hc h2
      have hlen : p + j < x.length := by
        by_contra hge
        rw [List.getElem?_eq_none (by omega)] at hc
        exact absurd hc (by simp)
      have hmod : (s'.reg r + 1) % 2 ^ w = s'.reg r + 1 := Nat.mod_eq_of_lt (by omega)
      have hih' : (Op.sem x w .inR (Op.sem x w (.inc r) s')).ih = p + (j + 1) + 1 := by
        show (if s'.ih ≤ x.length then s'.ih + 1 else s'.ih) = _
        rw [hih, if_pos (by omega)]; omega
      refine ⟨_, 2, .seq (.op _ _) (.op _ _), ⟨⟨j + 1, hjk, hih', ?_, ?_, ?_, ?_⟩, ?_⟩, le_rfl⟩
      · have : (Op.sem x w .inR (Op.sem x w (.inc r) s')).reg r = (s'.reg r + 1) % 2 ^ w := by
          simp [Op.sem, setReg]
        rw [this, hmod, hr]; omega
      · intro q hq
        simp [Op.sem, setReg, Function.update_apply, hq]
        exact hfr q hq
      · simpa [Op.sem, setReg] using hcat
      · simpa [Op.sem, setReg] using hout
      · show p + k + 1 - (Op.sem x w .inR (Op.sem x w (.inc r) s')).ih < p + k + 1 - s'.ih
        rw [hih', hih]; omega)
  obtain ⟨s', t, he, ⟨⟨j, hj, hih, hr, hfr, hcat, hout⟩, hc⟩, ht⟩ := hloop s
    ⟨0, Nat.zero_le _, hp, rfl, fun _ _ => rfl, rfl, rfl⟩
  simp [Cond.eval, inSymAt, hih] at hc
  have hjk : j = k := by
    rcases Nat.lt_or_ge j k with h | h
    · exact absurd (h1 j h) hc
    · exact le_antisymm hj h
  subst hjk
  refine ⟨s', t, he, hr, hih, hfr, hcat, hout, ?_⟩
  rw [hp] at ht
  have : p + j + 1 - (p + 1) + 1 = j + 1 := by omega
  rw [this] at ht
  omega

/-- The operation does not move the catalytic head. -/
def opNoCat : Op R → Prop
  | .catL => False
  | .catR => False
  | _ => True

/-- The program never moves the catalytic head. -/
def noCat : Prog R → Prop
  | .skip => True
  | .op o => opNoCat o
  | .seq p q => noCat p ∧ noCat q
  | .ite _ p q => noCat p ∧ noCat q
  | .loop _ p => noCat p

theorem exec_ch_eq {P : Prog R} {s s' : St R} {t : ℕ} (he : Exec x w P s s' t)
    (h : noCat P) : s'.ch = s.ch := by
  induction he with
  | skip => rfl
  | op o s =>
    simp only [noCat] at h
    cases o <;> simp_all [opNoCat, Op.sem, setReg]
  | seq _ _ ih₁ ih₂ =>
    simp only [noCat] at h
    rw [ih₂ h.2, ih₁ h.1]
  | iteT _ _ ih =>
    simp only [noCat] at h
    exact ih h.1
  | iteF _ _ ih =>
    simp only [noCat] at h
    exact ih h.2
  | loopF _ => rfl
  | loopT _ _ _ ih₁ ih₂ =>
    have h' := h
    simp only [noCat] at h'
    rw [ih₂ h, ih₁ h']

theorem getElem_rep (k : ℕ) (rest : List Bool) :
    (∀ i < k, (List.replicate k true ++ false :: rest)[i]? = some true) ∧
    (List.replicate k true ++ false :: rest)[k]? = some false := by
  constructor
  · intro i hi
    rw [List.getElem?_append_left (by simpa using hi)]
    simp [hi]
  · rw [List.getElem?_append_right (by simp)]; simp

theorem rg_ne' {i j : ℕ} (hi : i < NR) (hj : j < NR) (hij : i ≠ j) : rg i ≠ rg j := by
  intro h
  have := congrArg Fin.val h
  rw [rg_val hi, rg_val hj] at this
  exact hij this

theorem inc_self (s : St R) (r : Fin R) :
    (Op.sem x w (.inc r) s).reg r = (s.reg r + 1) % 2 ^ w := by simp [Op.sem, setReg]

theorem inc_ne (s : St R) (r q : Fin R) (h : q ≠ r) :
    (Op.sem x w (.inc r) s).reg q = s.reg q := by simp [Op.sem, setReg, h]

theorem mov_self (s : St R) (r t : Fin R) :
    (Op.sem x w (.mov r t) s).reg r = s.reg t := by simp [Op.sem, setReg]

theorem mov_ne (s : St R) (r t q : Fin R) (h : q ≠ r) :
    (Op.sem x w (.mov r t) s).reg q = s.reg q := by simp [Op.sem, setReg, h]

theorem add_self (s : St R) (r t : Fin R) :
    (Op.sem x w (.add r t) s).reg r = (s.reg r + s.reg t) % 2 ^ w := by simp [Op.sem, setReg]

theorem add_ne (s : St R) (r t q : Fin R) (h : q ≠ r) :
    (Op.sem x w (.add r t) s).reg q = s.reg q := by simp [Op.sem, setReg, h]

theorem dec_self (s : St R) (r : Fin R) :
    (Op.sem x w (.dec r) s).reg r = s.reg r - 1 := by simp [Op.sem, setReg]

theorem dec_ne (s : St R) (r q : Fin R) (h : q ≠ r) :
    (Op.sem x w (.dec r) s).reg q = s.reg q := by simp [Op.sem, setReg, h]

theorem init_reg0 (x τ : List Bool) : (initSt x τ : St NR).reg (rg 0) = x.length + 2 := by
  simp [initSt, rg]

theorem init_regk (x τ : List Bool) (k : ℕ) (hk : 0 < k) (hk' : k < NR) :
    (initSt x τ : St NR).reg (rg k) = 0 := by
  have : (rg k).val ≠ 0 := by rw [rg_val hk']; omega
  show (if (rg k).val = 0 then x.length + 2 else 0) = 0
  rw [if_neg this]

theorem init_regOK (x τ : List Bool) (w : ℕ) (h : x.length + 2 < 2 ^ w) :
    RegOK w (initSt x τ) := by
  intro q
  simp only [initSt]
  split_ifs <;> omega

theorem pow_facts (n : ℕ) : n + 2 < 2 ^ logBudget n ∧ logBudget n ≤ n + 2 ∧ 1 ≤ logBudget n := by
  have h1 : n + 2 < 2 ^ logBudget n := Nat.lt_pow_succ_log_self (by norm_num) _
  refine ⟨h1, ?_, ?_⟩
  · have := Nat.log_lt_self 2 (show n + 2 ≠ 0 by omega)
    unfold logBudget; omega
  · unfold logBudget; omega

theorem ceil_mul_ge (D b : ℕ) (hb : 1 ≤ b) : D ≤ (D + (b - 1)) / b * b := by
  have h1 := Nat.div_add_mod (D + (b - 1)) b
  have h2 := Nat.mod_lt (D + (b - 1)) (show 0 < b by omega)
  rw [Nat.mul_comm] at h1
  omega

theorem encode_shape (I : Instance) (h : I.Valid) :
    ∃ rest : List Bool, I.encode = List.replicate I.depthBound true ++ false :: rest ∧
      4 ≤ rest.length := by
  refine ⟨unary I.gates.length ++ I.gates.flatMap Gate.encode ++ unary I.input.length ++
    I.input ++ unary I.output, ?_, ?_⟩
  · simp [Instance.encode, unary]
  · obtain ⟨ho, _⟩ := h
    simp only [unary, List.length_append, List.length_replicate, List.length_cons,
      List.length_nil]
    omega

theorem add_le_mul' (t₁ t₂ A B : ℕ) (hA : 1 ≤ A) (h1 : t₁ + 1 ≤ B) (h2 : t₂ ≤ A) :
    t₁ + t₂ ≤ B * A := by
  calc t₁ + t₂ ≤ t₁ * A + A := Nat.add_le_add (Nat.le_mul_of_pos_right _ hA) h2
    _ = (t₁ + 1) * A := by ring
    _ ≤ B * A := Nat.mul_le_mul_right _ h1

/-- With `rg 1 = b` and the head just before a run of `D` ones: `rg 2 := ⌈D / b⌉`,
clobbering `rg 4`. -/
def tailProg : Prog NR :=
  .seq (.op .inR) (.seq (countProg (rg 4)) (.seq (.op (.add (rg 4) (rg 1)))
    (.seq (.op (.dec (rg 4))) (divProg (rg 4) (rg 1) (rg 2)))))

theorem tail_spec (s : St NR) (p D b : ℕ) (hih : s.ih = p) (hp : p ≤ x.length)
    (h1 : ∀ i < D, x[p + i]? = some true) (h2 : x[p + D]? ≠ some true)
    (h4 : s.reg (rg 4) = 0) (hb : s.reg (rg 1) = b) (hb1 : 1 ≤ b) (hv : D + b < 2 ^ w) :
    ∃ s' t, Exec x w tailProg s s' t ∧ s'.reg (rg 2) = (D + (b - 1)) / b ∧
      (∀ q, q ≠ rg 2 → q ≠ rg 4 → s'.reg q = s.reg q) ∧ s'.cat = s.cat ∧ s'.out = s.out ∧
      t ≤ 6 * (D + b) + 10 := by
  have h41 : rg 4 ≠ rg 1 := rg_ne' (by norm_num) (by norm_num) (by norm_num)
  have h42 : rg 4 ≠ rg 2 := rg_ne' (by norm_num) (by norm_num) (by norm_num)
  have h12 : rg 1 ≠ rg 2 := rg_ne' (by norm_num) (by norm_num) (by norm_num)
  generalize hs1 : Op.sem x w .inR s = s1
  have a_ih : s1.ih = p + 1 := by
    rw [← hs1]
    show (if s.ih ≤ x.length then s.ih + 1 else s.ih) = _
    rw [hih, if_pos hp]
  have r1 : ∀ q, s1.reg q = s.reg q := by intro q; rw [← hs1]; rfl
  have c1 : s1.cat = s.cat := by rw [← hs1]; rfl
  have o1 : s1.out = s.out := by rw [← hs1]; rfl
  obtain ⟨s2, t2, he2, b2, -, f2, c2, o2, ht2⟩ :=
    countProg_spec (x := x) (w := w) (rg 4) s1 p D a_ih h1 h2 (by rw [r1, h4]; omega)
  rw [r1, h4, Nat.zero_add] at b2
  have e1 : s2.reg (rg 1) = b := by rw [f2 _ h41.symm, r1, hb]
  generalize hs3 : Op.sem x w (.dec (rg 4)) (Op.sem x w (.add (rg 4) (rg 1)) s2) = s3
  have g4 : s3.reg (rg 4) = D + (b - 1) := by
    rw [← hs3, dec_self, add_self, b2, e1, Nat.mod_eq_of_lt hv]
    omega
  have r3 : ∀ q, q ≠ rg 4 → s3.reg q = s2.reg q := by
    intro q hq; rw [← hs3, dec_ne _ _ _ hq, add_ne _ _ _ _ hq]
  have c3 : s3.cat = s2.cat := by rw [← hs3]; rfl
  have o3 : s3.out = s2.out := by rw [← hs3]; rfl
  have g1 : s3.reg (rg 1) = b := by rw [r3 _ h41.symm, e1]
  obtain ⟨s4, t4, he4, b4, f4, -, c4, o4, ht4⟩ :=
    divProg_spec (x := x) (w := w) (rg 4) (rg 1) (rg 2) h42 h12 h41.symm s3
      (by rw [g1]; exact hb1) (by rw [g4]; omega)
  rw [g4, g1] at b4
  rw [g4] at ht4
  subst hs1 hs3
  refine ⟨s4, _, .seq (.op _ _) (.seq he2 (.seq (.op _ _) (.seq (.op _ _) he4))), b4,
    ?_, ?_, ?_, ?_⟩
  · intro q hq2 hq4
    rw [f4 q hq2 hq4, r3 q hq4, f2 q hq4, r1]
  · rw [c4, c3, c2, c1]
  · rw [o4, o3, o2, o1]
  · omega

/-- Setup for the tradeoff program: `rg 1 := b`, `rg 3 := b + 1`, `rg 2 := ⌈D / b⌉`. -/
def setup1 : Prog NR :=
  .seq (.op .inR) (.seq (countProg (rg 1)) (.seq (.op (.mov (rg 3) (rg 1)))
    (.seq (.op (.inc (rg 3))) tailProg)))

theorem setup1_spec (x τ : List Bool) (b D : ℕ) (rest : List Bool)
    (hx : x = List.replicate b true ++ false :: (List.replicate D true ++ false :: rest))
    (hb : 1 ≤ b) (w : ℕ) (hw : x.length + 2 < 2 ^ w) :
    ∃ (s : St NR) (t : ℕ), Exec x w setup1 (initSt x τ) s t ∧
      s.reg (rg 0) = x.length + 2 ∧ s.reg (rg 1) = b ∧ s.reg (rg 2) = (D + (b - 1)) / b ∧
      s.reg (rg 3) = b + 1 ∧ s.cat = τ ∧ s.out = [] ∧ t ≤ 9 * x.length + 16 := by
  have hlen : x.length = b + D + 2 + rest.length := by rw [hx]; simp; omega
  obtain ⟨hb1, hb2⟩ := getElem_rep b (List.replicate D true ++ false :: rest)
  rw [← hx] at hb1 hb2
  obtain ⟨hD1, hD2⟩ := getElem_rep D rest
  have hY : ∀ i, x[b + 1 + i]? = (List.replicate D true ++ false :: rest)[i]? := by
    intro i
    rw [hx, List.getElem?_append_right (by simp; omega)]
    have : b + 1 + i - (List.replicate b true).length = i + 1 := by simp; omega
    rw [this]; rfl
  have h01 : rg 0 ≠ rg 1 := rg_ne' (by norm_num) (by norm_num) (by norm_num)
  have h02 : rg 0 ≠ rg 2 := rg_ne' (by norm_num) (by norm_num) (by norm_num)
  have h03 : rg 0 ≠ rg 3 := rg_ne' (by norm_num) (by norm_num) (by norm_num)
  have h04 : rg 0 ≠ rg 4 := rg_ne' (by norm_num) (by norm_num) (by norm_num)
  have h12 : rg 1 ≠ rg 2 := rg_ne' (by norm_num) (by norm_num) (by norm_num)
  have h13 : rg 1 ≠ rg 3 := rg_ne' (by norm_num) (by norm_num) (by norm_num)
  have h14 : rg 1 ≠ rg 4 := rg_ne' (by norm_num) (by norm_num) (by norm_num)
  have h32 : rg 3 ≠ rg 2 := rg_ne' (by norm_num) (by norm_num) (by norm_num)
  have h34 : rg 3 ≠ rg 4 := rg_ne' (by norm_num) (by norm_num) (by norm_num)
  have z1 : (initSt x τ : St NR).reg (rg 1) = 0 := init_regk x τ 1 (by norm_num) (by norm_num)
  have z4 : (initSt x τ : St NR).reg (rg 4) = 0 := init_regk x τ 4 (by norm_num) (by norm_num)
  have hm : (b + 1) % 2 ^ w = b + 1 := Nat.mod_eq_of_lt (by omega)
  generalize hs1 : Op.sem x w .inR (initSt x τ : St NR) = s1
  have a_ih : s1.ih = 0 + 1 := by rw [← hs1]; simp [Op.sem, initSt]
  have r1 : ∀ q, s1.reg q = (initSt x τ : St NR).reg q := by intro q; rw [← hs1]; rfl
  have c1 : s1.cat = τ := by rw [← hs1]; rfl
  have o1 : s1.out = [] := by rw [← hs1]; rfl
  obtain ⟨s2, t2, he2, b2, i2, f2, c2, o2, ht2⟩ :=
    countProg_spec (x := x) (w := w) (rg 1) s1 0 b a_ih
      (by intro i hi; rw [Nat.zero_add]; exact hb1 i hi)
      (by rw [Nat.zero_add, hb2]; simp) (by rw [r1, z1]; omega)
  rw [r1, z1, Nat.zero_add] at b2
  rw [Nat.zero_add] at i2
  generalize hs3 : Op.sem x w (.inc (rg 3)) (Op.sem x w (.mov (rg 3) (rg 1)) s2) = s3
  have g3 : s3.reg (rg 3) = b + 1 := by
    rw [← hs3, inc_self, mov_self, b2, hm]
  have r3 : ∀ q, q ≠ rg 3 → s3.reg q = s2.reg q := by
    intro q hq; rw [← hs3, inc_ne _ _ _ hq, mov_ne _ _ _ _ hq]
  have i3 : s3.ih = b + 1 := by rw [← hs3]; exact i2
  have c3 : s3.cat = s2.cat := by rw [← hs3]; rfl
  have o3 : s3.out = s2.out := by rw [← hs3]; rfl
  obtain ⟨s4, t4, he4, b4, f4, c4, o4, ht4⟩ :=
    tail_spec (x := x) (w := w) s3 (b + 1) D b i3 (by omega)
      (by intro i hi; rw [hY]; exact hD1 i hi) (by rw [hY, hD2]; simp)
      (by rw [r3 _ h34.symm, f2 _ h14.symm, r1, z4])
      (by rw [r3 _ h13, b2]) hb (by omega)
  subst hs1 hs3
  refine ⟨s4, _, .seq (.op _ _) (.seq he2 (.seq (.op _ _) (.seq (.op _ _) he4))),
    ?_, ?_, b4, ?_, ?_, ?_, ?_⟩
  · rw [f4 _ h02 h04, r3 _ h03, f2 _ h01, r1, init_reg0]
  · rw [f4 _ h12 h14, r3 _ h13, b2]
  · rw [f4 _ h32 h34, g3]
  · rw [c4, c3, c2, c1]
  · rw [o4, o3, o2, o1]
  · omega

theorem setup1_noCat : noCat setup1 := by
  simp [setup1, tailProg, countProg, divProg, noCat, opNoCat]

theorem time1 (n k₀ E t₁ t₂ : ℕ) (hn : 5 ≤ n) (h1 : t₁ ≤ 9 * n + 16)
    (h2 : t₂ ≤ n ^ k₀ * 2 ^ (k₀ * E)) :
    t₁ + t₂ ≤ n ^ (k₀ + 3) * 2 ^ ((k₀ + 3) * E) := by
  have hA : 1 ≤ n ^ k₀ * 2 ^ (k₀ * E) :=
    Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by norm_num))
  have h25 : 5 * 5 * n ≤ n * n * n := Nat.mul_le_mul (Nat.mul_le_mul hn hn) le_rfl
  have h3 : t₁ + 1 ≤ n ^ 3 := by
    have : n ^ 3 = n * n * n := by ring
    omega
  have h4 : 2 ^ (k₀ * E) ≤ 2 ^ ((k₀ + 3) * E) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (by omega))
  calc t₁ + t₂ ≤ n ^ 3 * (n ^ k₀ * 2 ^ (k₀ * E)) := add_le_mul' _ _ _ _ hA h3 h2
    _ = n ^ (k₀ + 3) * 2 ^ (k₀ * E) := by ring
    _ ≤ n ^ (k₀ + 3) * 2 ^ ((k₀ + 3) * E) := Nat.mul_le_mul_left _ h4

theorem wrap1 (x τ : List Bool) (b D : ℕ) (rest : List Bool)
    (hx : x = List.replicate b true ++ false :: (List.replicate D true ++ false :: rest))
    (hb : 1 ≤ b) (hrest : 4 ≤ rest.length) (core : Prog NR) (c₀ k₀ : ℕ) (v : Bool)
    (hc : ∀ (b' L w : ℕ), 1 ≤ b' → D ≤ L * b' →
      c₀ * (logBudget x.length + b' + L * Nat.log 2 (b' + 2)) ≤ w →
      ∀ s : St NR, RegOK w s → s.reg (rg 0) = x.length + 2 → s.reg (rg 1) = b' →
        s.reg (rg 2) = L → s.reg (rg 3) = b + 1 → s.ih ≤ x.length + 1 →
        s.ch = 0 → (L + 1) * x.length ^ k₀ * 2 ^ (k₀ * b') ≤ s.cat.length →
        Terminates x w core s (fun s' => s'.cat = s.cat ∧ s'.out = s.out ++ [v])
          (x.length ^ k₀ * 2 ^ (k₀ * (b' + L * Nat.log 2 (b' + 2)))))
    (hτ : ((D + (b - 1)) / b + 1) * x.length ^ (k₀ + 3) * 2 ^ ((k₀ + 3) * b) ≤ τ.length) :
    ∃ (s' : St NR) (t : ℕ),
      Exec x ((c₀ + 1) * (logBudget x.length + b + (D + (b - 1)) / b * Nat.log 2 (b + 2)))
        (.seq setup1 core) (initSt x τ) s' t ∧ s'.cat = τ ∧ s'.out = [v] ∧
      t ≤ x.length ^ (k₀ + 3) *
        2 ^ ((k₀ + 3) * (b + (D + (b - 1)) / b * Nat.log 2 (b + 2))) := by
  have hlen : x.length = b + D + 2 + rest.length := by rw [hx]; simp; omega
  have hn : 5 ≤ x.length := by omega
  obtain ⟨hp1, hp2, hp3⟩ := pow_facts x.length
  have hDL := ceil_mul_ge D b hb
  have hWle : logBudget x.length ≤
      (c₀ + 1) * (logBudget x.length + b + (D + (b - 1)) / b * Nat.log 2 (b + 2)) :=
    le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
  have hcw : c₀ * (logBudget x.length + b + (D + (b - 1)) / b * Nat.log 2 (b + 2)) ≤
      (c₀ + 1) * (logBudget x.length + b + (D + (b - 1)) / b * Nat.log 2 (b + 2)) :=
    Nat.mul_le_mul_right _ (by omega)
  generalize (c₀ + 1) * (logBudget x.length + b + (D + (b - 1)) / b * Nat.log 2 (b + 2)) = w
    at hWle hcw ⊢
  have hpw : 2 ^ logBudget x.length ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hWle
  obtain ⟨s₁, t₁, he₁, r0, r1, r2, r3, hcat, hout, ht₁⟩ :=
    setup1_spec x τ b D rest hx hb w (by omega)
  have hok : RegOK w s₁ := he₁.regOK (init_regOK x τ w (by omega))
  have hh := he₁.heads (show (initSt x τ : St NR).ih ≤ x.length + 1 by simp [initSt])
    (show (initSt x τ : St NR).ch ≤ (initSt x τ : St NR).cat.length by simp [initSt])
  have hch : s₁.ch = 0 := by rw [exec_ch_eq he₁ setup1_noCat]; rfl
  have htape : ((D + (b - 1)) / b + 1) * x.length ^ k₀ * 2 ^ (k₀ * b) ≤ s₁.cat.length := by
    rw [hcat]
    refine le_trans ?_ hτ
    exact Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))
      (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (by omega)))
  obtain ⟨s', t₂, he₂, ⟨hc', ho'⟩, ht₂⟩ :=
    hc b ((D + (b - 1)) / b) w hb hDL hcw s₁ hok r0 r1 r2 r3 hh.1 hch htape
  refine ⟨s', t₁ + t₂, .seq he₁ he₂, by rw [hc', hcat], by rw [ho', hout]; rfl, ?_⟩
  exact time1 _ k₀ _ t₁ t₂ hn ht₁ ht₂

end CatalyticNC2.SolProgTradeoff

open CatalyticNC2.SolProgTradeoff in
theorem solution :
    ∃ (R c k : ℕ) (P : CatalyticMatching.Impl.Prog R), 1 ≤ R ∧ 1 ≤ c ∧
      ∀ (b : ℕ) (I : Instance), I.Valid → 1 ≤ b → b ≤ I.depthBound →
        let x : List Bool := unary b ++ I.encode
        let n : ℕ := x.length
        let L : ℕ := (I.depthBound + (b - 1)) / b
        ∀ τ : List Bool, (L + 1) * n ^ k * 2 ^ (k * b) ≤ τ.length →
          ∃ (s' : CatalyticMatching.Impl.St R) (t : ℕ),
            CatalyticMatching.Impl.Exec x
              (c * (CatalyticMatching.General.logBudget n + b + L * Nat.log 2 (b + 2))) P
              (CatalyticMatching.Impl.initSt x τ) s' t ∧
            s'.cat = τ ∧ s'.out = [I.value] ∧
            t ≤ n ^ k * 2 ^ (k * (b + L * Nat.log 2 (b + 2))) := by
  obtain ⟨core, c₀, k₀, hcore⟩ := l1_core_home
  refine ⟨NR, c₀ + 1, k₀ + 3, .seq setup1 core, by norm_num, by omega, ?_⟩
  intro b I hI hb hbD
  dsimp only
  intro τ hτ
  obtain ⟨rest, hxI, hrest⟩ := encode_shape I hI
  have hc := hcore (unary b) I hI
  have hpre : (unary b).length = b + 1 := by simp [unary]
  rw [hpre] at hc
  exact wrap1 (unary b ++ I.encode) τ b I.depthBound rest (by rw [hxI]; simp [unary]) hb hrest
    core c₀ k₀ I.value hc hτ
