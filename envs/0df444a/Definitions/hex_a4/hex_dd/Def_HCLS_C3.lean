-- Prove2me | Definitions.hex_a4.hex_dd.Def_HCLS_C3
-- name    : HCLS_C3
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T12:40:39.275289+00:00
-- url     : https://prove2.me/theorems/a4dd59d9-9de5-5899-a977-b65357b70865
-- title:
--   HCLS library C3: parameter initialization
-- statement:
--   Library unit for the hard-core local sampler (simplified rational factory): verified machine code computing, from the degree bound and the fugacity's numerator and denominator, the grid exponent, unfolding height, residual scale and frame size used by the sampler.
-- source:
--   Library for: Thomas Chen, Perfect Local Sampling and Subquadratic Counting below the Hard-Core Uniqueness Threshold, STOC 2027 submission #462, Theorem 1 (simplified rational-coefficient factory).

import Definitions.hex_91.hex_4e.Def_HCLS_B2

section
namespace HCLS
open HardCoreLocalSampling.Local

section InitMath

theorem init_ceil_eq (p q : ℕ) (hq : 0 < q) : ⌈((p : ℚ) / q)⌉₊ = (p + q - 1) / q := by
  apply le_antisymm
  · rw [Nat.ceil_le]
    rw [div_le_iff₀ (by exact_mod_cast hq)]
    have h2 : p ≤ (p + q - 1) / q * q := by
      have e1 := Nat.div_add_mod (p + q - 1) q
      have e2 := Nat.mod_lt (p + q - 1) hq
      rw [Nat.mul_comm] at e1
      omega
    exact_mod_cast h2
  · rcases Nat.eq_zero_or_pos ((p + q - 1) / q) with h0 | hpos
    · rw [h0]; exact Nat.zero_le _
    · have hm : (p + q - 1) / q * q ≤ p + q - 1 := Nat.div_mul_le_self _ _
      have hq2 : q ≤ (p + q - 1) / q * q := Nat.le_mul_of_pos_left q hpos
      have h3 : ((p + q - 1) / q - 1) * q < p := by
        rw [Nat.sub_mul, one_mul]; omega
      have : (((p + q - 1) / q - 1 : ℕ) : ℚ) < (p : ℚ) / q := by
        rw [lt_div_iff₀ (by exact_mod_cast hq)]; exact_mod_cast h3
      have := Nat.lt_ceil.mpr this
      omega

def initGN (Δ a b : ℕ) : ℕ := b * (Δ - 1) ^ (Δ - 1) - a * (Δ - 2) ^ Δ
def initGD (Δ a b : ℕ) : ℕ := 2 * (Δ - 1) ^ (Δ - 1) * (a + b)
def initRN (Δ a b : ℕ) : ℕ := a * b ^ (Δ - 1)
def initRD (Δ a b : ℕ) : ℕ := (a + b) ^ Δ
def initDN (Δ a b : ℕ) : ℕ := initGN Δ a b * etaN Δ a b * initRN Δ a b
def initDD (Δ a b : ℕ) : ℕ := initGD Δ a b * etaD Δ a b * initRD Δ a b * 8
def initYN (Δ a b : ℕ) : ℕ := initDN Δ a b * b
def initYD (Δ a b : ℕ) : ℕ := initDD Δ a b * (2 * (b + 2 * a))
def initHnum (Δ a b : ℕ) : ℕ := 2 * (a + b) * initYD Δ a b * initGD Δ a b
def initHden (Δ a b : ℕ) : ℕ := b * initYN Δ a b * initGN Δ a b
def initKnum (Δ a b : ℕ) : ℕ := 2 * initYD Δ a b * initGD Δ a b * initRD Δ a b
def initKden (Δ a b : ℕ) : ℕ := initYN Δ a b * initGN Δ a b * initRN Δ a b

theorem init_lam (lam : ℚ) (hl : 0 < lam) :
    0 < lam.num.toNat ∧ 0 < lam.den ∧ lam = (lam.num.toNat : ℚ) / lam.den := by
  have hn : 0 < lam.num := Rat.num_pos.mpr hl
  refine ⟨by omega, lam.den_pos, ?_⟩
  have : ((lam.num.toNat : ℕ) : ℚ) = (lam.num : ℚ) := by
    have h := Int.toNat_of_nonneg hn.le
    exact_mod_cast h
  rw [this]; exact (Rat.num_div_den lam).symm

theorem init_math_ab (Δ : ℕ) (lam : ℚ) (hs : Standing Δ lam) (a b : ℕ)
    (had : a = lam.num.toNat) (hbd : b = lam.den) :
    0 < initKden Δ a b ∧ 0 < initHden Δ a b ∧
    kP Δ lam = (initKnum Δ a b + initKden Δ a b - 1) / initKden Δ a b + 1 ∧
    hP Δ lam = (initHnum Δ a b + initHden Δ a b - 1) / initHden Δ a b + 1 := by
  obtain ⟨hΔ, hl, hlc⟩ := hs
  obtain ⟨ha, hb, hlam⟩ := init_lam lam hl
  rw [← had] at ha; rw [← hbd] at hb; rw [← had, ← hbd] at hlam
  obtain ⟨P, hP'⟩ : ∃ P, P = (Δ - 1) ^ (Δ - 1) := ⟨_, rfl⟩
  obtain ⟨Q, hQ'⟩ : ∃ Q, Q = (Δ - 2) ^ Δ := ⟨_, rfl⟩
  have hPpos : 0 < P := by rw [hP']; exact pow_pos (by omega) _
  have hQpos : 0 < Q := by rw [hQ']; exact pow_pos (by omega) _

  have hlt : a * Q < b * P := by
    have h1 : (a : ℚ) / b < (P : ℚ) / Q := by
      rw [← hlam]; unfold criticalFugacity at hlc
      simpa [hP', hQ', Nat.cast_pow] using hlc
    rw [div_lt_div_iff₀ (by exact_mod_cast hb) (by exact_mod_cast hQpos)] at h1
    have h2 : a * Q < P * b := by exact_mod_cast h1
    linarith [Nat.mul_comm P b]
  have hgN : (initGN Δ a b : ℚ) = b * P - a * Q := by
    unfold initGN; rw [← hP', ← hQ', Nat.cast_sub hlt.le]; push_cast; ring
  have hgNpos : 0 < initGN Δ a b := by unfold initGN; rw [← hP', ← hQ']; omega
  have hgDpos : 0 < initGD Δ a b := by
    unfold initGD; rw [← hP']; exact Nat.mul_pos (Nat.mul_pos (by norm_num) hPpos) (by omega)
  have hRNpos : 0 < initRN Δ a b := by unfold initRN; positivity
  have hRDpos : 0 < initRD Δ a b := by unfold initRD; positivity
  have hENpos : 0 < etaN Δ a b := by
    have : etaN Δ a b = initGN Δ a b * initRN Δ a b * b := rfl
    rw [this]; exact Nat.mul_pos (Nat.mul_pos hgNpos hRNpos) hb
  have hEDpos : 0 < etaD Δ a b := by unfold etaD; positivity
  have hDNpos : 0 < initDN Δ a b := by unfold initDN; positivity
  have hDDpos : 0 < initDD Δ a b := by unfold initDD; positivity
  have hYNpos : 0 < initYN Δ a b := by unfold initYN; positivity
  have hYDpos : 0 < initYD Δ a b := by unfold initYD; positivity
  have hKden : 0 < initKden Δ a b := by unfold initKden; positivity
  have hHden : 0 < initHden Δ a b := by unfold initHden; positivity
  have hPq : (0 : ℚ) < P := by exact_mod_cast hPpos
  have hQq : (0 : ℚ) < Q := by exact_mod_cast hQpos
  have haq : (0 : ℚ) < a := by exact_mod_cast ha
  have hbq : (0 : ℚ) < b := by exact_mod_cast hb

  have eg : gQ Δ lam = (initGN Δ a b : ℚ) / initGD Δ a b := by
    have hlcq : lcQ Δ = (P : ℚ) / Q := by
      simp only [lcQ, criticalFugacity, hP', hQ', Nat.cast_pow]
    unfold gQ rhobQ rho2Q
    rw [hlcq, hgN, hlam]; unfold initGD; rw [← hP']
    push_cast
    field_simp
    ring
  have eR : RloQ Δ lam = (initRN Δ a b : ℚ) / initRD Δ a b := by
    unfold RloQ initRN initRD
    have : (b : ℚ) ^ Δ = b ^ (Δ - 1) * b := by
      rw [← pow_succ]; congr 1; omega
    have h1 : (1 : ℚ) + a / b = (a + b) / b := by field_simp; ring
    rw [hlam, h1, div_pow, this]
    push_cast
    field_simp
  have ee : etaQ Δ lam = (etaN Δ a b : ℚ) / etaD Δ a b := by
    unfold etaQ; rw [eg, eR]
    have e3 : (etaN Δ a b : ℚ) = initGN Δ a b * initRN Δ a b * b := by
      unfold etaN initGN initRN; push_cast; ring
    have e4 : (etaD Δ a b : ℚ) = initGD Δ a b * initRD Δ a b * (64 * Δ * (a + b)) := by
      unfold etaD initGD initRD; push_cast; ring
    rw [e3, e4, hlam]
    field_simp
    try ring
  have ed : deltaQ Δ lam = (initDN Δ a b : ℚ) / initDD Δ a b := by
    unfold deltaQ; rw [eg, ee, eR]; unfold initDN initDD; push_cast; field_simp; try ring
  have ey : deltaYQ Δ lam = (initYN Δ a b : ℚ) / initYD Δ a b := by
    unfold deltaYQ; rw [ed, hlam]; unfold initYN initYD; push_cast; field_simp; try ring
  have hgNq : (0 : ℚ) < initGN Δ a b := by exact_mod_cast hgNpos
  have hgDq : (0 : ℚ) < initGD Δ a b := by exact_mod_cast hgDpos
  have hRNq : (0 : ℚ) < initRN Δ a b := by exact_mod_cast hRNpos
  have hRDq : (0 : ℚ) < initRD Δ a b := by exact_mod_cast hRDpos
  have hYNq : (0 : ℚ) < initYN Δ a b := by exact_mod_cast hYNpos
  have hYDq : (0 : ℚ) < initYD Δ a b := by exact_mod_cast hYDpos
  refine ⟨hKden, hHden, ?_, ?_⟩
  · unfold kP
    rw [← init_ceil_eq _ _ hKden]
    congr 2
    rw [ey, eg, eR]; unfold initKnum initKden; push_cast
    field_simp
    try ring
  · unfold hP
    rw [← init_ceil_eq _ _ hHden]
    congr 2
    rw [ey, eg, hlam]; unfold initHnum initHden; push_cast
    field_simp
    try ring

theorem init_math (Δ : ℕ) (lam : ℚ) (hs : Standing Δ lam) :
    0 < initKden Δ lam.num.toNat lam.den ∧ 0 < initHden Δ lam.num.toNat lam.den ∧
    kP Δ lam = (initKnum Δ lam.num.toNat lam.den + initKden Δ lam.num.toNat lam.den - 1) /
      initKden Δ lam.num.toNat lam.den + 1 ∧
    hP Δ lam = (initHnum Δ lam.num.toNat lam.den + initHden Δ lam.num.toNat lam.den - 1) /
      initHden Δ lam.num.toNat lam.den + 1 :=
  init_math_ab Δ lam hs _ _ rfl rfl

end InitMath

section NProg

def initNR (c c' : Config) (N' : ℕ → ℕ) (w : ℕ) : Prop :=
  c'.N = N' ∧ c'.word = c.word + w ∧ c'.bit = c.bit + w ∧ c'.L = c.L ∧ c'.A = c.A ∧
    c'.Lm = c.Lm ∧ c'.Nm = c.Nm ∧ c'.Am = c.Am ∧ c'.result = c.result

def InitNP (S : Stmt) (F : (ℕ → ℕ) → (ℕ → ℕ)) (W : (ℕ → ℕ) → ℕ) : Prop :=
  ∀ (O : Oracle) (ξ : ℕ → ℕ → Bool) (c : Config), ∃ c', DExec O ξ S c c' ∧ initNR c c' (F c.N) (W c.N)

theorem init_np_ins (i : Instr) (hi : ∀ d, i ≠ .flip d) (F : (ℕ → ℕ) → (ℕ → ℕ)) (W : (ℕ → ℕ) → ℕ)
    (h : ∀ O ξ c, exec O (fun _ => false) ξ c i =
      ({ c with N := F c.N } : Config).next.charge (W c.N) (W c.N)) : InitNP (.ins i) F W := by
  intro O ξ c
  refine ⟨_, DExec.ins i c hi, ?_⟩
  rw [h]
  simp [initNR, Config.next, Config.charge]

theorem init_np_nconst (d v : ℕ) :
    InitNP (.ins (.nconst d v)) (fun N => Function.update N d v) (fun _ => 1 + sz v) :=
  init_np_ins _ (by intro _ h; cases h) _ _ (fun _ _ _ => rfl)

theorem init_np_add (d x y : ℕ) :
    InitNP (.ins (.add d x y)) (fun N => Function.update N d (N x + N y))
      (fun N => 1 + sz (N x) + sz (N y) + sz (N x + N y)) :=
  init_np_ins _ (by intro _ h; cases h) _ _ (fun _ _ _ => rfl)

theorem init_np_sub (d x y : ℕ) :
    InitNP (.ins (.sub d x y)) (fun N => Function.update N d (N x - N y))
      (fun N => 1 + sz (N x) + sz (N y) + sz (N x - N y)) :=
  init_np_ins _ (by intro _ h; cases h) _ _ (fun _ _ _ => rfl)

theorem init_np_mul (d x y : ℕ) :
    InitNP (.ins (.mul d x y)) (fun N => Function.update N d (N x * N y))
      (fun N => 1 + (sz (N x) + 1) * (sz (N y) + 1)) :=
  init_np_ins _ (by intro _ h; cases h) _ _ (fun _ _ _ => rfl)

theorem init_np_div (d x y : ℕ) :
    InitNP (.ins (.div d x y)) (fun N => Function.update N d (N x / N y))
      (fun N => 1 + (sz (N x) + 1) * (sz (N y) + 1)) :=
  init_np_ins _ (by intro _ h; cases h) _ _ (fun _ _ _ => rfl)

theorem init_np_ncopy (d x : ℕ) :
    InitNP (.ins (.ncopy d x)) (fun N => Function.update N d (N x)) (fun N => 1 + sz (N x)) :=
  init_np_ins _ (by intro _ h; cases h) _ _ (fun _ _ _ => rfl)

theorem init_np_skip : InitNP .skip (fun N => N) (fun _ => 0) := by
  intro O ξ c
  exact ⟨c, DExec.skip c, by simp [initNR]⟩

theorem init_np_seq {s t : Stmt} {F1 F2 : (ℕ → ℕ) → (ℕ → ℕ)} {W1 W2 : (ℕ → ℕ) → ℕ}
    (h1 : InitNP s F1 W1) (h2 : InitNP t F2 W2) :
    InitNP (.seq s t) (fun N => F2 (F1 N)) (fun N => W1 N + W2 (F1 N)) := by
  intro O ξ c
  obtain ⟨c1, hd1, e1, w1, b1, l1, a1, lm1, nm1, am1, r1⟩ := h1 O ξ c
  obtain ⟨c2, hd2, e2, w2, b2, l2, a2, lm2, nm2, am2, r2⟩ := h2 O ξ c1
  refine ⟨c2, DExec.seq s t c c1 c2 hd1 hd2, ?_⟩
  rw [e1] at e2 w2 b2
  refine ⟨e2, ?_, ?_, l2.trans l1, a2.trans a1, lm2.trans lm1, nm2.trans nm1, am2.trans am1,
    r2.trans r1⟩
  · show c2.word = c.word + (W1 c.N + W2 (F1 c.N)); omega
  · show c2.bit = c.bit + (W1 c.N + W2 (F1 c.N)); omega

def initPowLoop (z o d x cnt : ℕ) : Stmt :=
  .loop (.njlt z cnt) (.seq (.ins (.mul d d x)) (.ins (.sub cnt cnt o)))

def initPowW (d x : ℕ) : ℕ → ℕ
  | 0 => 2
  | m + 1 => (1 + sz (m + 1)) + ((1 + (sz d + 1) * (sz x + 1)) + (1 + sz (m + 1) + sz 1 + sz m)) +
      1 + initPowW (d * x) x m

theorem init_powLoop (z o d x cnt : ℕ) (hzd : z ≠ d) (hzc : z ≠ cnt) (hod : o ≠ d) (hoc : o ≠ cnt)
    (hxd : x ≠ d) (hxc : x ≠ cnt) (hdc : d ≠ cnt) (O : Oracle) (ξ : ℕ → ℕ → Bool) :
    ∀ m (c : Config), c.N cnt = m → c.N z = 0 → c.N o = 1 →
      ∃ c', DExec O ξ (initPowLoop z o d x cnt) c c' ∧
        initNR c c' (Function.update (Function.update c.N d (c.N d * c.N x ^ m)) cnt 0)
          (initPowW (c.N d) (c.N x) m) := by
  intro m
  induction m with
  | zero =>
    intro c hc hz ho
    refine ⟨_, DExec.loopF _ _ c (by simp [Cond.holds, hz, hc]), ?_⟩
    refine ⟨?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · simp only [jmpC, Cond.after, Config.charge, pow_zero, mul_one, Function.update_eq_self]
      rw [← hc, Function.update_eq_self]
    · simp [jmpC, Cond.after, Config.charge, Cond.cw, hz, hc, initPowW]
    · simp [jmpC, Cond.after, Config.charge, Cond.cb, hz, hc, initPowW]
  | succ m ih =>
    intro c hc hz ho
    have hb := init_np_seq (init_np_mul d d x) (init_np_sub cnt cnt o) O ξ
      ((Cond.njlt z cnt).after c)
    obtain ⟨c1, hd1, e1, w1, b1, l1, a1, lm1, nm1, am1, r1⟩ := hb
    simp only [Cond.after, Config.charge] at e1 w1 b1 l1 a1 lm1 nm1 am1 r1
    have hu1 : Function.update c.N d (c.N d * c.N x) cnt = m + 1 := by
      rw [Function.update_of_ne hdc.symm, hc]
    have hu2 : Function.update c.N d (c.N d * c.N x) o = 1 := by
      rw [Function.update_of_ne hod, ho]
    rw [hu1, hu2] at e1 w1 b1
    simp only [Cond.cw, Cond.cb, hz, hc, Nat.add_sub_cancel] at e1 w1 b1
    have hc1 : (jmpC c1).N cnt = m := by
      simp [jmpC, Config.charge, e1]
    have hz1 : (jmpC c1).N z = 0 := by
      simp [jmpC, Config.charge, e1, Function.update_apply, hz, hzd, hzc]
    have ho1 : (jmpC c1).N o = 1 := by
      simp [jmpC, Config.charge, e1, Function.update_apply, ho, hod, hoc]
    obtain ⟨c2, hd2, e2, w2, b2, l2, a2, lm2, nm2, am2, r2⟩ := ih (jmpC c1) hc1 hz1 ho1
    refine ⟨c2, DExec.loopT _ _ c c1 c2 (by simp [Cond.holds, hz, hc]) hd1 hd2, ?_⟩
    have hd1' : (jmpC c1).N d = c.N d * c.N x := by
      simp [jmpC, Config.charge, e1, Function.update_apply, hdc]
    have hx1' : (jmpC c1).N x = c.N x := by
      simp [jmpC, Config.charge, e1, Function.update_apply, hxd, hxc]
    rw [hd1', hx1'] at e2 w2 b2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [e2]; funext r
      simp only [jmpC, Config.charge, e1, Function.update_apply]
      by_cases h1 : r = cnt
      · simp [h1]
      · by_cases h2 : r = d
        · subst h2; simp [h1]; ring
        · simp [h1, h2]
    · rw [w2]; simp only [jmpC, Config.charge, w1, initPowW, Nat.size_zero]; ring
    · rw [b2]; simp only [jmpC, Config.charge, b1, initPowW, Nat.size_zero]; ring
    · rw [l2]; simp [jmpC, Config.charge, l1]
    · rw [a2]; simp [jmpC, Config.charge, a1]
    · rw [lm2]; simp [jmpC, Config.charge, lm1]
    · rw [nm2]; simp [jmpC, Config.charge, nm1]
    · rw [am2]; simp [jmpC, Config.charge, am1]
    · rw [r2]; simp [jmpC, Config.charge, r1]

def initPow (d x e : ℕ) : Stmt :=
  .seq (.ins (.nconst 1130 0)) (.seq (.ins (.nconst 1131 1)) (.seq (.ins (.nconst d 1))
    (.seq (.ins (.ncopy 1132 e)) (initPowLoop 1130 1131 d x 1132))))

theorem init_np_pow (d x e : ℕ) (h1 : d ≠ 1130) (h2 : d ≠ 1131) (h3 : d ≠ 1132) (h4 : x ≠ 1130)
    (h5 : x ≠ 1131) (h6 : x ≠ 1132) (h7 : x ≠ d) (h8 : e ≠ 1130) (h9 : e ≠ 1131) (h10 : e ≠ d) :
    InitNP (initPow d x e)
      (fun N => Function.update (Function.update (Function.update (Function.update N 1130 0) 1131 1)
        d (N x ^ N e)) 1132 0)
      (fun N => 1 + sz 0 + (1 + sz 1) + (1 + sz 1) + (1 + sz (N e)) + initPowW 1 (N x) (N e)) := by
  intro O ξ c
  obtain ⟨c4, hd4, e4, w4, b4, l4, a4, lm4, nm4, am4, r4⟩ :=
    init_np_seq (init_np_nconst 1130 0) (init_np_seq (init_np_nconst 1131 1)
      (init_np_seq (init_np_nconst d 1) (init_np_ncopy 1132 e))) O ξ c
  have q1 : c4.N 1132 = c.N e := by rw [e4]; simp [Function.update_apply, h8, h9, h10]
  have q2 : c4.N 1130 = 0 := by rw [e4]; simp [Function.update_apply, h1, Ne.symm h1]
  have q3 : c4.N 1131 = 1 := by rw [e4]; simp [Function.update_apply, h2, Ne.symm h2]
  obtain ⟨c5, hd5, e5, w5, b5, l5, a5, lm5, nm5, am5, r5⟩ :=
    init_powLoop 1130 1131 d x 1132 h1.symm (by decide) h2.symm (by decide) h7 h6 h3 O ξ (c.N e) c4
      q1 q2 q3
  have q4 : c4.N d = 1 := by rw [e4]; simp [Function.update_apply, h3, Ne.symm h3]
  have q5 : c4.N x = c.N x := by rw [e4]; simp [Function.update_apply, h4, h5, h6, h7]
  rw [q4, q5] at e5 w5 b5

  have hseq : DExec O ξ (initPow d x e) c c5 := by
    obtain ⟨d1, d2⟩ : True ∧ True := ⟨trivial, trivial⟩
    cases hd4 with
    | seq _ _ _ c1 _ hA hB =>
      cases hB with
      | seq _ _ _ c2 _ hC hD =>
        cases hD with
        | seq _ _ _ c3 _ hE hF =>
          exact DExec.seq _ _ _ _ _ hA (DExec.seq _ _ _ _ _ hC (DExec.seq _ _ _ _ _ hE
            (DExec.seq _ _ _ _ _ hF hd5)))
  refine ⟨c5, hseq, ?_, ?_, ?_, l5.trans l4, a5.trans a4, lm5.trans lm4, nm5.trans nm4,
    am5.trans am4, r5.trans r4⟩
  · rw [e5, e4]; funext r; simp only [Function.update_apply]
    split_ifs <;> simp_all
  · rw [w5, w4]; simp only [Function.update_apply]; simp [h8, h9, h10]; omega
  · rw [b5, b4]; simp only [Function.update_apply]; simp [h8, h9, h10]; omega

def initSq : List Stmt → Stmt
  | [] => .skip
  | s :: l => .seq s (initSq l)

end NProg

def initCode : Stmt := initSq [
  .ins (.nconst 0 0),
  .ins (.nconst 14 1),
  .ins (.add 1100 2 3),
  .ins (.sub 1101 1 14),
  .ins (.sub 1102 1101 14),
  initPow 1103 1101 1101,
  initPow 1104 1102 1,
  .ins (.mul 1105 3 1103),
  .ins (.mul 1106 2 1104),
  .ins (.sub 1107 1105 1106),
  .ins (.nconst 1121 2),
  .ins (.mul 1108 1121 1103),
  .ins (.mul 1108 1108 1100),
  initPow 1119 3 1101,
  .ins (.mul 1109 2 1119),
  initPow 1110 1100 1,
  .ins (.mul 7 1107 1109),
  .ins (.mul 7 7 3),
  .ins (.nconst 1122 64),
  .ins (.mul 1123 1122 1),
  .ins (.mul 1123 1123 1100),
  .ins (.mul 8 1108 1110),
  .ins (.mul 8 8 1123),
  .ins (.mul 1111 1107 7),
  .ins (.mul 1111 1111 1109),
  .ins (.mul 1112 1108 8),
  .ins (.mul 1112 1112 1110),
  .ins (.nconst 1124 8),
  .ins (.mul 1112 1112 1124),
  .ins (.mul 1113 1111 3),
  .ins (.mul 1125 1121 2),
  .ins (.add 1125 3 1125),
  .ins (.mul 1125 1121 1125),
  .ins (.mul 1114 1112 1125),
  .ins (.mul 1115 1121 1100),
  .ins (.mul 1115 1115 1114),
  .ins (.mul 1115 1115 1108),
  .ins (.mul 1116 3 1113),
  .ins (.mul 1116 1116 1107),
  .ins (.mul 1117 1121 1114),
  .ins (.mul 1117 1117 1108),
  .ins (.mul 1117 1117 1110),
  .ins (.mul 1118 1113 1107),
  .ins (.mul 1118 1118 1109),
  .ins (.add 1126 1115 1116),
  .ins (.sub 1126 1126 14),
  .ins (.div 6 1126 1116),
  .ins (.add 6 6 14),
  .ins (.add 1126 1117 1118),
  .ins (.sub 1126 1126 14),
  .ins (.div 4 1126 1118),
  .ins (.add 4 4 14),
  .ins (.sub 15 6 14),
  initPow 5 1121 4,
  .ins (.nconst 1127 4),
  .ins (.mul 9 1127 1),
  .ins (.add 9 9 1124)]

theorem initCode_WF : initCode.WF = true := by rfl

def initV3 (Δ a b : ℕ) : ℕ := (a) + (b)
def initV4 (Δ a b : ℕ) : ℕ := (Δ) - (1)
def initV5 (Δ a b : ℕ) : ℕ := Δ - 2
def initV6 (Δ a b : ℕ) : ℕ := initV4 Δ a b ^ initV4 Δ a b
def initV7 (Δ a b : ℕ) : ℕ := initV5 Δ a b ^ Δ
def initV8 (Δ a b : ℕ) : ℕ := (b) * (initV6 Δ a b)
def initV9 (Δ a b : ℕ) : ℕ := (a) * (initV7 Δ a b)
def initV10 (Δ a b : ℕ) : ℕ := (initV8 Δ a b) - (initV9 Δ a b)
def initV12 (Δ a b : ℕ) : ℕ := (2) * (initV6 Δ a b)
def initV13 (Δ a b : ℕ) : ℕ := (initV12 Δ a b) * (initV3 Δ a b)
def initV14 (Δ a b : ℕ) : ℕ := b ^ initV4 Δ a b
def initV15 (Δ a b : ℕ) : ℕ := (a) * (initV14 Δ a b)
def initV16 (Δ a b : ℕ) : ℕ := initV3 Δ a b ^ Δ
def initV17 (Δ a b : ℕ) : ℕ := (initV10 Δ a b) * (initV15 Δ a b)
def initV18 (Δ a b : ℕ) : ℕ := (initV17 Δ a b) * (b)
def initV20 (Δ a b : ℕ) : ℕ := (64) * (Δ)
def initV21 (Δ a b : ℕ) : ℕ := (initV20 Δ a b) * (initV3 Δ a b)
def initV22 (Δ a b : ℕ) : ℕ := (initV13 Δ a b) * (initV16 Δ a b)
def initV23 (Δ a b : ℕ) : ℕ := (initV22 Δ a b) * (initV21 Δ a b)
def initV24 (Δ a b : ℕ) : ℕ := (initV10 Δ a b) * (initV18 Δ a b)
def initV25 (Δ a b : ℕ) : ℕ := (initV24 Δ a b) * (initV15 Δ a b)
def initV26 (Δ a b : ℕ) : ℕ := (initV13 Δ a b) * (initV23 Δ a b)
def initV27 (Δ a b : ℕ) : ℕ := (initV26 Δ a b) * (initV16 Δ a b)
def initV29 (Δ a b : ℕ) : ℕ := (initV27 Δ a b) * (8)
def initV30 (Δ a b : ℕ) : ℕ := (initV25 Δ a b) * (b)
def initV31 (Δ a b : ℕ) : ℕ := (2) * (a)
def initV32 (Δ a b : ℕ) : ℕ := (b) + (initV31 Δ a b)
def initV33 (Δ a b : ℕ) : ℕ := (2) * (initV32 Δ a b)
def initV34 (Δ a b : ℕ) : ℕ := (initV29 Δ a b) * (initV33 Δ a b)
def initV35 (Δ a b : ℕ) : ℕ := (2) * (initV3 Δ a b)
def initV36 (Δ a b : ℕ) : ℕ := (initV35 Δ a b) * (initV34 Δ a b)
def initV37 (Δ a b : ℕ) : ℕ := (initV36 Δ a b) * (initV13 Δ a b)
def initV38 (Δ a b : ℕ) : ℕ := (b) * (initV30 Δ a b)
def initV39 (Δ a b : ℕ) : ℕ := (initV38 Δ a b) * (initV10 Δ a b)
def initV40 (Δ a b : ℕ) : ℕ := (2) * (initV34 Δ a b)
def initV41 (Δ a b : ℕ) : ℕ := (initV40 Δ a b) * (initV13 Δ a b)
def initV42 (Δ a b : ℕ) : ℕ := (initV41 Δ a b) * (initV16 Δ a b)
def initV43 (Δ a b : ℕ) : ℕ := (initV30 Δ a b) * (initV10 Δ a b)
def initV44 (Δ a b : ℕ) : ℕ := (initV43 Δ a b) * (initV15 Δ a b)
def initV45 (Δ a b : ℕ) : ℕ := (initV37 Δ a b) + (initV39 Δ a b)
def initV46 (Δ a b : ℕ) : ℕ := (initV45 Δ a b) - (1)
def initV47 (Δ a b : ℕ) : ℕ := (initV46 Δ a b) / (initV39 Δ a b)
def initV48 (Δ a b : ℕ) : ℕ := (initV47 Δ a b) + (1)
def initV49 (Δ a b : ℕ) : ℕ := (initV42 Δ a b) + (initV44 Δ a b)
def initV50 (Δ a b : ℕ) : ℕ := (initV49 Δ a b) - (1)
def initV51 (Δ a b : ℕ) : ℕ := (initV50 Δ a b) / (initV44 Δ a b)
def initV52 (Δ a b : ℕ) : ℕ := (initV51 Δ a b) + (1)
def initV53 (Δ a b : ℕ) : ℕ := (initV48 Δ a b) - (1)
def initV54 (Δ a b : ℕ) : ℕ := 2 ^ initV52 Δ a b
def initV56 (Δ a b : ℕ) : ℕ := (4) * (Δ)
def initV57 (Δ a b : ℕ) : ℕ := (initV56 Δ a b) + (8)

def initC1 (Δ a b : ℕ) : ℕ := 1 + sz 0
def initC2 (Δ a b : ℕ) : ℕ := 1 + sz 1
def initC3 (Δ a b : ℕ) : ℕ := 1 + sz (a) + sz (b) + sz ((a) + (b))
def initC4 (Δ a b : ℕ) : ℕ := 1 + sz (Δ) + sz (1) + sz ((Δ) - (1))
def initC5 (Δ a b : ℕ) : ℕ := 1 + sz (initV4 Δ a b) + sz (1) + sz ((initV4 Δ a b) - (1))
def initC6 (Δ a b : ℕ) : ℕ := 1 + sz 0 + (1 + sz 1) + (1 + sz 1) + (1 + sz (initV4 Δ a b)) + initPowW 1 (initV4 Δ a b) (initV4 Δ a b)
def initC7 (Δ a b : ℕ) : ℕ := 1 + sz 0 + (1 + sz 1) + (1 + sz 1) + (1 + sz (Δ)) + initPowW 1 (initV5 Δ a b) (Δ)
def initC8 (Δ a b : ℕ) : ℕ := 1 + (sz (b) + 1) * (sz (initV6 Δ a b) + 1)
def initC9 (Δ a b : ℕ) : ℕ := 1 + (sz (a) + 1) * (sz (initV7 Δ a b) + 1)
def initC10 (Δ a b : ℕ) : ℕ := 1 + sz (initV8 Δ a b) + sz (initV9 Δ a b) + sz ((initV8 Δ a b) - (initV9 Δ a b))
def initC11 (Δ a b : ℕ) : ℕ := 1 + sz 2
def initC12 (Δ a b : ℕ) : ℕ := 1 + (sz (2) + 1) * (sz (initV6 Δ a b) + 1)
def initC13 (Δ a b : ℕ) : ℕ := 1 + (sz (initV12 Δ a b) + 1) * (sz (initV3 Δ a b) + 1)
def initC14 (Δ a b : ℕ) : ℕ := 1 + sz 0 + (1 + sz 1) + (1 + sz 1) + (1 + sz (initV4 Δ a b)) + initPowW 1 (b) (initV4 Δ a b)
def initC15 (Δ a b : ℕ) : ℕ := 1 + (sz (a) + 1) * (sz (initV14 Δ a b) + 1)
def initC16 (Δ a b : ℕ) : ℕ := 1 + sz 0 + (1 + sz 1) + (1 + sz 1) + (1 + sz (Δ)) + initPowW 1 (initV3 Δ a b) (Δ)
def initC17 (Δ a b : ℕ) : ℕ := 1 + (sz (initV10 Δ a b) + 1) * (sz (initV15 Δ a b) + 1)
def initC18 (Δ a b : ℕ) : ℕ := 1 + (sz (initV17 Δ a b) + 1) * (sz (b) + 1)
def initC19 (Δ a b : ℕ) : ℕ := 1 + sz 64
def initC20 (Δ a b : ℕ) : ℕ := 1 + (sz (64) + 1) * (sz (Δ) + 1)
def initC21 (Δ a b : ℕ) : ℕ := 1 + (sz (initV20 Δ a b) + 1) * (sz (initV3 Δ a b) + 1)
def initC22 (Δ a b : ℕ) : ℕ := 1 + (sz (initV13 Δ a b) + 1) * (sz (initV16 Δ a b) + 1)
def initC23 (Δ a b : ℕ) : ℕ := 1 + (sz (initV22 Δ a b) + 1) * (sz (initV21 Δ a b) + 1)
def initC24 (Δ a b : ℕ) : ℕ := 1 + (sz (initV10 Δ a b) + 1) * (sz (initV18 Δ a b) + 1)
def initC25 (Δ a b : ℕ) : ℕ := 1 + (sz (initV24 Δ a b) + 1) * (sz (initV15 Δ a b) + 1)
def initC26 (Δ a b : ℕ) : ℕ := 1 + (sz (initV13 Δ a b) + 1) * (sz (initV23 Δ a b) + 1)
def initC27 (Δ a b : ℕ) : ℕ := 1 + (sz (initV26 Δ a b) + 1) * (sz (initV16 Δ a b) + 1)
def initC28 (Δ a b : ℕ) : ℕ := 1 + sz 8
def initC29 (Δ a b : ℕ) : ℕ := 1 + (sz (initV27 Δ a b) + 1) * (sz (8) + 1)
def initC30 (Δ a b : ℕ) : ℕ := 1 + (sz (initV25 Δ a b) + 1) * (sz (b) + 1)
def initC31 (Δ a b : ℕ) : ℕ := 1 + (sz (2) + 1) * (sz (a) + 1)
def initC32 (Δ a b : ℕ) : ℕ := 1 + sz (b) + sz (initV31 Δ a b) + sz ((b) + (initV31 Δ a b))
def initC33 (Δ a b : ℕ) : ℕ := 1 + (sz (2) + 1) * (sz (initV32 Δ a b) + 1)
def initC34 (Δ a b : ℕ) : ℕ := 1 + (sz (initV29 Δ a b) + 1) * (sz (initV33 Δ a b) + 1)
def initC35 (Δ a b : ℕ) : ℕ := 1 + (sz (2) + 1) * (sz (initV3 Δ a b) + 1)
def initC36 (Δ a b : ℕ) : ℕ := 1 + (sz (initV35 Δ a b) + 1) * (sz (initV34 Δ a b) + 1)
def initC37 (Δ a b : ℕ) : ℕ := 1 + (sz (initV36 Δ a b) + 1) * (sz (initV13 Δ a b) + 1)
def initC38 (Δ a b : ℕ) : ℕ := 1 + (sz (b) + 1) * (sz (initV30 Δ a b) + 1)
def initC39 (Δ a b : ℕ) : ℕ := 1 + (sz (initV38 Δ a b) + 1) * (sz (initV10 Δ a b) + 1)
def initC40 (Δ a b : ℕ) : ℕ := 1 + (sz (2) + 1) * (sz (initV34 Δ a b) + 1)
def initC41 (Δ a b : ℕ) : ℕ := 1 + (sz (initV40 Δ a b) + 1) * (sz (initV13 Δ a b) + 1)
def initC42 (Δ a b : ℕ) : ℕ := 1 + (sz (initV41 Δ a b) + 1) * (sz (initV16 Δ a b) + 1)
def initC43 (Δ a b : ℕ) : ℕ := 1 + (sz (initV30 Δ a b) + 1) * (sz (initV10 Δ a b) + 1)
def initC44 (Δ a b : ℕ) : ℕ := 1 + (sz (initV43 Δ a b) + 1) * (sz (initV15 Δ a b) + 1)
def initC45 (Δ a b : ℕ) : ℕ := 1 + sz (initV37 Δ a b) + sz (initV39 Δ a b) + sz ((initV37 Δ a b) + (initV39 Δ a b))
def initC46 (Δ a b : ℕ) : ℕ := 1 + sz (initV45 Δ a b) + sz (1) + sz ((initV45 Δ a b) - (1))
def initC47 (Δ a b : ℕ) : ℕ := 1 + (sz (initV46 Δ a b) + 1) * (sz (initV39 Δ a b) + 1)
def initC48 (Δ a b : ℕ) : ℕ := 1 + sz (initV47 Δ a b) + sz (1) + sz ((initV47 Δ a b) + (1))
def initC49 (Δ a b : ℕ) : ℕ := 1 + sz (initV42 Δ a b) + sz (initV44 Δ a b) + sz ((initV42 Δ a b) + (initV44 Δ a b))
def initC50 (Δ a b : ℕ) : ℕ := 1 + sz (initV49 Δ a b) + sz (1) + sz ((initV49 Δ a b) - (1))
def initC51 (Δ a b : ℕ) : ℕ := 1 + (sz (initV50 Δ a b) + 1) * (sz (initV44 Δ a b) + 1)
def initC52 (Δ a b : ℕ) : ℕ := 1 + sz (initV51 Δ a b) + sz (1) + sz ((initV51 Δ a b) + (1))
def initC53 (Δ a b : ℕ) : ℕ := 1 + sz (initV48 Δ a b) + sz (1) + sz ((initV48 Δ a b) - (1))
def initC54 (Δ a b : ℕ) : ℕ := 1 + sz 0 + (1 + sz 1) + (1 + sz 1) + (1 + sz (initV52 Δ a b)) + initPowW 1 (2) (initV52 Δ a b)
def initC55 (Δ a b : ℕ) : ℕ := 1 + sz 4
def initC56 (Δ a b : ℕ) : ℕ := 1 + (sz (4) + 1) * (sz (Δ) + 1)
def initC57 (Δ a b : ℕ) : ℕ := 1 + sz (initV56 Δ a b) + sz (8) + sz ((initV56 Δ a b) + (8))

def initCost (Δ a b : ℕ) : ℕ := initC1 Δ a b + initC2 Δ a b + initC3 Δ a b + initC4 Δ a b + initC5 Δ a b + initC6 Δ a b + initC7 Δ a b + initC8 Δ a b + initC9 Δ a b + initC10 Δ a b + initC11 Δ a b + initC12 Δ a b + initC13 Δ a b + initC14 Δ a b + initC15 Δ a b + initC16 Δ a b + initC17 Δ a b + initC18 Δ a b + initC19 Δ a b + initC20 Δ a b + initC21 Δ a b + initC22 Δ a b + initC23 Δ a b + initC24 Δ a b + initC25 Δ a b + initC26 Δ a b + initC27 Δ a b + initC28 Δ a b + initC29 Δ a b + initC30 Δ a b + initC31 Δ a b + initC32 Δ a b + initC33 Δ a b + initC34 Δ a b + initC35 Δ a b + initC36 Δ a b + initC37 Δ a b + initC38 Δ a b + initC39 Δ a b + initC40 Δ a b + initC41 Δ a b + initC42 Δ a b + initC43 Δ a b + initC44 Δ a b + initC45 Δ a b + initC46 Δ a b + initC47 Δ a b + initC48 Δ a b + initC49 Δ a b + initC50 Δ a b + initC51 Δ a b + initC52 Δ a b + initC53 Δ a b + initC54 Δ a b + initC55 Δ a b + initC56 Δ a b + initC57 Δ a b

theorem init_ne_blk {i L : ℕ} (h : i / 100 ≠ 11) (hL : L / 100 = 11) : i ≠ L := by
  rintro rfl; exact h hL

theorem init_run (Δ a b : ℕ) (O : Oracle) (c0 : Config) (h1 : c0.N 1 = Δ) (h2 : c0.N 2 = a)
    (h3 : c0.N 3 = b) :
    ∃ c', DExec O noExt initCode c0 c' ∧
      c'.N 0 = 0 ∧ c'.N 14 = 1 ∧ c'.N 4 = initV52 Δ a b ∧ c'.N 5 = initV54 Δ a b ∧ c'.N 6 = initV48 Δ a b ∧ c'.N 15 = initV53 Δ a b ∧ c'.N 7 = initV18 Δ a b ∧ c'.N 8 = initV23 Δ a b ∧ c'.N 9 = initV57 Δ a b ∧
      (∀ i, i / 100 ≠ 11 → i ∉ initGlob → c'.N i = c0.N i) ∧
      c'.word = c0.word + initCost Δ a b ∧ c'.bit = c0.bit + initCost Δ a b ∧
      c'.L = c0.L ∧ c'.A = c0.A ∧ c'.Lm = c0.Lm ∧ c'.Nm = c0.Nm ∧ c'.Am = c0.Am ∧
      c'.result = c0.result := by
  obtain ⟨c1, d1, e1, w1, b1, l1, a1, lm1, nm1, am1, r1⟩ := (init_np_nconst 0 0) O noExt c0
  try dsimp only at e1 w1 b1
  have f1_0 : c1.N 0 = 0 := by rw [e1, Function.update_self]
  have g1 : c1.word = c0.word + initC1 Δ a b := by rw [w1]; rfl
  have gb1 : c1.bit = c0.bit + initC1 Δ a b := by rw [b1]; rfl
  obtain ⟨c2, d2, e2, w2, b2, l2, a2, lm2, nm2, am2, r2⟩ := (init_np_nconst 14 1) O noExt c1
  try dsimp only at e2 w2 b2
  have f2_14 : c2.N 14 = 1 := by rw [e2, Function.update_self]
  have g2 : c2.word = c1.word + initC2 Δ a b := by rw [w2]; rfl
  have gb2 : c2.bit = c1.bit + initC2 Δ a b := by rw [b2]; rfl
  obtain ⟨c3, d3, e3, w3, b3, l3, a3, lm3, nm3, am3, r3⟩ := (init_np_add 1100 2 3) O noExt c2
  try dsimp only at e3 w3 b3
  have o3_0 : c2.N 2 = a := by rw [e2, Function.update_of_ne (show (2:ℕ) ≠ 14 by decide), e1, Function.update_of_ne (show (2:ℕ) ≠ 0 by decide)]; exact h2
  have o3_1 : c2.N 3 = b := by rw [e2, Function.update_of_ne (show (3:ℕ) ≠ 14 by decide), e1, Function.update_of_ne (show (3:ℕ) ≠ 0 by decide)]; exact h3
  have f3_1100 : c3.N 1100 = initV3 Δ a b := by rw [e3, Function.update_self, o3_0, o3_1]; rfl
  have g3 : c3.word = c2.word + initC3 Δ a b := by rw [w3, o3_0, o3_1]; rfl
  have gb3 : c3.bit = c2.bit + initC3 Δ a b := by rw [b3, o3_0, o3_1]; rfl
  obtain ⟨c4, d4, e4, w4, b4, l4, a4, lm4, nm4, am4, r4⟩ := (init_np_sub 1101 1 14) O noExt c3
  try dsimp only at e4 w4 b4
  have o4_0 : c3.N 1 = Δ := by rw [e3, Function.update_of_ne (show (1:ℕ) ≠ 1100 by decide), e2, Function.update_of_ne (show (1:ℕ) ≠ 14 by decide), e1, Function.update_of_ne (show (1:ℕ) ≠ 0 by decide)]; exact h1
  have o4_1 : c3.N 14 = 1 := by rw [e3, Function.update_of_ne (show (14:ℕ) ≠ 1100 by decide)]; exact f2_14
  have f4_1101 : c4.N 1101 = initV4 Δ a b := by rw [e4, Function.update_self, o4_0, o4_1]; rfl
  have g4 : c4.word = c3.word + initC4 Δ a b := by rw [w4, o4_0, o4_1]; rfl
  have gb4 : c4.bit = c3.bit + initC4 Δ a b := by rw [b4, o4_0, o4_1]; rfl
  obtain ⟨c5, d5, e5, w5, b5, l5, a5, lm5, nm5, am5, r5⟩ := (init_np_sub 1102 1101 14) O noExt c4
  try dsimp only at e5 w5 b5
  have o5_0 : c4.N 1101 = initV4 Δ a b := f4_1101
  have o5_1 : c4.N 14 = 1 := by rw [e4, Function.update_of_ne (show (14:ℕ) ≠ 1101 by decide)]; exact o4_1
  have f5_1102 : c5.N 1102 = initV5 Δ a b := by rw [e5, Function.update_self, o5_0, o5_1]; unfold initV5 initV4; exact Nat.sub_sub _ 1 1
  have g5 : c5.word = c4.word + initC5 Δ a b := by rw [w5, o5_0, o5_1]; rfl
  have gb5 : c5.bit = c4.bit + initC5 Δ a b := by rw [b5, o5_0, o5_1]; rfl
  obtain ⟨c6, d6, e6, w6, b6, l6, a6, lm6, nm6, am6, r6⟩ := (init_np_pow 1103 1101 1101 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) O noExt c5
  try dsimp only at e6 w6 b6
  have o6_0 : c5.N 1101 = initV4 Δ a b := by rw [e5, Function.update_of_ne (show (1101:ℕ) ≠ 1102 by decide)]; exact o5_0
  have f6_1103 : c6.N 1103 = initV6 Δ a b := by rw [e6, Function.update_of_ne (show (1103:ℕ) ≠ 1132 by decide), Function.update_self, o6_0]; rfl
  have g6 : c6.word = c5.word + initC6 Δ a b := by rw [w6, o6_0]; rfl
  have gb6 : c6.bit = c5.bit + initC6 Δ a b := by rw [b6, o6_0]; rfl
  obtain ⟨c7, d7, e7, w7, b7, l7, a7, lm7, nm7, am7, r7⟩ := (init_np_pow 1104 1102 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) O noExt c6
  try dsimp only at e7 w7 b7
  have o7_0 : c6.N 1102 = initV5 Δ a b := by rw [e6, Function.update_of_ne (show (1102:ℕ) ≠ 1132 by decide), Function.update_of_ne (show (1102:ℕ) ≠ 1103 by decide), Function.update_of_ne (show (1102:ℕ) ≠ 1131 by decide), Function.update_of_ne (show (1102:ℕ) ≠ 1130 by decide)]; exact f5_1102
  have o7_1 : c6.N 1 = Δ := by rw [e6, Function.update_of_ne (show (1:ℕ) ≠ 1132 by decide), Function.update_of_ne (show (1:ℕ) ≠ 1103 by decide), Function.update_of_ne (show (1:ℕ) ≠ 1131 by decide), Function.update_of_ne (show (1:ℕ) ≠ 1130 by decide), e5, Function.update_of_ne (show (1:ℕ) ≠ 1102 by decide), e4, Function.update_of_ne (show (1:ℕ) ≠ 1101 by decide)]; exact o4_0
  have f7_1104 : c7.N 1104 = initV7 Δ a b := by rw [e7, Function.update_of_ne (show (1104:ℕ) ≠ 1132 by decide), Function.update_self, o7_0, o7_1]; rfl
  have g7 : c7.word = c6.word + initC7 Δ a b := by rw [w7, o7_0, o7_1]; rfl
  have gb7 : c7.bit = c6.bit + initC7 Δ a b := by rw [b7, o7_0, o7_1]; rfl
  obtain ⟨c8, d8, e8, w8, b8, l8, a8, lm8, nm8, am8, r8⟩ := (init_np_mul 1105 3 1103) O noExt c7
  try dsimp only at e8 w8 b8
  have o8_0 : c7.N 3 = b := by rw [e7, Function.update_of_ne (show (3:ℕ) ≠ 1132 by decide), Function.update_of_ne (show (3:ℕ) ≠ 1104 by decide), Function.update_of_ne (show (3:ℕ) ≠ 1131 by decide), Function.update_of_ne (show (3:ℕ) ≠ 1130 by decide), e6, Function.update_of_ne (show (3:ℕ) ≠ 1132 by decide), Function.update_of_ne (show (3:ℕ) ≠ 1103 by decide), Function.update_of_ne (show (3:ℕ) ≠ 1131 by decide), Function.update_of_ne (show (3:ℕ) ≠ 1130 by decide), e5, Function.update_of_ne (show (3:ℕ) ≠ 1102 by decide), e4, Function.update_of_ne (show (3:ℕ) ≠ 1101 by decide), e3, Function.update_of_ne (show (3:ℕ) ≠ 1100 by decide)]; exact o3_1
  have o8_1 : c7.N 1103 = initV6 Δ a b := by rw [e7, Function.update_of_ne (show (1103:ℕ) ≠ 1132 by decide), Function.update_of_ne (show (1103:ℕ) ≠ 1104 by decide), Function.update_of_ne (show (1103:ℕ) ≠ 1131 by decide), Function.update_of_ne (show (1103:ℕ) ≠ 1130 by decide)]; exact f6_1103
  have f8_1105 : c8.N 1105 = initV8 Δ a b := by rw [e8, Function.update_self, o8_0, o8_1]; rfl
  have g8 : c8.word = c7.word + initC8 Δ a b := by rw [w8, o8_0, o8_1]; rfl
  have gb8 : c8.bit = c7.bit + initC8 Δ a b := by rw [b8, o8_0, o8_1]; rfl
  obtain ⟨c9, d9, e9, w9, b9, l9, a9, lm9, nm9, am9, r9⟩ := (init_np_mul 1106 2 1104) O noExt c8
  try dsimp only at e9 w9 b9
  have o9_0 : c8.N 2 = a := by rw [e8, Function.update_of_ne (show (2:ℕ) ≠ 1105 by decide), e7, Function.update_of_ne (show (2:ℕ) ≠ 1132 by decide), Function.update_of_ne (show (2:ℕ) ≠ 1104 by decide), Function.update_of_ne (show (2:ℕ) ≠ 1131 by decide), Function.update_of_ne (show (2:ℕ) ≠ 1130 by decide), e6, Function.update_of_ne (show (2:ℕ) ≠ 1132 by decide), Function.update_of_ne (show (2:ℕ) ≠ 1103 by decide), Function.update_of_ne (show (2:ℕ) ≠ 1131 by decide), Function.update_of_ne (show (2:ℕ) ≠ 1130 by decide), e5, Function.update_of_ne (show (2:ℕ) ≠ 1102 by decide), e4, Function.update_of_ne (show (2:ℕ) ≠ 1101 by decide), e3, Function.update_of_ne (show (2:ℕ) ≠ 1100 by decide)]; exact o3_0
  have o9_1 : c8.N 1104 = initV7 Δ a b := by rw [e8, Function.update_of_ne (show (1104:ℕ) ≠ 1105 by decide)]; exact f7_1104
  have f9_1106 : c9.N 1106 = initV9 Δ a b := by rw [e9, Function.update_self, o9_0, o9_1]; rfl
  have g9 : c9.word = c8.word + initC9 Δ a b := by rw [w9, o9_0, o9_1]; rfl
  have gb9 : c9.bit = c8.bit + initC9 Δ a b := by rw [b9, o9_0, o9_1]; rfl
  obtain ⟨c10, d10, e10, w10, b10, l10, a10, lm10, nm10, am10, r10⟩ := (init_np_sub 1107 1105 1106) O noExt c9
  try dsimp only at e10 w10 b10
  have o10_0 : c9.N 1105 = initV8 Δ a b := by rw [e9, Function.update_of_ne (show (1105:ℕ) ≠ 1106 by decide)]; exact f8_1105
  have o10_1 : c9.N 1106 = initV9 Δ a b := f9_1106
  have f10_1107 : c10.N 1107 = initV10 Δ a b := by rw [e10, Function.update_self, o10_0, o10_1]; rfl
  have g10 : c10.word = c9.word + initC10 Δ a b := by rw [w10, o10_0, o10_1]; rfl
  have gb10 : c10.bit = c9.bit + initC10 Δ a b := by rw [b10, o10_0, o10_1]; rfl
  obtain ⟨c11, d11, e11, w11, b11, l11, a11, lm11, nm11, am11, r11⟩ := (init_np_nconst 1121 2) O noExt c10
  try dsimp only at e11 w11 b11
  have f11_1121 : c11.N 1121 = 2 := by rw [e11, Function.update_self]
  have g11 : c11.word = c10.word + initC11 Δ a b := by rw [w11]; rfl
  have gb11 : c11.bit = c10.bit + initC11 Δ a b := by rw [b11]; rfl
  obtain ⟨c12, d12, e12, w12, b12, l12, a12, lm12, nm12, am12, r12⟩ := (init_np_mul 1108 1121 1103) O noExt c11
  try dsimp only at e12 w12 b12
  have o12_0 : c11.N 1121 = 2 := f11_1121
  have o12_1 : c11.N 1103 = initV6 Δ a b := by rw [e11, Function.update_of_ne (show (1103:ℕ) ≠ 1121 by decide), e10, Function.update_of_ne (show (1103:ℕ) ≠ 1107 by decide), e9, Function.update_of_ne (show (1103:ℕ) ≠ 1106 by decide), e8, Function.update_of_ne (show (1103:ℕ) ≠ 1105 by decide)]; exact o8_1
  have f12_1108 : c12.N 1108 = initV12 Δ a b := by rw [e12, Function.update_self, o12_0, o12_1]; rfl
  have g12 : c12.word = c11.word + initC12 Δ a b := by rw [w12, o12_0, o12_1]; rfl
  have gb12 : c12.bit = c11.bit + initC12 Δ a b := by rw [b12, o12_0, o12_1]; rfl
  obtain ⟨c13, d13, e13, w13, b13, l13, a13, lm13, nm13, am13, r13⟩ := (init_np_mul 1108 1108 1100) O noExt c12
  try dsimp only at e13 w13 b13
  have o13_0 : c12.N 1108 = initV12 Δ a b := f12_1108
  have k1 : c9.N 1100 = initV3 Δ a b := by rw [e9, Function.update_of_ne (show (1100:ℕ) ≠ 1106 by decide), e8, Function.update_of_ne (show (1100:ℕ) ≠ 1105 by decide), e7, Function.update_of_ne (show (1100:ℕ) ≠ 1132 by decide), Function.update_of_ne (show (1100:ℕ) ≠ 1104 by decide), Function.update_of_ne (show (1100:ℕ) ≠ 1131 by decide), Function.update_of_ne (show (1100:ℕ) ≠ 1130 by decide), e6, Function.update_of_ne (show (1100:ℕ) ≠ 1132 by decide), Function.update_of_ne (show (1100:ℕ) ≠ 1103 by decide), Function.update_of_ne (show (1100:ℕ) ≠ 1131 by decide), Function.update_of_ne (show (1100:ℕ) ≠ 1130 by decide), e5, Function.update_of_ne (show (1100:ℕ) ≠ 1102 by decide), e4, Function.update_of_ne (show (1100:ℕ) ≠ 1101 by decide)]; exact f3_1100
  have o13_1 : c12.N 1100 = initV3 Δ a b := by rw [e12, Function.update_of_ne (show (1100:ℕ) ≠ 1108 by decide), e11, Function.update_of_ne (show (1100:ℕ) ≠ 1121 by decide), e10, Function.update_of_ne (show (1100:ℕ) ≠ 1107 by decide)]; exact k1
  have f13_1108 : c13.N 1108 = initV13 Δ a b := by rw [e13, Function.update_self, o13_0, o13_1]; rfl
  have g13 : c13.word = c12.word + initC13 Δ a b := by rw [w13, o13_0, o13_1]; rfl
  have gb13 : c13.bit = c12.bit + initC13 Δ a b := by rw [b13, o13_0, o13_1]; rfl
  obtain ⟨c14, d14, e14, w14, b14, l14, a14, lm14, nm14, am14, r14⟩ := (init_np_pow 1119 3 1101 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) O noExt c13
  try dsimp only at e14 w14 b14
  have o14_0 : c13.N 3 = b := by rw [e13, Function.update_of_ne (show (3:ℕ) ≠ 1108 by decide), e12, Function.update_of_ne (show (3:ℕ) ≠ 1108 by decide), e11, Function.update_of_ne (show (3:ℕ) ≠ 1121 by decide), e10, Function.update_of_ne (show (3:ℕ) ≠ 1107 by decide), e9, Function.update_of_ne (show (3:ℕ) ≠ 1106 by decide), e8, Function.update_of_ne (show (3:ℕ) ≠ 1105 by decide)]; exact o8_0
  have k2 : c11.N 1101 = initV4 Δ a b := by rw [e11, Function.update_of_ne (show (1101:ℕ) ≠ 1121 by decide), e10, Function.update_of_ne (show (1101:ℕ) ≠ 1107 by decide), e9, Function.update_of_ne (show (1101:ℕ) ≠ 1106 by decide), e8, Function.update_of_ne (show (1101:ℕ) ≠ 1105 by decide), e7, Function.update_of_ne (show (1101:ℕ) ≠ 1132 by decide), Function.update_of_ne (show (1101:ℕ) ≠ 1104 by decide), Function.update_of_ne (show (1101:ℕ) ≠ 1131 by decide), Function.update_of_ne (show (1101:ℕ) ≠ 1130 by decide), e6, Function.update_of_ne (show (1101:ℕ) ≠ 1132 by decide), Function.update_of_ne (show (1101:ℕ) ≠ 1103 by decide), Function.update_of_ne (show (1101:ℕ) ≠ 1131 by decide), Function.update_of_ne (show (1101:ℕ) ≠ 1130 by decide)]; exact o6_0
  have o14_1 : c13.N 1101 = initV4 Δ a b := by rw [e13, Function.update_of_ne (show (1101:ℕ) ≠ 1108 by decide), e12, Function.update_of_ne (show (1101:ℕ) ≠ 1108 by decide)]; exact k2
  have f14_1119 : c14.N 1119 = initV14 Δ a b := by rw [e14, Function.update_of_ne (show (1119:ℕ) ≠ 1132 by decide), Function.update_self, o14_0, o14_1]; rfl
  have g14 : c14.word = c13.word + initC14 Δ a b := by rw [w14, o14_0, o14_1]; rfl
  have gb14 : c14.bit = c13.bit + initC14 Δ a b := by rw [b14, o14_0, o14_1]; rfl
  obtain ⟨c15, d15, e15, w15, b15, l15, a15, lm15, nm15, am15, r15⟩ := (init_np_mul 1109 2 1119) O noExt c14
  try dsimp only at e15 w15 b15
  have o15_0 : c14.N 2 = a := by rw [e14, Function.update_of_ne (show (2:ℕ) ≠ 1132 by decide), Function.update_of_ne (show (2:ℕ) ≠ 1119 by decide), Function.update_of_ne (show (2:ℕ) ≠ 1131 by decide), Function.update_of_ne (show (2:ℕ) ≠ 1130 by decide), e13, Function.update_of_ne (show (2:ℕ) ≠ 1108 by decide), e12, Function.update_of_ne (show (2:ℕ) ≠ 1108 by decide), e11, Function.update_of_ne (show (2:ℕ) ≠ 1121 by decide), e10, Function.update_of_ne (show (2:ℕ) ≠ 1107 by decide), e9, Function.update_of_ne (show (2:ℕ) ≠ 1106 by decide)]; exact o9_0
  have o15_1 : c14.N 1119 = initV14 Δ a b := f14_1119
  have f15_1109 : c15.N 1109 = initV15 Δ a b := by rw [e15, Function.update_self, o15_0, o15_1]; rfl
  have g15 : c15.word = c14.word + initC15 Δ a b := by rw [w15, o15_0, o15_1]; rfl
  have gb15 : c15.bit = c14.bit + initC15 Δ a b := by rw [b15, o15_0, o15_1]; rfl
  obtain ⟨c16, d16, e16, w16, b16, l16, a16, lm16, nm16, am16, r16⟩ := (init_np_pow 1110 1100 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) O noExt c15
  try dsimp only at e16 w16 b16
  have o16_0 : c15.N 1100 = initV3 Δ a b := by rw [e15, Function.update_of_ne (show (1100:ℕ) ≠ 1109 by decide), e14, Function.update_of_ne (show (1100:ℕ) ≠ 1132 by decide), Function.update_of_ne (show (1100:ℕ) ≠ 1119 by decide), Function.update_of_ne (show (1100:ℕ) ≠ 1131 by decide), Function.update_of_ne (show (1100:ℕ) ≠ 1130 by decide), e13, Function.update_of_ne (show (1100:ℕ) ≠ 1108 by decide)]; exact o13_1
  have k3 : c12.N 1 = Δ := by rw [e12, Function.update_of_ne (show (1:ℕ) ≠ 1108 by decide), e11, Function.update_of_ne (show (1:ℕ) ≠ 1121 by decide), e10, Function.update_of_ne (show (1:ℕ) ≠ 1107 by decide), e9, Function.update_of_ne (show (1:ℕ) ≠ 1106 by decide), e8, Function.update_of_ne (show (1:ℕ) ≠ 1105 by decide), e7, Function.update_of_ne (show (1:ℕ) ≠ 1132 by decide), Function.update_of_ne (show (1:ℕ) ≠ 1104 by decide), Function.update_of_ne (show (1:ℕ) ≠ 1131 by decide), Function.update_of_ne (show (1:ℕ) ≠ 1130 by decide)]; exact o7_1
  have o16_1 : c15.N 1 = Δ := by rw [e15, Function.update_of_ne (show (1:ℕ) ≠ 1109 by decide), e14, Function.update_of_ne (show (1:ℕ) ≠ 1132 by decide), Function.update_of_ne (show (1:ℕ) ≠ 1119 by decide), Function.update_of_ne (show (1:ℕ) ≠ 1131 by decide), Function.update_of_ne (show (1:ℕ) ≠ 1130 by decide), e13, Function.update_of_ne (show (1:ℕ) ≠ 1108 by decide)]; exact k3
  have f16_1110 : c16.N 1110 = initV16 Δ a b := by rw [e16, Function.update_of_ne (show (1110:ℕ) ≠ 1132 by decide), Function.update_self, o16_0, o16_1]; rfl
  have g16 : c16.word = c15.word + initC16 Δ a b := by rw [w16, o16_0, o16_1]; rfl
  have gb16 : c16.bit = c15.bit + initC16 Δ a b := by rw [b16, o16_0, o16_1]; rfl
  obtain ⟨c17, d17, e17, w17, b17, l17, a17, lm17, nm17, am17, r17⟩ := (init_np_mul 7 1107 1109) O noExt c16
  try dsimp only at e17 w17 b17
  have o17_0 : c16.N 1107 = initV10 Δ a b := by rw [e16, Function.update_of_ne (show (1107:ℕ) ≠ 1132 by decide), Function.update_of_ne (show (1107:ℕ) ≠ 1110 by decide), Function.update_of_ne (show (1107:ℕ) ≠ 1131 by decide), Function.update_of_ne (show (1107:ℕ) ≠ 1130 by decide), e15, Function.update_of_ne (show (1107:ℕ) ≠ 1109 by decide), e14, Function.update_of_ne (show (1107:ℕ) ≠ 1132 by decide), Function.update_of_ne (show (1107:ℕ) ≠ 1119 by decide), Function.update_of_ne (show (1107:ℕ) ≠ 1131 by decide), Function.update_of_ne (show (1107:ℕ) ≠ 1130 by decide), e13, Function.update_of_ne (show (1107:ℕ) ≠ 1108 by decide), e12, Function.update_of_ne (show (1107:ℕ) ≠ 1108 by decide), e11, Function.update_of_ne (show (1107:ℕ) ≠ 1121 by decide)]; exact f10_1107
  have o17_1 : c16.N 1109 = initV15 Δ a b := by rw [e16, Function.update_of_ne (show (1109:ℕ) ≠ 1132 by decide), Function.update_of_ne (show (1109:ℕ) ≠ 1110 by decide), Function.update_of_ne (show (1109:ℕ) ≠ 1131 by decide), Function.update_of_ne (show (1109:ℕ) ≠ 1130 by decide)]; exact f15_1109
  have f17_7 : c17.N 7 = initV17 Δ a b := by rw [e17, Function.update_self, o17_0, o17_1]; rfl
  have g17 : c17.word = c16.word + initC17 Δ a b := by rw [w17, o17_0, o17_1]; rfl
  have gb17 : c17.bit = c16.bit + initC17 Δ a b := by rw [b17, o17_0, o17_1]; rfl
  obtain ⟨c18, d18, e18, w18, b18, l18, a18, lm18, nm18, am18, r18⟩ := (init_np_mul 7 7 3) O noExt c17
  try dsimp only at e18 w18 b18
  have o18_0 : c17.N 7 = initV17 Δ a b := f17_7
  have o18_1 : c17.N 3 = b := by rw [e17, Function.update_of_ne (show (3:ℕ) ≠ 7 by decide), e16, Function.update_of_ne (show (3:ℕ) ≠ 1132 by decide), Function.update_of_ne (show (3:ℕ) ≠ 1110 by decide), Function.update_of_ne (show (3:ℕ) ≠ 1131 by decide), Function.update_of_ne (show (3:ℕ) ≠ 1130 by decide), e15, Function.update_of_ne (show (3:ℕ) ≠ 1109 by decide), e14, Function.update_of_ne (show (3:ℕ) ≠ 1132 by decide), Function.update_of_ne (show (3:ℕ) ≠ 1119 by decide), Function.update_of_ne (show (3:ℕ) ≠ 1131 by decide), Function.update_of_ne (show (3:ℕ) ≠ 1130 by decide)]; exact o14_0
  have f18_7 : c18.N 7 = initV18 Δ a b := by rw [e18, Function.update_self, o18_0, o18_1]; rfl
  have g18 : c18.word = c17.word + initC18 Δ a b := by rw [w18, o18_0, o18_1]; rfl
  have gb18 : c18.bit = c17.bit + initC18 Δ a b := by rw [b18, o18_0, o18_1]; rfl
  obtain ⟨c19, d19, e19, w19, b19, l19, a19, lm19, nm19, am19, r19⟩ := (init_np_nconst 1122 64) O noExt c18
  try dsimp only at e19 w19 b19
  have f19_1122 : c19.N 1122 = 64 := by rw [e19, Function.update_self]
  have g19 : c19.word = c18.word + initC19 Δ a b := by rw [w19]; rfl
  have gb19 : c19.bit = c18.bit + initC19 Δ a b := by rw [b19]; rfl
  obtain ⟨c20, d20, e20, w20, b20, l20, a20, lm20, nm20, am20, r20⟩ := (init_np_mul 1123 1122 1) O noExt c19
  try dsimp only at e20 w20 b20
  have o20_0 : c19.N 1122 = 64 := f19_1122
  have o20_1 : c19.N 1 = Δ := by rw [e19, Function.update_of_ne (show (1:ℕ) ≠ 1122 by decide), e18, Function.update_of_ne (show (1:ℕ) ≠ 7 by decide), e17, Function.update_of_ne (show (1:ℕ) ≠ 7 by decide), e16, Function.update_of_ne (show (1:ℕ) ≠ 1132 by decide), Function.update_of_ne (show (1:ℕ) ≠ 1110 by decide), Function.update_of_ne (show (1:ℕ) ≠ 1131 by decide), Function.update_of_ne (show (1:ℕ) ≠ 1130 by decide)]; exact o16_1
  have f20_1123 : c20.N 1123 = initV20 Δ a b := by rw [e20, Function.update_self, o20_0, o20_1]; rfl
  have g20 : c20.word = c19.word + initC20 Δ a b := by rw [w20, o20_0, o20_1]; rfl
  have gb20 : c20.bit = c19.bit + initC20 Δ a b := by rw [b20, o20_0, o20_1]; rfl
  obtain ⟨c21, d21, e21, w21, b21, l21, a21, lm21, nm21, am21, r21⟩ := (init_np_mul 1123 1123 1100) O noExt c20
  try dsimp only at e21 w21 b21
  have o21_0 : c20.N 1123 = initV20 Δ a b := f20_1123
  have o21_1 : c20.N 1100 = initV3 Δ a b := by rw [e20, Function.update_of_ne (show (1100:ℕ) ≠ 1123 by decide), e19, Function.update_of_ne (show (1100:ℕ) ≠ 1122 by decide), e18, Function.update_of_ne (show (1100:ℕ) ≠ 7 by decide), e17, Function.update_of_ne (show (1100:ℕ) ≠ 7 by decide), e16, Function.update_of_ne (show (1100:ℕ) ≠ 1132 by decide), Function.update_of_ne (show (1100:ℕ) ≠ 1110 by decide), Function.update_of_ne (show (1100:ℕ) ≠ 1131 by decide), Function.update_of_ne (show (1100:ℕ) ≠ 1130 by decide)]; exact o16_0
  have f21_1123 : c21.N 1123 = initV21 Δ a b := by rw [e21, Function.update_self, o21_0, o21_1]; rfl
  have g21 : c21.word = c20.word + initC21 Δ a b := by rw [w21, o21_0, o21_1]; rfl
  have gb21 : c21.bit = c20.bit + initC21 Δ a b := by rw [b21, o21_0, o21_1]; rfl
  obtain ⟨c22, d22, e22, w22, b22, l22, a22, lm22, nm22, am22, r22⟩ := (init_np_mul 8 1108 1110) O noExt c21
  try dsimp only at e22 w22 b22
  have k4 : c19.N 1108 = initV13 Δ a b := by rw [e19, Function.update_of_ne (show (1108:ℕ) ≠ 1122 by decide), e18, Function.update_of_ne (show (1108:ℕ) ≠ 7 by decide), e17, Function.update_of_ne (show (1108:ℕ) ≠ 7 by decide), e16, Function.update_of_ne (show (1108:ℕ) ≠ 1132 by decide), Function.update_of_ne (show (1108:ℕ) ≠ 1110 by decide), Function.update_of_ne (show (1108:ℕ) ≠ 1131 by decide), Function.update_of_ne (show (1108:ℕ) ≠ 1130 by decide), e15, Function.update_of_ne (show (1108:ℕ) ≠ 1109 by decide), e14, Function.update_of_ne (show (1108:ℕ) ≠ 1132 by decide), Function.update_of_ne (show (1108:ℕ) ≠ 1119 by decide), Function.update_of_ne (show (1108:ℕ) ≠ 1131 by decide), Function.update_of_ne (show (1108:ℕ) ≠ 1130 by decide)]; exact f13_1108
  have o22_0 : c21.N 1108 = initV13 Δ a b := by rw [e21, Function.update_of_ne (show (1108:ℕ) ≠ 1123 by decide), e20, Function.update_of_ne (show (1108:ℕ) ≠ 1123 by decide)]; exact k4
  have o22_1 : c21.N 1110 = initV16 Δ a b := by rw [e21, Function.update_of_ne (show (1110:ℕ) ≠ 1123 by decide), e20, Function.update_of_ne (show (1110:ℕ) ≠ 1123 by decide), e19, Function.update_of_ne (show (1110:ℕ) ≠ 1122 by decide), e18, Function.update_of_ne (show (1110:ℕ) ≠ 7 by decide), e17, Function.update_of_ne (show (1110:ℕ) ≠ 7 by decide)]; exact f16_1110
  have f22_8 : c22.N 8 = initV22 Δ a b := by rw [e22, Function.update_self, o22_0, o22_1]; rfl
  have g22 : c22.word = c21.word + initC22 Δ a b := by rw [w22, o22_0, o22_1]; rfl
  have gb22 : c22.bit = c21.bit + initC22 Δ a b := by rw [b22, o22_0, o22_1]; rfl
  obtain ⟨c23, d23, e23, w23, b23, l23, a23, lm23, nm23, am23, r23⟩ := (init_np_mul 8 8 1123) O noExt c22
  try dsimp only at e23 w23 b23
  have o23_0 : c22.N 8 = initV22 Δ a b := f22_8
  have o23_1 : c22.N 1123 = initV21 Δ a b := by rw [e22, Function.update_of_ne (show (1123:ℕ) ≠ 8 by decide)]; exact f21_1123
  have f23_8 : c23.N 8 = initV23 Δ a b := by rw [e23, Function.update_self, o23_0, o23_1]; rfl
  have g23 : c23.word = c22.word + initC23 Δ a b := by rw [w23, o23_0, o23_1]; rfl
  have gb23 : c23.bit = c22.bit + initC23 Δ a b := by rw [b23, o23_0, o23_1]; rfl
  obtain ⟨c24, d24, e24, w24, b24, l24, a24, lm24, nm24, am24, r24⟩ := (init_np_mul 1111 1107 7) O noExt c23
  try dsimp only at e24 w24 b24
  have k5 : c22.N 1107 = initV10 Δ a b := by rw [e22, Function.update_of_ne (show (1107:ℕ) ≠ 8 by decide), e21, Function.update_of_ne (show (1107:ℕ) ≠ 1123 by decide), e20, Function.update_of_ne (show (1107:ℕ) ≠ 1123 by decide), e19, Function.update_of_ne (show (1107:ℕ) ≠ 1122 by decide), e18, Function.update_of_ne (show (1107:ℕ) ≠ 7 by decide), e17, Function.update_of_ne (show (1107:ℕ) ≠ 7 by decide)]; exact o17_0
  have o24_0 : c23.N 1107 = initV10 Δ a b := by rw [e23, Function.update_of_ne (show (1107:ℕ) ≠ 8 by decide)]; exact k5
  have o24_1 : c23.N 7 = initV18 Δ a b := by rw [e23, Function.update_of_ne (show (7:ℕ) ≠ 8 by decide), e22, Function.update_of_ne (show (7:ℕ) ≠ 8 by decide), e21, Function.update_of_ne (show (7:ℕ) ≠ 1123 by decide), e20, Function.update_of_ne (show (7:ℕ) ≠ 1123 by decide), e19, Function.update_of_ne (show (7:ℕ) ≠ 1122 by decide)]; exact f18_7
  have f24_1111 : c24.N 1111 = initV24 Δ a b := by rw [e24, Function.update_self, o24_0, o24_1]; rfl
  have g24 : c24.word = c23.word + initC24 Δ a b := by rw [w24, o24_0, o24_1]; rfl
  have gb24 : c24.bit = c23.bit + initC24 Δ a b := by rw [b24, o24_0, o24_1]; rfl
  obtain ⟨c25, d25, e25, w25, b25, l25, a25, lm25, nm25, am25, r25⟩ := (init_np_mul 1111 1111 1109) O noExt c24
  try dsimp only at e25 w25 b25
  have o25_0 : c24.N 1111 = initV24 Δ a b := f24_1111
  have k6 : c22.N 1109 = initV15 Δ a b := by rw [e22, Function.update_of_ne (show (1109:ℕ) ≠ 8 by decide), e21, Function.update_of_ne (show (1109:ℕ) ≠ 1123 by decide), e20, Function.update_of_ne (show (1109:ℕ) ≠ 1123 by decide), e19, Function.update_of_ne (show (1109:ℕ) ≠ 1122 by decide), e18, Function.update_of_ne (show (1109:ℕ) ≠ 7 by decide), e17, Function.update_of_ne (show (1109:ℕ) ≠ 7 by decide)]; exact o17_1
  have o25_1 : c24.N 1109 = initV15 Δ a b := by rw [e24, Function.update_of_ne (show (1109:ℕ) ≠ 1111 by decide), e23, Function.update_of_ne (show (1109:ℕ) ≠ 8 by decide)]; exact k6
  have f25_1111 : c25.N 1111 = initV25 Δ a b := by rw [e25, Function.update_self, o25_0, o25_1]; rfl
  have g25 : c25.word = c24.word + initC25 Δ a b := by rw [w25, o25_0, o25_1]; rfl
  have gb25 : c25.bit = c24.bit + initC25 Δ a b := by rw [b25, o25_0, o25_1]; rfl
  obtain ⟨c26, d26, e26, w26, b26, l26, a26, lm26, nm26, am26, r26⟩ := (init_np_mul 1112 1108 8) O noExt c25
  try dsimp only at e26 w26 b26
  have o26_0 : c25.N 1108 = initV13 Δ a b := by rw [e25, Function.update_of_ne (show (1108:ℕ) ≠ 1111 by decide), e24, Function.update_of_ne (show (1108:ℕ) ≠ 1111 by decide), e23, Function.update_of_ne (show (1108:ℕ) ≠ 8 by decide), e22, Function.update_of_ne (show (1108:ℕ) ≠ 8 by decide)]; exact o22_0
  have o26_1 : c25.N 8 = initV23 Δ a b := by rw [e25, Function.update_of_ne (show (8:ℕ) ≠ 1111 by decide), e24, Function.update_of_ne (show (8:ℕ) ≠ 1111 by decide)]; exact f23_8
  have f26_1112 : c26.N 1112 = initV26 Δ a b := by rw [e26, Function.update_self, o26_0, o26_1]; rfl
  have g26 : c26.word = c25.word + initC26 Δ a b := by rw [w26, o26_0, o26_1]; rfl
  have gb26 : c26.bit = c25.bit + initC26 Δ a b := by rw [b26, o26_0, o26_1]; rfl
  obtain ⟨c27, d27, e27, w27, b27, l27, a27, lm27, nm27, am27, r27⟩ := (init_np_mul 1112 1112 1110) O noExt c26
  try dsimp only at e27 w27 b27
  have o27_0 : c26.N 1112 = initV26 Δ a b := f26_1112
  have o27_1 : c26.N 1110 = initV16 Δ a b := by rw [e26, Function.update_of_ne (show (1110:ℕ) ≠ 1112 by decide), e25, Function.update_of_ne (show (1110:ℕ) ≠ 1111 by decide), e24, Function.update_of_ne (show (1110:ℕ) ≠ 1111 by decide), e23, Function.update_of_ne (show (1110:ℕ) ≠ 8 by decide), e22, Function.update_of_ne (show (1110:ℕ) ≠ 8 by decide)]; exact o22_1
  have f27_1112 : c27.N 1112 = initV27 Δ a b := by rw [e27, Function.update_self, o27_0, o27_1]; rfl
  have g27 : c27.word = c26.word + initC27 Δ a b := by rw [w27, o27_0, o27_1]; rfl
  have gb27 : c27.bit = c26.bit + initC27 Δ a b := by rw [b27, o27_0, o27_1]; rfl
  obtain ⟨c28, d28, e28, w28, b28, l28, a28, lm28, nm28, am28, r28⟩ := (init_np_nconst 1124 8) O noExt c27
  try dsimp only at e28 w28 b28
  have f28_1124 : c28.N 1124 = 8 := by rw [e28, Function.update_self]
  have g28 : c28.word = c27.word + initC28 Δ a b := by rw [w28]; rfl
  have gb28 : c28.bit = c27.bit + initC28 Δ a b := by rw [b28]; rfl
  obtain ⟨c29, d29, e29, w29, b29, l29, a29, lm29, nm29, am29, r29⟩ := (init_np_mul 1112 1112 1124) O noExt c28
  try dsimp only at e29 w29 b29
  have o29_0 : c28.N 1112 = initV27 Δ a b := by rw [e28, Function.update_of_ne (show (1112:ℕ) ≠ 1124 by decide)]; exact f27_1112
  have o29_1 : c28.N 1124 = 8 := f28_1124
  have f29_1112 : c29.N 1112 = initV29 Δ a b := by rw [e29, Function.update_self, o29_0, o29_1]; rfl
  have g29 : c29.word = c28.word + initC29 Δ a b := by rw [w29, o29_0, o29_1]; rfl
  have gb29 : c29.bit = c28.bit + initC29 Δ a b := by rw [b29, o29_0, o29_1]; rfl
  obtain ⟨c30, d30, e30, w30, b30, l30, a30, lm30, nm30, am30, r30⟩ := (init_np_mul 1113 1111 3) O noExt c29
  try dsimp only at e30 w30 b30
  have o30_0 : c29.N 1111 = initV25 Δ a b := by rw [e29, Function.update_of_ne (show (1111:ℕ) ≠ 1112 by decide), e28, Function.update_of_ne (show (1111:ℕ) ≠ 1124 by decide), e27, Function.update_of_ne (show (1111:ℕ) ≠ 1112 by decide), e26, Function.update_of_ne (show (1111:ℕ) ≠ 1112 by decide)]; exact f25_1111
  have k7 : c23.N 3 = b := by rw [e23, Function.update_of_ne (show (3:ℕ) ≠ 8 by decide), e22, Function.update_of_ne (show (3:ℕ) ≠ 8 by decide), e21, Function.update_of_ne (show (3:ℕ) ≠ 1123 by decide), e20, Function.update_of_ne (show (3:ℕ) ≠ 1123 by decide), e19, Function.update_of_ne (show (3:ℕ) ≠ 1122 by decide), e18, Function.update_of_ne (show (3:ℕ) ≠ 7 by decide)]; exact o18_1
  have o30_1 : c29.N 3 = b := by rw [e29, Function.update_of_ne (show (3:ℕ) ≠ 1112 by decide), e28, Function.update_of_ne (show (3:ℕ) ≠ 1124 by decide), e27, Function.update_of_ne (show (3:ℕ) ≠ 1112 by decide), e26, Function.update_of_ne (show (3:ℕ) ≠ 1112 by decide), e25, Function.update_of_ne (show (3:ℕ) ≠ 1111 by decide), e24, Function.update_of_ne (show (3:ℕ) ≠ 1111 by decide)]; exact k7
  have f30_1113 : c30.N 1113 = initV30 Δ a b := by rw [e30, Function.update_self, o30_0, o30_1]; rfl
  have g30 : c30.word = c29.word + initC30 Δ a b := by rw [w30, o30_0, o30_1]; rfl
  have gb30 : c30.bit = c29.bit + initC30 Δ a b := by rw [b30, o30_0, o30_1]; rfl
  obtain ⟨c31, d31, e31, w31, b31, l31, a31, lm31, nm31, am31, r31⟩ := (init_np_mul 1125 1121 2) O noExt c30
  try dsimp only at e31 w31 b31
  have k8 : c17.N 1121 = 2 := by rw [e17, Function.update_of_ne (show (1121:ℕ) ≠ 7 by decide), e16, Function.update_of_ne (show (1121:ℕ) ≠ 1132 by decide), Function.update_of_ne (show (1121:ℕ) ≠ 1110 by decide), Function.update_of_ne (show (1121:ℕ) ≠ 1131 by decide), Function.update_of_ne (show (1121:ℕ) ≠ 1130 by decide), e15, Function.update_of_ne (show (1121:ℕ) ≠ 1109 by decide), e14, Function.update_of_ne (show (1121:ℕ) ≠ 1132 by decide), Function.update_of_ne (show (1121:ℕ) ≠ 1119 by decide), Function.update_of_ne (show (1121:ℕ) ≠ 1131 by decide), Function.update_of_ne (show (1121:ℕ) ≠ 1130 by decide), e13, Function.update_of_ne (show (1121:ℕ) ≠ 1108 by decide), e12, Function.update_of_ne (show (1121:ℕ) ≠ 1108 by decide)]; exact o12_0
  have k9 : c23.N 1121 = 2 := by rw [e23, Function.update_of_ne (show (1121:ℕ) ≠ 8 by decide), e22, Function.update_of_ne (show (1121:ℕ) ≠ 8 by decide), e21, Function.update_of_ne (show (1121:ℕ) ≠ 1123 by decide), e20, Function.update_of_ne (show (1121:ℕ) ≠ 1123 by decide), e19, Function.update_of_ne (show (1121:ℕ) ≠ 1122 by decide), e18, Function.update_of_ne (show (1121:ℕ) ≠ 7 by decide)]; exact k8
  have k10 : c29.N 1121 = 2 := by rw [e29, Function.update_of_ne (show (1121:ℕ) ≠ 1112 by decide), e28, Function.update_of_ne (show (1121:ℕ) ≠ 1124 by decide), e27, Function.update_of_ne (show (1121:ℕ) ≠ 1112 by decide), e26, Function.update_of_ne (show (1121:ℕ) ≠ 1112 by decide), e25, Function.update_of_ne (show (1121:ℕ) ≠ 1111 by decide), e24, Function.update_of_ne (show (1121:ℕ) ≠ 1111 by decide)]; exact k9
  have o31_0 : c30.N 1121 = 2 := by rw [e30, Function.update_of_ne (show (1121:ℕ) ≠ 1113 by decide)]; exact k10
  have k11 : c20.N 2 = a := by rw [e20, Function.update_of_ne (show (2:ℕ) ≠ 1123 by decide), e19, Function.update_of_ne (show (2:ℕ) ≠ 1122 by decide), e18, Function.update_of_ne (show (2:ℕ) ≠ 7 by decide), e17, Function.update_of_ne (show (2:ℕ) ≠ 7 by decide), e16, Function.update_of_ne (show (2:ℕ) ≠ 1132 by decide), Function.update_of_ne (show (2:ℕ) ≠ 1110 by decide), Function.update_of_ne (show (2:ℕ) ≠ 1131 by decide), Function.update_of_ne (show (2:ℕ) ≠ 1130 by decide), e15, Function.update_of_ne (show (2:ℕ) ≠ 1109 by decide)]; exact o15_0
  have k12 : c26.N 2 = a := by rw [e26, Function.update_of_ne (show (2:ℕ) ≠ 1112 by decide), e25, Function.update_of_ne (show (2:ℕ) ≠ 1111 by decide), e24, Function.update_of_ne (show (2:ℕ) ≠ 1111 by decide), e23, Function.update_of_ne (show (2:ℕ) ≠ 8 by decide), e22, Function.update_of_ne (show (2:ℕ) ≠ 8 by decide), e21, Function.update_of_ne (show (2:ℕ) ≠ 1123 by decide)]; exact k11
  have o31_1 : c30.N 2 = a := by rw [e30, Function.update_of_ne (show (2:ℕ) ≠ 1113 by decide), e29, Function.update_of_ne (show (2:ℕ) ≠ 1112 by decide), e28, Function.update_of_ne (show (2:ℕ) ≠ 1124 by decide), e27, Function.update_of_ne (show (2:ℕ) ≠ 1112 by decide)]; exact k12
  have f31_1125 : c31.N 1125 = initV31 Δ a b := by rw [e31, Function.update_self, o31_0, o31_1]; rfl
  have g31 : c31.word = c30.word + initC31 Δ a b := by rw [w31, o31_0, o31_1]; rfl
  have gb31 : c31.bit = c30.bit + initC31 Δ a b := by rw [b31, o31_0, o31_1]; rfl
  obtain ⟨c32, d32, e32, w32, b32, l32, a32, lm32, nm32, am32, r32⟩ := (init_np_add 1125 3 1125) O noExt c31
  try dsimp only at e32 w32 b32
  have o32_0 : c31.N 3 = b := by rw [e31, Function.update_of_ne (show (3:ℕ) ≠ 1125 by decide), e30, Function.update_of_ne (show (3:ℕ) ≠ 1113 by decide)]; exact o30_1
  have o32_1 : c31.N 1125 = initV31 Δ a b := f31_1125
  have f32_1125 : c32.N 1125 = initV32 Δ a b := by rw [e32, Function.update_self, o32_0, o32_1]; rfl
  have g32 : c32.word = c31.word + initC32 Δ a b := by rw [w32, o32_0, o32_1]; rfl
  have gb32 : c32.bit = c31.bit + initC32 Δ a b := by rw [b32, o32_0, o32_1]; rfl
  obtain ⟨c33, d33, e33, w33, b33, l33, a33, lm33, nm33, am33, r33⟩ := (init_np_mul 1125 1121 1125) O noExt c32
  try dsimp only at e33 w33 b33
  have o33_0 : c32.N 1121 = 2 := by rw [e32, Function.update_of_ne (show (1121:ℕ) ≠ 1125 by decide), e31, Function.update_of_ne (show (1121:ℕ) ≠ 1125 by decide)]; exact o31_0
  have o33_1 : c32.N 1125 = initV32 Δ a b := f32_1125
  have f33_1125 : c33.N 1125 = initV33 Δ a b := by rw [e33, Function.update_self, o33_0, o33_1]; rfl
  have g33 : c33.word = c32.word + initC33 Δ a b := by rw [w33, o33_0, o33_1]; rfl
  have gb33 : c33.bit = c32.bit + initC33 Δ a b := by rw [b33, o33_0, o33_1]; rfl
  obtain ⟨c34, d34, e34, w34, b34, l34, a34, lm34, nm34, am34, r34⟩ := (init_np_mul 1114 1112 1125) O noExt c33
  try dsimp only at e34 w34 b34
  have o34_0 : c33.N 1112 = initV29 Δ a b := by rw [e33, Function.update_of_ne (show (1112:ℕ) ≠ 1125 by decide), e32, Function.update_of_ne (show (1112:ℕ) ≠ 1125 by decide), e31, Function.update_of_ne (show (1112:ℕ) ≠ 1125 by decide), e30, Function.update_of_ne (show (1112:ℕ) ≠ 1113 by decide)]; exact f29_1112
  have o34_1 : c33.N 1125 = initV33 Δ a b := f33_1125
  have f34_1114 : c34.N 1114 = initV34 Δ a b := by rw [e34, Function.update_self, o34_0, o34_1]; rfl
  have g34 : c34.word = c33.word + initC34 Δ a b := by rw [w34, o34_0, o34_1]; rfl
  have gb34 : c34.bit = c33.bit + initC34 Δ a b := by rw [b34, o34_0, o34_1]; rfl
  obtain ⟨c35, d35, e35, w35, b35, l35, a35, lm35, nm35, am35, r35⟩ := (init_np_mul 1115 1121 1100) O noExt c34
  try dsimp only at e35 w35 b35
  have o35_0 : c34.N 1121 = 2 := by rw [e34, Function.update_of_ne (show (1121:ℕ) ≠ 1114 by decide), e33, Function.update_of_ne (show (1121:ℕ) ≠ 1125 by decide)]; exact o33_0
  have k13 : c26.N 1100 = initV3 Δ a b := by rw [e26, Function.update_of_ne (show (1100:ℕ) ≠ 1112 by decide), e25, Function.update_of_ne (show (1100:ℕ) ≠ 1111 by decide), e24, Function.update_of_ne (show (1100:ℕ) ≠ 1111 by decide), e23, Function.update_of_ne (show (1100:ℕ) ≠ 8 by decide), e22, Function.update_of_ne (show (1100:ℕ) ≠ 8 by decide), e21, Function.update_of_ne (show (1100:ℕ) ≠ 1123 by decide)]; exact o21_1
  have k14 : c32.N 1100 = initV3 Δ a b := by rw [e32, Function.update_of_ne (show (1100:ℕ) ≠ 1125 by decide), e31, Function.update_of_ne (show (1100:ℕ) ≠ 1125 by decide), e30, Function.update_of_ne (show (1100:ℕ) ≠ 1113 by decide), e29, Function.update_of_ne (show (1100:ℕ) ≠ 1112 by decide), e28, Function.update_of_ne (show (1100:ℕ) ≠ 1124 by decide), e27, Function.update_of_ne (show (1100:ℕ) ≠ 1112 by decide)]; exact k13
  have o35_1 : c34.N 1100 = initV3 Δ a b := by rw [e34, Function.update_of_ne (show (1100:ℕ) ≠ 1114 by decide), e33, Function.update_of_ne (show (1100:ℕ) ≠ 1125 by decide)]; exact k14
  have f35_1115 : c35.N 1115 = initV35 Δ a b := by rw [e35, Function.update_self, o35_0, o35_1]; rfl
  have g35 : c35.word = c34.word + initC35 Δ a b := by rw [w35, o35_0, o35_1]; rfl
  have gb35 : c35.bit = c34.bit + initC35 Δ a b := by rw [b35, o35_0, o35_1]; rfl
  obtain ⟨c36, d36, e36, w36, b36, l36, a36, lm36, nm36, am36, r36⟩ := (init_np_mul 1115 1115 1114) O noExt c35
  try dsimp only at e36 w36 b36
  have o36_0 : c35.N 1115 = initV35 Δ a b := f35_1115
  have o36_1 : c35.N 1114 = initV34 Δ a b := by rw [e35, Function.update_of_ne (show (1114:ℕ) ≠ 1115 by decide)]; exact f34_1114
  have f36_1115 : c36.N 1115 = initV36 Δ a b := by rw [e36, Function.update_self, o36_0, o36_1]; rfl
  have g36 : c36.word = c35.word + initC36 Δ a b := by rw [w36, o36_0, o36_1]; rfl
  have gb36 : c36.bit = c35.bit + initC36 Δ a b := by rw [b36, o36_0, o36_1]; rfl
  obtain ⟨c37, d37, e37, w37, b37, l37, a37, lm37, nm37, am37, r37⟩ := (init_np_mul 1115 1115 1108) O noExt c36
  try dsimp only at e37 w37 b37
  have o37_0 : c36.N 1115 = initV36 Δ a b := f36_1115
  have k15 : c31.N 1108 = initV13 Δ a b := by rw [e31, Function.update_of_ne (show (1108:ℕ) ≠ 1125 by decide), e30, Function.update_of_ne (show (1108:ℕ) ≠ 1113 by decide), e29, Function.update_of_ne (show (1108:ℕ) ≠ 1112 by decide), e28, Function.update_of_ne (show (1108:ℕ) ≠ 1124 by decide), e27, Function.update_of_ne (show (1108:ℕ) ≠ 1112 by decide), e26, Function.update_of_ne (show (1108:ℕ) ≠ 1112 by decide)]; exact o26_0
  have o37_1 : c36.N 1108 = initV13 Δ a b := by rw [e36, Function.update_of_ne (show (1108:ℕ) ≠ 1115 by decide), e35, Function.update_of_ne (show (1108:ℕ) ≠ 1115 by decide), e34, Function.update_of_ne (show (1108:ℕ) ≠ 1114 by decide), e33, Function.update_of_ne (show (1108:ℕ) ≠ 1125 by decide), e32, Function.update_of_ne (show (1108:ℕ) ≠ 1125 by decide)]; exact k15
  have f37_1115 : c37.N 1115 = initV37 Δ a b := by rw [e37, Function.update_self, o37_0, o37_1]; rfl
  have g37 : c37.word = c36.word + initC37 Δ a b := by rw [w37, o37_0, o37_1]; rfl
  have gb37 : c37.bit = c36.bit + initC37 Δ a b := by rw [b37, o37_0, o37_1]; rfl
  obtain ⟨c38, d38, e38, w38, b38, l38, a38, lm38, nm38, am38, r38⟩ := (init_np_mul 1116 3 1113) O noExt c37
  try dsimp only at e38 w38 b38
  have o38_0 : c37.N 3 = b := by rw [e37, Function.update_of_ne (show (3:ℕ) ≠ 1115 by decide), e36, Function.update_of_ne (show (3:ℕ) ≠ 1115 by decide), e35, Function.update_of_ne (show (3:ℕ) ≠ 1115 by decide), e34, Function.update_of_ne (show (3:ℕ) ≠ 1114 by decide), e33, Function.update_of_ne (show (3:ℕ) ≠ 1125 by decide), e32, Function.update_of_ne (show (3:ℕ) ≠ 1125 by decide)]; exact o32_0
  have k16 : c36.N 1113 = initV30 Δ a b := by rw [e36, Function.update_of_ne (show (1113:ℕ) ≠ 1115 by decide), e35, Function.update_of_ne (show (1113:ℕ) ≠ 1115 by decide), e34, Function.update_of_ne (show (1113:ℕ) ≠ 1114 by decide), e33, Function.update_of_ne (show (1113:ℕ) ≠ 1125 by decide), e32, Function.update_of_ne (show (1113:ℕ) ≠ 1125 by decide), e31, Function.update_of_ne (show (1113:ℕ) ≠ 1125 by decide)]; exact f30_1113
  have o38_1 : c37.N 1113 = initV30 Δ a b := by rw [e37, Function.update_of_ne (show (1113:ℕ) ≠ 1115 by decide)]; exact k16
  have f38_1116 : c38.N 1116 = initV38 Δ a b := by rw [e38, Function.update_self, o38_0, o38_1]; rfl
  have g38 : c38.word = c37.word + initC38 Δ a b := by rw [w38, o38_0, o38_1]; rfl
  have gb38 : c38.bit = c37.bit + initC38 Δ a b := by rw [b38, o38_0, o38_1]; rfl
  obtain ⟨c39, d39, e39, w39, b39, l39, a39, lm39, nm39, am39, r39⟩ := (init_np_mul 1116 1116 1107) O noExt c38
  try dsimp only at e39 w39 b39
  have o39_0 : c38.N 1116 = initV38 Δ a b := f38_1116
  have k17 : c29.N 1107 = initV10 Δ a b := by rw [e29, Function.update_of_ne (show (1107:ℕ) ≠ 1112 by decide), e28, Function.update_of_ne (show (1107:ℕ) ≠ 1124 by decide), e27, Function.update_of_ne (show (1107:ℕ) ≠ 1112 by decide), e26, Function.update_of_ne (show (1107:ℕ) ≠ 1112 by decide), e25, Function.update_of_ne (show (1107:ℕ) ≠ 1111 by decide), e24, Function.update_of_ne (show (1107:ℕ) ≠ 1111 by decide)]; exact o24_0
  have k18 : c35.N 1107 = initV10 Δ a b := by rw [e35, Function.update_of_ne (show (1107:ℕ) ≠ 1115 by decide), e34, Function.update_of_ne (show (1107:ℕ) ≠ 1114 by decide), e33, Function.update_of_ne (show (1107:ℕ) ≠ 1125 by decide), e32, Function.update_of_ne (show (1107:ℕ) ≠ 1125 by decide), e31, Function.update_of_ne (show (1107:ℕ) ≠ 1125 by decide), e30, Function.update_of_ne (show (1107:ℕ) ≠ 1113 by decide)]; exact k17
  have o39_1 : c38.N 1107 = initV10 Δ a b := by rw [e38, Function.update_of_ne (show (1107:ℕ) ≠ 1116 by decide), e37, Function.update_of_ne (show (1107:ℕ) ≠ 1115 by decide), e36, Function.update_of_ne (show (1107:ℕ) ≠ 1115 by decide)]; exact k18
  have f39_1116 : c39.N 1116 = initV39 Δ a b := by rw [e39, Function.update_self, o39_0, o39_1]; rfl
  have g39 : c39.word = c38.word + initC39 Δ a b := by rw [w39, o39_0, o39_1]; rfl
  have gb39 : c39.bit = c38.bit + initC39 Δ a b := by rw [b39, o39_0, o39_1]; rfl
  obtain ⟨c40, d40, e40, w40, b40, l40, a40, lm40, nm40, am40, r40⟩ := (init_np_mul 1117 1121 1114) O noExt c39
  try dsimp only at e40 w40 b40
  have o40_0 : c39.N 1121 = 2 := by rw [e39, Function.update_of_ne (show (1121:ℕ) ≠ 1116 by decide), e38, Function.update_of_ne (show (1121:ℕ) ≠ 1116 by decide), e37, Function.update_of_ne (show (1121:ℕ) ≠ 1115 by decide), e36, Function.update_of_ne (show (1121:ℕ) ≠ 1115 by decide), e35, Function.update_of_ne (show (1121:ℕ) ≠ 1115 by decide)]; exact o35_0
  have o40_1 : c39.N 1114 = initV34 Δ a b := by rw [e39, Function.update_of_ne (show (1114:ℕ) ≠ 1116 by decide), e38, Function.update_of_ne (show (1114:ℕ) ≠ 1116 by decide), e37, Function.update_of_ne (show (1114:ℕ) ≠ 1115 by decide), e36, Function.update_of_ne (show (1114:ℕ) ≠ 1115 by decide)]; exact o36_1
  have f40_1117 : c40.N 1117 = initV40 Δ a b := by rw [e40, Function.update_self, o40_0, o40_1]; rfl
  have g40 : c40.word = c39.word + initC40 Δ a b := by rw [w40, o40_0, o40_1]; rfl
  have gb40 : c40.bit = c39.bit + initC40 Δ a b := by rw [b40, o40_0, o40_1]; rfl
  obtain ⟨c41, d41, e41, w41, b41, l41, a41, lm41, nm41, am41, r41⟩ := (init_np_mul 1117 1117 1108) O noExt c40
  try dsimp only at e41 w41 b41
  have o41_0 : c40.N 1117 = initV40 Δ a b := f40_1117
  have o41_1 : c40.N 1108 = initV13 Δ a b := by rw [e40, Function.update_of_ne (show (1108:ℕ) ≠ 1117 by decide), e39, Function.update_of_ne (show (1108:ℕ) ≠ 1116 by decide), e38, Function.update_of_ne (show (1108:ℕ) ≠ 1116 by decide), e37, Function.update_of_ne (show (1108:ℕ) ≠ 1115 by decide)]; exact o37_1
  have f41_1117 : c41.N 1117 = initV41 Δ a b := by rw [e41, Function.update_self, o41_0, o41_1]; rfl
  have g41 : c41.word = c40.word + initC41 Δ a b := by rw [w41, o41_0, o41_1]; rfl
  have gb41 : c41.bit = c40.bit + initC41 Δ a b := by rw [b41, o41_0, o41_1]; rfl
  obtain ⟨c42, d42, e42, w42, b42, l42, a42, lm42, nm42, am42, r42⟩ := (init_np_mul 1117 1117 1110) O noExt c41
  try dsimp only at e42 w42 b42
  have o42_0 : c41.N 1117 = initV41 Δ a b := f41_1117
  have k19 : c32.N 1110 = initV16 Δ a b := by rw [e32, Function.update_of_ne (show (1110:ℕ) ≠ 1125 by decide), e31, Function.update_of_ne (show (1110:ℕ) ≠ 1125 by decide), e30, Function.update_of_ne (show (1110:ℕ) ≠ 1113 by decide), e29, Function.update_of_ne (show (1110:ℕ) ≠ 1112 by decide), e28, Function.update_of_ne (show (1110:ℕ) ≠ 1124 by decide), e27, Function.update_of_ne (show (1110:ℕ) ≠ 1112 by decide)]; exact o27_1
  have k20 : c38.N 1110 = initV16 Δ a b := by rw [e38, Function.update_of_ne (show (1110:ℕ) ≠ 1116 by decide), e37, Function.update_of_ne (show (1110:ℕ) ≠ 1115 by decide), e36, Function.update_of_ne (show (1110:ℕ) ≠ 1115 by decide), e35, Function.update_of_ne (show (1110:ℕ) ≠ 1115 by decide), e34, Function.update_of_ne (show (1110:ℕ) ≠ 1114 by decide), e33, Function.update_of_ne (show (1110:ℕ) ≠ 1125 by decide)]; exact k19
  have o42_1 : c41.N 1110 = initV16 Δ a b := by rw [e41, Function.update_of_ne (show (1110:ℕ) ≠ 1117 by decide), e40, Function.update_of_ne (show (1110:ℕ) ≠ 1117 by decide), e39, Function.update_of_ne (show (1110:ℕ) ≠ 1116 by decide)]; exact k20
  have f42_1117 : c42.N 1117 = initV42 Δ a b := by rw [e42, Function.update_self, o42_0, o42_1]; rfl
  have g42 : c42.word = c41.word + initC42 Δ a b := by rw [w42, o42_0, o42_1]; rfl
  have gb42 : c42.bit = c41.bit + initC42 Δ a b := by rw [b42, o42_0, o42_1]; rfl
  obtain ⟨c43, d43, e43, w43, b43, l43, a43, lm43, nm43, am43, r43⟩ := (init_np_mul 1118 1113 1107) O noExt c42
  try dsimp only at e43 w43 b43
  have o43_0 : c42.N 1113 = initV30 Δ a b := by rw [e42, Function.update_of_ne (show (1113:ℕ) ≠ 1117 by decide), e41, Function.update_of_ne (show (1113:ℕ) ≠ 1117 by decide), e40, Function.update_of_ne (show (1113:ℕ) ≠ 1117 by decide), e39, Function.update_of_ne (show (1113:ℕ) ≠ 1116 by decide), e38, Function.update_of_ne (show (1113:ℕ) ≠ 1116 by decide)]; exact o38_1
  have o43_1 : c42.N 1107 = initV10 Δ a b := by rw [e42, Function.update_of_ne (show (1107:ℕ) ≠ 1117 by decide), e41, Function.update_of_ne (show (1107:ℕ) ≠ 1117 by decide), e40, Function.update_of_ne (show (1107:ℕ) ≠ 1117 by decide), e39, Function.update_of_ne (show (1107:ℕ) ≠ 1116 by decide)]; exact o39_1
  have f43_1118 : c43.N 1118 = initV43 Δ a b := by rw [e43, Function.update_self, o43_0, o43_1]; rfl
  have g43 : c43.word = c42.word + initC43 Δ a b := by rw [w43, o43_0, o43_1]; rfl
  have gb43 : c43.bit = c42.bit + initC43 Δ a b := by rw [b43, o43_0, o43_1]; rfl
  obtain ⟨c44, d44, e44, w44, b44, l44, a44, lm44, nm44, am44, r44⟩ := (init_np_mul 1118 1118 1109) O noExt c43
  try dsimp only at e44 w44 b44
  have o44_0 : c43.N 1118 = initV43 Δ a b := f43_1118
  have k21 : c30.N 1109 = initV15 Δ a b := by rw [e30, Function.update_of_ne (show (1109:ℕ) ≠ 1113 by decide), e29, Function.update_of_ne (show (1109:ℕ) ≠ 1112 by decide), e28, Function.update_of_ne (show (1109:ℕ) ≠ 1124 by decide), e27, Function.update_of_ne (show (1109:ℕ) ≠ 1112 by decide), e26, Function.update_of_ne (show (1109:ℕ) ≠ 1112 by decide), e25, Function.update_of_ne (show (1109:ℕ) ≠ 1111 by decide)]; exact o25_1
  have k22 : c36.N 1109 = initV15 Δ a b := by rw [e36, Function.update_of_ne (show (1109:ℕ) ≠ 1115 by decide), e35, Function.update_of_ne (show (1109:ℕ) ≠ 1115 by decide), e34, Function.update_of_ne (show (1109:ℕ) ≠ 1114 by decide), e33, Function.update_of_ne (show (1109:ℕ) ≠ 1125 by decide), e32, Function.update_of_ne (show (1109:ℕ) ≠ 1125 by decide), e31, Function.update_of_ne (show (1109:ℕ) ≠ 1125 by decide)]; exact k21
  have k23 : c42.N 1109 = initV15 Δ a b := by rw [e42, Function.update_of_ne (show (1109:ℕ) ≠ 1117 by decide), e41, Function.update_of_ne (show (1109:ℕ) ≠ 1117 by decide), e40, Function.update_of_ne (show (1109:ℕ) ≠ 1117 by decide), e39, Function.update_of_ne (show (1109:ℕ) ≠ 1116 by decide), e38, Function.update_of_ne (show (1109:ℕ) ≠ 1116 by decide), e37, Function.update_of_ne (show (1109:ℕ) ≠ 1115 by decide)]; exact k22
  have o44_1 : c43.N 1109 = initV15 Δ a b := by rw [e43, Function.update_of_ne (show (1109:ℕ) ≠ 1118 by decide)]; exact k23
  have f44_1118 : c44.N 1118 = initV44 Δ a b := by rw [e44, Function.update_self, o44_0, o44_1]; rfl
  have g44 : c44.word = c43.word + initC44 Δ a b := by rw [w44, o44_0, o44_1]; rfl
  have gb44 : c44.bit = c43.bit + initC44 Δ a b := by rw [b44, o44_0, o44_1]; rfl
  obtain ⟨c45, d45, e45, w45, b45, l45, a45, lm45, nm45, am45, r45⟩ := (init_np_add 1126 1115 1116) O noExt c44
  try dsimp only at e45 w45 b45
  have k24 : c43.N 1115 = initV37 Δ a b := by rw [e43, Function.update_of_ne (show (1115:ℕ) ≠ 1118 by decide), e42, Function.update_of_ne (show (1115:ℕ) ≠ 1117 by decide), e41, Function.update_of_ne (show (1115:ℕ) ≠ 1117 by decide), e40, Function.update_of_ne (show (1115:ℕ) ≠ 1117 by decide), e39, Function.update_of_ne (show (1115:ℕ) ≠ 1116 by decide), e38, Function.update_of_ne (show (1115:ℕ) ≠ 1116 by decide)]; exact f37_1115
  have o45_0 : c44.N 1115 = initV37 Δ a b := by rw [e44, Function.update_of_ne (show (1115:ℕ) ≠ 1118 by decide)]; exact k24
  have o45_1 : c44.N 1116 = initV39 Δ a b := by rw [e44, Function.update_of_ne (show (1116:ℕ) ≠ 1118 by decide), e43, Function.update_of_ne (show (1116:ℕ) ≠ 1118 by decide), e42, Function.update_of_ne (show (1116:ℕ) ≠ 1117 by decide), e41, Function.update_of_ne (show (1116:ℕ) ≠ 1117 by decide), e40, Function.update_of_ne (show (1116:ℕ) ≠ 1117 by decide)]; exact f39_1116
  have f45_1126 : c45.N 1126 = initV45 Δ a b := by rw [e45, Function.update_self, o45_0, o45_1]; rfl
  have g45 : c45.word = c44.word + initC45 Δ a b := by rw [w45, o45_0, o45_1]; rfl
  have gb45 : c45.bit = c44.bit + initC45 Δ a b := by rw [b45, o45_0, o45_1]; rfl
  obtain ⟨c46, d46, e46, w46, b46, l46, a46, lm46, nm46, am46, r46⟩ := (init_np_sub 1126 1126 14) O noExt c45
  try dsimp only at e46 w46 b46
  have o46_0 : c45.N 1126 = initV45 Δ a b := f45_1126
  have k25 : c10.N 14 = 1 := by rw [e10, Function.update_of_ne (show (14:ℕ) ≠ 1107 by decide), e9, Function.update_of_ne (show (14:ℕ) ≠ 1106 by decide), e8, Function.update_of_ne (show (14:ℕ) ≠ 1105 by decide), e7, Function.update_of_ne (show (14:ℕ) ≠ 1132 by decide), Function.update_of_ne (show (14:ℕ) ≠ 1104 by decide), Function.update_of_ne (show (14:ℕ) ≠ 1131 by decide), Function.update_of_ne (show (14:ℕ) ≠ 1130 by decide), e6, Function.update_of_ne (show (14:ℕ) ≠ 1132 by decide), Function.update_of_ne (show (14:ℕ) ≠ 1103 by decide), Function.update_of_ne (show (14:ℕ) ≠ 1131 by decide), Function.update_of_ne (show (14:ℕ) ≠ 1130 by decide), e5, Function.update_of_ne (show (14:ℕ) ≠ 1102 by decide)]; exact o5_1
  have k26 : c16.N 14 = 1 := by rw [e16, Function.update_of_ne (show (14:ℕ) ≠ 1132 by decide), Function.update_of_ne (show (14:ℕ) ≠ 1110 by decide), Function.update_of_ne (show (14:ℕ) ≠ 1131 by decide), Function.update_of_ne (show (14:ℕ) ≠ 1130 by decide), e15, Function.update_of_ne (show (14:ℕ) ≠ 1109 by decide), e14, Function.update_of_ne (show (14:ℕ) ≠ 1132 by decide), Function.update_of_ne (show (14:ℕ) ≠ 1119 by decide), Function.update_of_ne (show (14:ℕ) ≠ 1131 by decide), Function.update_of_ne (show (14:ℕ) ≠ 1130 by decide), e13, Function.update_of_ne (show (14:ℕ) ≠ 1108 by decide), e12, Function.update_of_ne (show (14:ℕ) ≠ 1108 by decide), e11, Function.update_of_ne (show (14:ℕ) ≠ 1121 by decide)]; exact k25
  have k27 : c22.N 14 = 1 := by rw [e22, Function.update_of_ne (show (14:ℕ) ≠ 8 by decide), e21, Function.update_of_ne (show (14:ℕ) ≠ 1123 by decide), e20, Function.update_of_ne (show (14:ℕ) ≠ 1123 by decide), e19, Function.update_of_ne (show (14:ℕ) ≠ 1122 by decide), e18, Function.update_of_ne (show (14:ℕ) ≠ 7 by decide), e17, Function.update_of_ne (show (14:ℕ) ≠ 7 by decide)]; exact k26
  have k28 : c28.N 14 = 1 := by rw [e28, Function.update_of_ne (show (14:ℕ) ≠ 1124 by decide), e27, Function.update_of_ne (show (14:ℕ) ≠ 1112 by decide), e26, Function.update_of_ne (show (14:ℕ) ≠ 1112 by decide), e25, Function.update_of_ne (show (14:ℕ) ≠ 1111 by decide), e24, Function.update_of_ne (show (14:ℕ) ≠ 1111 by decide), e23, Function.update_of_ne (show (14:ℕ) ≠ 8 by decide)]; exact k27
  have k29 : c34.N 14 = 1 := by rw [e34, Function.update_of_ne (show (14:ℕ) ≠ 1114 by decide), e33, Function.update_of_ne (show (14:ℕ) ≠ 1125 by decide), e32, Function.update_of_ne (show (14:ℕ) ≠ 1125 by decide), e31, Function.update_of_ne (show (14:ℕ) ≠ 1125 by decide), e30, Function.update_of_ne (show (14:ℕ) ≠ 1113 by decide), e29, Function.update_of_ne (show (14:ℕ) ≠ 1112 by decide)]; exact k28
  have k30 : c40.N 14 = 1 := by rw [e40, Function.update_of_ne (show (14:ℕ) ≠ 1117 by decide), e39, Function.update_of_ne (show (14:ℕ) ≠ 1116 by decide), e38, Function.update_of_ne (show (14:ℕ) ≠ 1116 by decide), e37, Function.update_of_ne (show (14:ℕ) ≠ 1115 by decide), e36, Function.update_of_ne (show (14:ℕ) ≠ 1115 by decide), e35, Function.update_of_ne (show (14:ℕ) ≠ 1115 by decide)]; exact k29
  have o46_1 : c45.N 14 = 1 := by rw [e45, Function.update_of_ne (show (14:ℕ) ≠ 1126 by decide), e44, Function.update_of_ne (show (14:ℕ) ≠ 1118 by decide), e43, Function.update_of_ne (show (14:ℕ) ≠ 1118 by decide), e42, Function.update_of_ne (show (14:ℕ) ≠ 1117 by decide), e41, Function.update_of_ne (show (14:ℕ) ≠ 1117 by decide)]; exact k30
  have f46_1126 : c46.N 1126 = initV46 Δ a b := by rw [e46, Function.update_self, o46_0, o46_1]; rfl
  have g46 : c46.word = c45.word + initC46 Δ a b := by rw [w46, o46_0, o46_1]; rfl
  have gb46 : c46.bit = c45.bit + initC46 Δ a b := by rw [b46, o46_0, o46_1]; rfl
  obtain ⟨c47, d47, e47, w47, b47, l47, a47, lm47, nm47, am47, r47⟩ := (init_np_div 6 1126 1116) O noExt c46
  try dsimp only at e47 w47 b47
  have o47_0 : c46.N 1126 = initV46 Δ a b := f46_1126
  have o47_1 : c46.N 1116 = initV39 Δ a b := by rw [e46, Function.update_of_ne (show (1116:ℕ) ≠ 1126 by decide), e45, Function.update_of_ne (show (1116:ℕ) ≠ 1126 by decide)]; exact o45_1
  have f47_6 : c47.N 6 = initV47 Δ a b := by rw [e47, Function.update_self, o47_0, o47_1]; rfl
  have g47 : c47.word = c46.word + initC47 Δ a b := by rw [w47, o47_0, o47_1]; rfl
  have gb47 : c47.bit = c46.bit + initC47 Δ a b := by rw [b47, o47_0, o47_1]; rfl
  obtain ⟨c48, d48, e48, w48, b48, l48, a48, lm48, nm48, am48, r48⟩ := (init_np_add 6 6 14) O noExt c47
  try dsimp only at e48 w48 b48
  have o48_0 : c47.N 6 = initV47 Δ a b := f47_6
  have o48_1 : c47.N 14 = 1 := by rw [e47, Function.update_of_ne (show (14:ℕ) ≠ 6 by decide), e46, Function.update_of_ne (show (14:ℕ) ≠ 1126 by decide)]; exact o46_1
  have f48_6 : c48.N 6 = initV48 Δ a b := by rw [e48, Function.update_self, o48_0, o48_1]; rfl
  have g48 : c48.word = c47.word + initC48 Δ a b := by rw [w48, o48_0, o48_1]; rfl
  have gb48 : c48.bit = c47.bit + initC48 Δ a b := by rw [b48, o48_0, o48_1]; rfl
  obtain ⟨c49, d49, e49, w49, b49, l49, a49, lm49, nm49, am49, r49⟩ := (init_np_add 1126 1117 1118) O noExt c48
  try dsimp only at e49 w49 b49
  have o49_0 : c48.N 1117 = initV42 Δ a b := by rw [e48, Function.update_of_ne (show (1117:ℕ) ≠ 6 by decide), e47, Function.update_of_ne (show (1117:ℕ) ≠ 6 by decide), e46, Function.update_of_ne (show (1117:ℕ) ≠ 1126 by decide), e45, Function.update_of_ne (show (1117:ℕ) ≠ 1126 by decide), e44, Function.update_of_ne (show (1117:ℕ) ≠ 1118 by decide), e43, Function.update_of_ne (show (1117:ℕ) ≠ 1118 by decide)]; exact f42_1117
  have o49_1 : c48.N 1118 = initV44 Δ a b := by rw [e48, Function.update_of_ne (show (1118:ℕ) ≠ 6 by decide), e47, Function.update_of_ne (show (1118:ℕ) ≠ 6 by decide), e46, Function.update_of_ne (show (1118:ℕ) ≠ 1126 by decide), e45, Function.update_of_ne (show (1118:ℕ) ≠ 1126 by decide)]; exact f44_1118
  have f49_1126 : c49.N 1126 = initV49 Δ a b := by rw [e49, Function.update_self, o49_0, o49_1]; rfl
  have g49 : c49.word = c48.word + initC49 Δ a b := by rw [w49, o49_0, o49_1]; rfl
  have gb49 : c49.bit = c48.bit + initC49 Δ a b := by rw [b49, o49_0, o49_1]; rfl
  obtain ⟨c50, d50, e50, w50, b50, l50, a50, lm50, nm50, am50, r50⟩ := (init_np_sub 1126 1126 14) O noExt c49
  try dsimp only at e50 w50 b50
  have o50_0 : c49.N 1126 = initV49 Δ a b := f49_1126
  have o50_1 : c49.N 14 = 1 := by rw [e49, Function.update_of_ne (show (14:ℕ) ≠ 1126 by decide), e48, Function.update_of_ne (show (14:ℕ) ≠ 6 by decide)]; exact o48_1
  have f50_1126 : c50.N 1126 = initV50 Δ a b := by rw [e50, Function.update_self, o50_0, o50_1]; rfl
  have g50 : c50.word = c49.word + initC50 Δ a b := by rw [w50, o50_0, o50_1]; rfl
  have gb50 : c50.bit = c49.bit + initC50 Δ a b := by rw [b50, o50_0, o50_1]; rfl
  obtain ⟨c51, d51, e51, w51, b51, l51, a51, lm51, nm51, am51, r51⟩ := (init_np_div 4 1126 1118) O noExt c50
  try dsimp only at e51 w51 b51
  have o51_0 : c50.N 1126 = initV50 Δ a b := f50_1126
  have o51_1 : c50.N 1118 = initV44 Δ a b := by rw [e50, Function.update_of_ne (show (1118:ℕ) ≠ 1126 by decide), e49, Function.update_of_ne (show (1118:ℕ) ≠ 1126 by decide)]; exact o49_1
  have f51_4 : c51.N 4 = initV51 Δ a b := by rw [e51, Function.update_self, o51_0, o51_1]; rfl
  have g51 : c51.word = c50.word + initC51 Δ a b := by rw [w51, o51_0, o51_1]; rfl
  have gb51 : c51.bit = c50.bit + initC51 Δ a b := by rw [b51, o51_0, o51_1]; rfl
  obtain ⟨c52, d52, e52, w52, b52, l52, a52, lm52, nm52, am52, r52⟩ := (init_np_add 4 4 14) O noExt c51
  try dsimp only at e52 w52 b52
  have o52_0 : c51.N 4 = initV51 Δ a b := f51_4
  have o52_1 : c51.N 14 = 1 := by rw [e51, Function.update_of_ne (show (14:ℕ) ≠ 4 by decide), e50, Function.update_of_ne (show (14:ℕ) ≠ 1126 by decide)]; exact o50_1
  have f52_4 : c52.N 4 = initV52 Δ a b := by rw [e52, Function.update_self, o52_0, o52_1]; rfl
  have g52 : c52.word = c51.word + initC52 Δ a b := by rw [w52, o52_0, o52_1]; rfl
  have gb52 : c52.bit = c51.bit + initC52 Δ a b := by rw [b52, o52_0, o52_1]; rfl
  obtain ⟨c53, d53, e53, w53, b53, l53, a53, lm53, nm53, am53, r53⟩ := (init_np_sub 15 6 14) O noExt c52
  try dsimp only at e53 w53 b53
  have o53_0 : c52.N 6 = initV48 Δ a b := by rw [e52, Function.update_of_ne (show (6:ℕ) ≠ 4 by decide), e51, Function.update_of_ne (show (6:ℕ) ≠ 4 by decide), e50, Function.update_of_ne (show (6:ℕ) ≠ 1126 by decide), e49, Function.update_of_ne (show (6:ℕ) ≠ 1126 by decide)]; exact f48_6
  have o53_1 : c52.N 14 = 1 := by rw [e52, Function.update_of_ne (show (14:ℕ) ≠ 4 by decide)]; exact o52_1
  have f53_15 : c53.N 15 = initV53 Δ a b := by rw [e53, Function.update_self, o53_0, o53_1]; rfl
  have g53 : c53.word = c52.word + initC53 Δ a b := by rw [w53, o53_0, o53_1]; rfl
  have gb53 : c53.bit = c52.bit + initC53 Δ a b := by rw [b53, o53_0, o53_1]; rfl
  obtain ⟨c54, d54, e54, w54, b54, l54, a54, lm54, nm54, am54, r54⟩ := (init_np_pow 5 1121 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) O noExt c53
  try dsimp only at e54 w54 b54
  have k31 : c45.N 1121 = 2 := by rw [e45, Function.update_of_ne (show (1121:ℕ) ≠ 1126 by decide), e44, Function.update_of_ne (show (1121:ℕ) ≠ 1118 by decide), e43, Function.update_of_ne (show (1121:ℕ) ≠ 1118 by decide), e42, Function.update_of_ne (show (1121:ℕ) ≠ 1117 by decide), e41, Function.update_of_ne (show (1121:ℕ) ≠ 1117 by decide), e40, Function.update_of_ne (show (1121:ℕ) ≠ 1117 by decide)]; exact o40_0
  have k32 : c51.N 1121 = 2 := by rw [e51, Function.update_of_ne (show (1121:ℕ) ≠ 4 by decide), e50, Function.update_of_ne (show (1121:ℕ) ≠ 1126 by decide), e49, Function.update_of_ne (show (1121:ℕ) ≠ 1126 by decide), e48, Function.update_of_ne (show (1121:ℕ) ≠ 6 by decide), e47, Function.update_of_ne (show (1121:ℕ) ≠ 6 by decide), e46, Function.update_of_ne (show (1121:ℕ) ≠ 1126 by decide)]; exact k31
  have o54_0 : c53.N 1121 = 2 := by rw [e53, Function.update_of_ne (show (1121:ℕ) ≠ 15 by decide), e52, Function.update_of_ne (show (1121:ℕ) ≠ 4 by decide)]; exact k32
  have o54_1 : c53.N 4 = initV52 Δ a b := by rw [e53, Function.update_of_ne (show (4:ℕ) ≠ 15 by decide)]; exact f52_4
  have f54_5 : c54.N 5 = initV54 Δ a b := by rw [e54, Function.update_of_ne (show (5:ℕ) ≠ 1132 by decide), Function.update_self, o54_0, o54_1]; rfl
  have g54 : c54.word = c53.word + initC54 Δ a b := by rw [w54, o54_0, o54_1]; rfl
  have gb54 : c54.bit = c53.bit + initC54 Δ a b := by rw [b54, o54_0, o54_1]; rfl
  obtain ⟨c55, d55, e55, w55, b55, l55, a55, lm55, nm55, am55, r55⟩ := (init_np_nconst 1127 4) O noExt c54
  try dsimp only at e55 w55 b55
  have f55_1127 : c55.N 1127 = 4 := by rw [e55, Function.update_self]
  have g55 : c55.word = c54.word + initC55 Δ a b := by rw [w55]; rfl
  have gb55 : c55.bit = c54.bit + initC55 Δ a b := by rw [b55]; rfl
  obtain ⟨c56, d56, e56, w56, b56, l56, a56, lm56, nm56, am56, r56⟩ := (init_np_mul 9 1127 1) O noExt c55
  try dsimp only at e56 w56 b56
  have o56_0 : c55.N 1127 = 4 := f55_1127
  have k33 : c25.N 1 = Δ := by rw [e25, Function.update_of_ne (show (1:ℕ) ≠ 1111 by decide), e24, Function.update_of_ne (show (1:ℕ) ≠ 1111 by decide), e23, Function.update_of_ne (show (1:ℕ) ≠ 8 by decide), e22, Function.update_of_ne (show (1:ℕ) ≠ 8 by decide), e21, Function.update_of_ne (show (1:ℕ) ≠ 1123 by decide), e20, Function.update_of_ne (show (1:ℕ) ≠ 1123 by decide)]; exact o20_1
  have k34 : c31.N 1 = Δ := by rw [e31, Function.update_of_ne (show (1:ℕ) ≠ 1125 by decide), e30, Function.update_of_ne (show (1:ℕ) ≠ 1113 by decide), e29, Function.update_of_ne (show (1:ℕ) ≠ 1112 by decide), e28, Function.update_of_ne (show (1:ℕ) ≠ 1124 by decide), e27, Function.update_of_ne (show (1:ℕ) ≠ 1112 by decide), e26, Function.update_of_ne (show (1:ℕ) ≠ 1112 by decide)]; exact k33
  have k35 : c37.N 1 = Δ := by rw [e37, Function.update_of_ne (show (1:ℕ) ≠ 1115 by decide), e36, Function.update_of_ne (show (1:ℕ) ≠ 1115 by decide), e35, Function.update_of_ne (show (1:ℕ) ≠ 1115 by decide), e34, Function.update_of_ne (show (1:ℕ) ≠ 1114 by decide), e33, Function.update_of_ne (show (1:ℕ) ≠ 1125 by decide), e32, Function.update_of_ne (show (1:ℕ) ≠ 1125 by decide)]; exact k34
  have k36 : c43.N 1 = Δ := by rw [e43, Function.update_of_ne (show (1:ℕ) ≠ 1118 by decide), e42, Function.update_of_ne (show (1:ℕ) ≠ 1117 by decide), e41, Function.update_of_ne (show (1:ℕ) ≠ 1117 by decide), e40, Function.update_of_ne (show (1:ℕ) ≠ 1117 by decide), e39, Function.update_of_ne (show (1:ℕ) ≠ 1116 by decide), e38, Function.update_of_ne (show (1:ℕ) ≠ 1116 by decide)]; exact k35
  have k37 : c49.N 1 = Δ := by rw [e49, Function.update_of_ne (show (1:ℕ) ≠ 1126 by decide), e48, Function.update_of_ne (show (1:ℕ) ≠ 6 by decide), e47, Function.update_of_ne (show (1:ℕ) ≠ 6 by decide), e46, Function.update_of_ne (show (1:ℕ) ≠ 1126 by decide), e45, Function.update_of_ne (show (1:ℕ) ≠ 1126 by decide), e44, Function.update_of_ne (show (1:ℕ) ≠ 1118 by decide)]; exact k36
  have o56_1 : c55.N 1 = Δ := by rw [e55, Function.update_of_ne (show (1:ℕ) ≠ 1127 by decide), e54, Function.update_of_ne (show (1:ℕ) ≠ 1132 by decide), Function.update_of_ne (show (1:ℕ) ≠ 5 by decide), Function.update_of_ne (show (1:ℕ) ≠ 1131 by decide), Function.update_of_ne (show (1:ℕ) ≠ 1130 by decide), e53, Function.update_of_ne (show (1:ℕ) ≠ 15 by decide), e52, Function.update_of_ne (show (1:ℕ) ≠ 4 by decide), e51, Function.update_of_ne (show (1:ℕ) ≠ 4 by decide), e50, Function.update_of_ne (show (1:ℕ) ≠ 1126 by decide)]; exact k37
  have f56_9 : c56.N 9 = initV56 Δ a b := by rw [e56, Function.update_self, o56_0, o56_1]; rfl
  have g56 : c56.word = c55.word + initC56 Δ a b := by rw [w56, o56_0, o56_1]; rfl
  have gb56 : c56.bit = c55.bit + initC56 Δ a b := by rw [b56, o56_0, o56_1]; rfl
  obtain ⟨c57, d57, e57, w57, b57, l57, a57, lm57, nm57, am57, r57⟩ := (init_np_add 9 9 1124) O noExt c56
  try dsimp only at e57 w57 b57
  have o57_0 : c56.N 9 = initV56 Δ a b := f56_9
  have k38 : c34.N 1124 = 8 := by rw [e34, Function.update_of_ne (show (1124:ℕ) ≠ 1114 by decide), e33, Function.update_of_ne (show (1124:ℕ) ≠ 1125 by decide), e32, Function.update_of_ne (show (1124:ℕ) ≠ 1125 by decide), e31, Function.update_of_ne (show (1124:ℕ) ≠ 1125 by decide), e30, Function.update_of_ne (show (1124:ℕ) ≠ 1113 by decide), e29, Function.update_of_ne (show (1124:ℕ) ≠ 1112 by decide)]; exact o29_1
  have k39 : c40.N 1124 = 8 := by rw [e40, Function.update_of_ne (show (1124:ℕ) ≠ 1117 by decide), e39, Function.update_of_ne (show (1124:ℕ) ≠ 1116 by decide), e38, Function.update_of_ne (show (1124:ℕ) ≠ 1116 by decide), e37, Function.update_of_ne (show (1124:ℕ) ≠ 1115 by decide), e36, Function.update_of_ne (show (1124:ℕ) ≠ 1115 by decide), e35, Function.update_of_ne (show (1124:ℕ) ≠ 1115 by decide)]; exact k38
  have k40 : c46.N 1124 = 8 := by rw [e46, Function.update_of_ne (show (1124:ℕ) ≠ 1126 by decide), e45, Function.update_of_ne (show (1124:ℕ) ≠ 1126 by decide), e44, Function.update_of_ne (show (1124:ℕ) ≠ 1118 by decide), e43, Function.update_of_ne (show (1124:ℕ) ≠ 1118 by decide), e42, Function.update_of_ne (show (1124:ℕ) ≠ 1117 by decide), e41, Function.update_of_ne (show (1124:ℕ) ≠ 1117 by decide)]; exact k39
  have k41 : c52.N 1124 = 8 := by rw [e52, Function.update_of_ne (show (1124:ℕ) ≠ 4 by decide), e51, Function.update_of_ne (show (1124:ℕ) ≠ 4 by decide), e50, Function.update_of_ne (show (1124:ℕ) ≠ 1126 by decide), e49, Function.update_of_ne (show (1124:ℕ) ≠ 1126 by decide), e48, Function.update_of_ne (show (1124:ℕ) ≠ 6 by decide), e47, Function.update_of_ne (show (1124:ℕ) ≠ 6 by decide)]; exact k40
  have o57_1 : c56.N 1124 = 8 := by rw [e56, Function.update_of_ne (show (1124:ℕ) ≠ 9 by decide), e55, Function.update_of_ne (show (1124:ℕ) ≠ 1127 by decide), e54, Function.update_of_ne (show (1124:ℕ) ≠ 1132 by decide), Function.update_of_ne (show (1124:ℕ) ≠ 5 by decide), Function.update_of_ne (show (1124:ℕ) ≠ 1131 by decide), Function.update_of_ne (show (1124:ℕ) ≠ 1130 by decide), e53, Function.update_of_ne (show (1124:ℕ) ≠ 15 by decide)]; exact k41
  have f57_9 : c57.N 9 = initV57 Δ a b := by rw [e57, Function.update_self, o57_0, o57_1]; rfl
  have g57 : c57.word = c56.word + initC57 Δ a b := by rw [w57, o57_0, o57_1]; rfl
  have gb57 : c57.bit = c56.bit + initC57 Δ a b := by rw [b57, o57_0, o57_1]; rfl
  refine ⟨c57, ?_, ?_⟩
  · unfold initCode; simp only [initSq]
    exact DExec.seq _ _ c0 c1 c57 d1 (DExec.seq _ _ c1 c2 c57 d2 (DExec.seq _ _ c2 c3 c57 d3 (DExec.seq _ _ c3 c4 c57 d4 (DExec.seq _ _ c4 c5 c57 d5 (DExec.seq _ _ c5 c6 c57 d6 (DExec.seq _ _ c6 c7 c57 d7 (DExec.seq _ _ c7 c8 c57 d8 (DExec.seq _ _ c8 c9 c57 d9 (DExec.seq _ _ c9 c10 c57 d10 (DExec.seq _ _ c10 c11 c57 d11 (DExec.seq _ _ c11 c12 c57 d12 (DExec.seq _ _ c12 c13 c57 d13 (DExec.seq _ _ c13 c14 c57 d14 (DExec.seq _ _ c14 c15 c57 d15 (DExec.seq _ _ c15 c16 c57 d16 (DExec.seq _ _ c16 c17 c57 d17 (DExec.seq _ _ c17 c18 c57 d18 (DExec.seq _ _ c18 c19 c57 d19 (DExec.seq _ _ c19 c20 c57 d20 (DExec.seq _ _ c20 c21 c57 d21 (DExec.seq _ _ c21 c22 c57 d22 (DExec.seq _ _ c22 c23 c57 d23 (DExec.seq _ _ c23 c24 c57 d24 (DExec.seq _ _ c24 c25 c57 d25 (DExec.seq _ _ c25 c26 c57 d26 (DExec.seq _ _ c26 c27 c57 d27 (DExec.seq _ _ c27 c28 c57 d28 (DExec.seq _ _ c28 c29 c57 d29 (DExec.seq _ _ c29 c30 c57 d30 (DExec.seq _ _ c30 c31 c57 d31 (DExec.seq _ _ c31 c32 c57 d32 (DExec.seq _ _ c32 c33 c57 d33 (DExec.seq _ _ c33 c34 c57 d34 (DExec.seq _ _ c34 c35 c57 d35 (DExec.seq _ _ c35 c36 c57 d36 (DExec.seq _ _ c36 c37 c57 d37 (DExec.seq _ _ c37 c38 c57 d38 (DExec.seq _ _ c38 c39 c57 d39 (DExec.seq _ _ c39 c40 c57 d40 (DExec.seq _ _ c40 c41 c57 d41 (DExec.seq _ _ c41 c42 c57 d42 (DExec.seq _ _ c42 c43 c57 d43 (DExec.seq _ _ c43 c44 c57 d44 (DExec.seq _ _ c44 c45 c57 d45 (DExec.seq _ _ c45 c46 c57 d46 (DExec.seq _ _ c46 c47 c57 d47 (DExec.seq _ _ c47 c48 c57 d48 (DExec.seq _ _ c48 c49 c57 d49 (DExec.seq _ _ c49 c50 c57 d50 (DExec.seq _ _ c50 c51 c57 d51 (DExec.seq _ _ c51 c52 c57 d52 (DExec.seq _ _ c52 c53 c57 d53 (DExec.seq _ _ c53 c54 c57 d54 (DExec.seq _ _ c54 c55 c57 d55 (DExec.seq _ _ c55 c56 c57 d56 (DExec.seq _ _ c56 c57 c57 d57 (DExec.skip c57)))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have k42 : c7.N 0 = 0 := by rw [e7, Function.update_of_ne (show (0:ℕ) ≠ 1132 by decide), Function.update_of_ne (show (0:ℕ) ≠ 1104 by decide), Function.update_of_ne (show (0:ℕ) ≠ 1131 by decide), Function.update_of_ne (show (0:ℕ) ≠ 1130 by decide), e6, Function.update_of_ne (show (0:ℕ) ≠ 1132 by decide), Function.update_of_ne (show (0:ℕ) ≠ 1103 by decide), Function.update_of_ne (show (0:ℕ) ≠ 1131 by decide), Function.update_of_ne (show (0:ℕ) ≠ 1130 by decide), e5, Function.update_of_ne (show (0:ℕ) ≠ 1102 by decide), e4, Function.update_of_ne (show (0:ℕ) ≠ 1101 by decide), e3, Function.update_of_ne (show (0:ℕ) ≠ 1100 by decide), e2, Function.update_of_ne (show (0:ℕ) ≠ 14 by decide)]; exact f1_0
  have k43 : c13.N 0 = 0 := by rw [e13, Function.update_of_ne (show (0:ℕ) ≠ 1108 by decide), e12, Function.update_of_ne (show (0:ℕ) ≠ 1108 by decide), e11, Function.update_of_ne (show (0:ℕ) ≠ 1121 by decide), e10, Function.update_of_ne (show (0:ℕ) ≠ 1107 by decide), e9, Function.update_of_ne (show (0:ℕ) ≠ 1106 by decide), e8, Function.update_of_ne (show (0:ℕ) ≠ 1105 by decide)]; exact k42
  have k44 : c19.N 0 = 0 := by rw [e19, Function.update_of_ne (show (0:ℕ) ≠ 1122 by decide), e18, Function.update_of_ne (show (0:ℕ) ≠ 7 by decide), e17, Function.update_of_ne (show (0:ℕ) ≠ 7 by decide), e16, Function.update_of_ne (show (0:ℕ) ≠ 1132 by decide), Function.update_of_ne (show (0:ℕ) ≠ 1110 by decide), Function.update_of_ne (show (0:ℕ) ≠ 1131 by decide), Function.update_of_ne (show (0:ℕ) ≠ 1130 by decide), e15, Function.update_of_ne (show (0:ℕ) ≠ 1109 by decide), e14, Function.update_of_ne (show (0:ℕ) ≠ 1132 by decide), Function.update_of_ne (show (0:ℕ) ≠ 1119 by decide), Function.update_of_ne (show (0:ℕ) ≠ 1131 by decide), Function.update_of_ne (show (0:ℕ) ≠ 1130 by decide)]; exact k43
  have k45 : c25.N 0 = 0 := by rw [e25, Function.update_of_ne (show (0:ℕ) ≠ 1111 by decide), e24, Function.update_of_ne (show (0:ℕ) ≠ 1111 by decide), e23, Function.update_of_ne (show (0:ℕ) ≠ 8 by decide), e22, Function.update_of_ne (show (0:ℕ) ≠ 8 by decide), e21, Function.update_of_ne (show (0:ℕ) ≠ 1123 by decide), e20, Function.update_of_ne (show (0:ℕ) ≠ 1123 by decide)]; exact k44
  have k46 : c31.N 0 = 0 := by rw [e31, Function.update_of_ne (show (0:ℕ) ≠ 1125 by decide), e30, Function.update_of_ne (show (0:ℕ) ≠ 1113 by decide), e29, Function.update_of_ne (show (0:ℕ) ≠ 1112 by decide), e28, Function.update_of_ne (show (0:ℕ) ≠ 1124 by decide), e27, Function.update_of_ne (show (0:ℕ) ≠ 1112 by decide), e26, Function.update_of_ne (show (0:ℕ) ≠ 1112 by decide)]; exact k45
  have k47 : c37.N 0 = 0 := by rw [e37, Function.update_of_ne (show (0:ℕ) ≠ 1115 by decide), e36, Function.update_of_ne (show (0:ℕ) ≠ 1115 by decide), e35, Function.update_of_ne (show (0:ℕ) ≠ 1115 by decide), e34, Function.update_of_ne (show (0:ℕ) ≠ 1114 by decide), e33, Function.update_of_ne (show (0:ℕ) ≠ 1125 by decide), e32, Function.update_of_ne (show (0:ℕ) ≠ 1125 by decide)]; exact k46
  have k48 : c43.N 0 = 0 := by rw [e43, Function.update_of_ne (show (0:ℕ) ≠ 1118 by decide), e42, Function.update_of_ne (show (0:ℕ) ≠ 1117 by decide), e41, Function.update_of_ne (show (0:ℕ) ≠ 1117 by decide), e40, Function.update_of_ne (show (0:ℕ) ≠ 1117 by decide), e39, Function.update_of_ne (show (0:ℕ) ≠ 1116 by decide), e38, Function.update_of_ne (show (0:ℕ) ≠ 1116 by decide)]; exact k47
  have k49 : c49.N 0 = 0 := by rw [e49, Function.update_of_ne (show (0:ℕ) ≠ 1126 by decide), e48, Function.update_of_ne (show (0:ℕ) ≠ 6 by decide), e47, Function.update_of_ne (show (0:ℕ) ≠ 6 by decide), e46, Function.update_of_ne (show (0:ℕ) ≠ 1126 by decide), e45, Function.update_of_ne (show (0:ℕ) ≠ 1126 by decide), e44, Function.update_of_ne (show (0:ℕ) ≠ 1118 by decide)]; exact k48
  have k50 : c55.N 0 = 0 := by rw [e55, Function.update_of_ne (show (0:ℕ) ≠ 1127 by decide), e54, Function.update_of_ne (show (0:ℕ) ≠ 1132 by decide), Function.update_of_ne (show (0:ℕ) ≠ 5 by decide), Function.update_of_ne (show (0:ℕ) ≠ 1131 by decide), Function.update_of_ne (show (0:ℕ) ≠ 1130 by decide), e53, Function.update_of_ne (show (0:ℕ) ≠ 15 by decide), e52, Function.update_of_ne (show (0:ℕ) ≠ 4 by decide), e51, Function.update_of_ne (show (0:ℕ) ≠ 4 by decide), e50, Function.update_of_ne (show (0:ℕ) ≠ 1126 by decide)]; exact k49
  have z0 : c57.N 0 = 0 := by rw [e57, Function.update_of_ne (show (0:ℕ) ≠ 9 by decide), e56, Function.update_of_ne (show (0:ℕ) ≠ 9 by decide)]; exact k50
  have z14 : c57.N 14 = 1 := by rw [e57, Function.update_of_ne (show (14:ℕ) ≠ 9 by decide), e56, Function.update_of_ne (show (14:ℕ) ≠ 9 by decide), e55, Function.update_of_ne (show (14:ℕ) ≠ 1127 by decide), e54, Function.update_of_ne (show (14:ℕ) ≠ 1132 by decide), Function.update_of_ne (show (14:ℕ) ≠ 5 by decide), Function.update_of_ne (show (14:ℕ) ≠ 1131 by decide), Function.update_of_ne (show (14:ℕ) ≠ 1130 by decide), e53, Function.update_of_ne (show (14:ℕ) ≠ 15 by decide)]; exact o53_1
  have z4 : c57.N 4 = initV52 Δ a b := by rw [e57, Function.update_of_ne (show (4:ℕ) ≠ 9 by decide), e56, Function.update_of_ne (show (4:ℕ) ≠ 9 by decide), e55, Function.update_of_ne (show (4:ℕ) ≠ 1127 by decide), e54, Function.update_of_ne (show (4:ℕ) ≠ 1132 by decide), Function.update_of_ne (show (4:ℕ) ≠ 5 by decide), Function.update_of_ne (show (4:ℕ) ≠ 1131 by decide), Function.update_of_ne (show (4:ℕ) ≠ 1130 by decide)]; exact o54_1
  have z5 : c57.N 5 = initV54 Δ a b := by rw [e57, Function.update_of_ne (show (5:ℕ) ≠ 9 by decide), e56, Function.update_of_ne (show (5:ℕ) ≠ 9 by decide), e55, Function.update_of_ne (show (5:ℕ) ≠ 1127 by decide)]; exact f54_5
  have z6 : c57.N 6 = initV48 Δ a b := by rw [e57, Function.update_of_ne (show (6:ℕ) ≠ 9 by decide), e56, Function.update_of_ne (show (6:ℕ) ≠ 9 by decide), e55, Function.update_of_ne (show (6:ℕ) ≠ 1127 by decide), e54, Function.update_of_ne (show (6:ℕ) ≠ 1132 by decide), Function.update_of_ne (show (6:ℕ) ≠ 5 by decide), Function.update_of_ne (show (6:ℕ) ≠ 1131 by decide), Function.update_of_ne (show (6:ℕ) ≠ 1130 by decide), e53, Function.update_of_ne (show (6:ℕ) ≠ 15 by decide)]; exact o53_0
  have z15 : c57.N 15 = initV53 Δ a b := by rw [e57, Function.update_of_ne (show (15:ℕ) ≠ 9 by decide), e56, Function.update_of_ne (show (15:ℕ) ≠ 9 by decide), e55, Function.update_of_ne (show (15:ℕ) ≠ 1127 by decide), e54, Function.update_of_ne (show (15:ℕ) ≠ 1132 by decide), Function.update_of_ne (show (15:ℕ) ≠ 5 by decide), Function.update_of_ne (show (15:ℕ) ≠ 1131 by decide), Function.update_of_ne (show (15:ℕ) ≠ 1130 by decide)]; exact f53_15
  have k51 : c29.N 7 = initV18 Δ a b := by rw [e29, Function.update_of_ne (show (7:ℕ) ≠ 1112 by decide), e28, Function.update_of_ne (show (7:ℕ) ≠ 1124 by decide), e27, Function.update_of_ne (show (7:ℕ) ≠ 1112 by decide), e26, Function.update_of_ne (show (7:ℕ) ≠ 1112 by decide), e25, Function.update_of_ne (show (7:ℕ) ≠ 1111 by decide), e24, Function.update_of_ne (show (7:ℕ) ≠ 1111 by decide)]; exact o24_1
  have k52 : c35.N 7 = initV18 Δ a b := by rw [e35, Function.update_of_ne (show (7:ℕ) ≠ 1115 by decide), e34, Function.update_of_ne (show (7:ℕ) ≠ 1114 by decide), e33, Function.update_of_ne (show (7:ℕ) ≠ 1125 by decide), e32, Function.update_of_ne (show (7:ℕ) ≠ 1125 by decide), e31, Function.update_of_ne (show (7:ℕ) ≠ 1125 by decide), e30, Function.update_of_ne (show (7:ℕ) ≠ 1113 by decide)]; exact k51
  have k53 : c41.N 7 = initV18 Δ a b := by rw [e41, Function.update_of_ne (show (7:ℕ) ≠ 1117 by decide), e40, Function.update_of_ne (show (7:ℕ) ≠ 1117 by decide), e39, Function.update_of_ne (show (7:ℕ) ≠ 1116 by decide), e38, Function.update_of_ne (show (7:ℕ) ≠ 1116 by decide), e37, Function.update_of_ne (show (7:ℕ) ≠ 1115 by decide), e36, Function.update_of_ne (show (7:ℕ) ≠ 1115 by decide)]; exact k52
  have k54 : c47.N 7 = initV18 Δ a b := by rw [e47, Function.update_of_ne (show (7:ℕ) ≠ 6 by decide), e46, Function.update_of_ne (show (7:ℕ) ≠ 1126 by decide), e45, Function.update_of_ne (show (7:ℕ) ≠ 1126 by decide), e44, Function.update_of_ne (show (7:ℕ) ≠ 1118 by decide), e43, Function.update_of_ne (show (7:ℕ) ≠ 1118 by decide), e42, Function.update_of_ne (show (7:ℕ) ≠ 1117 by decide)]; exact k53
  have k55 : c53.N 7 = initV18 Δ a b := by rw [e53, Function.update_of_ne (show (7:ℕ) ≠ 15 by decide), e52, Function.update_of_ne (show (7:ℕ) ≠ 4 by decide), e51, Function.update_of_ne (show (7:ℕ) ≠ 4 by decide), e50, Function.update_of_ne (show (7:ℕ) ≠ 1126 by decide), e49, Function.update_of_ne (show (7:ℕ) ≠ 1126 by decide), e48, Function.update_of_ne (show (7:ℕ) ≠ 6 by decide)]; exact k54
  have z7 : c57.N 7 = initV18 Δ a b := by rw [e57, Function.update_of_ne (show (7:ℕ) ≠ 9 by decide), e56, Function.update_of_ne (show (7:ℕ) ≠ 9 by decide), e55, Function.update_of_ne (show (7:ℕ) ≠ 1127 by decide), e54, Function.update_of_ne (show (7:ℕ) ≠ 1132 by decide), Function.update_of_ne (show (7:ℕ) ≠ 5 by decide), Function.update_of_ne (show (7:ℕ) ≠ 1131 by decide), Function.update_of_ne (show (7:ℕ) ≠ 1130 by decide)]; exact k55
  have k56 : c31.N 8 = initV23 Δ a b := by rw [e31, Function.update_of_ne (show (8:ℕ) ≠ 1125 by decide), e30, Function.update_of_ne (show (8:ℕ) ≠ 1113 by decide), e29, Function.update_of_ne (show (8:ℕ) ≠ 1112 by decide), e28, Function.update_of_ne (show (8:ℕ) ≠ 1124 by decide), e27, Function.update_of_ne (show (8:ℕ) ≠ 1112 by decide), e26, Function.update_of_ne (show (8:ℕ) ≠ 1112 by decide)]; exact o26_1
  have k57 : c37.N 8 = initV23 Δ a b := by rw [e37, Function.update_of_ne (show (8:ℕ) ≠ 1115 by decide), e36, Function.update_of_ne (show (8:ℕ) ≠ 1115 by decide), e35, Function.update_of_ne (show (8:ℕ) ≠ 1115 by decide), e34, Function.update_of_ne (show (8:ℕ) ≠ 1114 by decide), e33, Function.update_of_ne (show (8:ℕ) ≠ 1125 by decide), e32, Function.update_of_ne (show (8:ℕ) ≠ 1125 by decide)]; exact k56
  have k58 : c43.N 8 = initV23 Δ a b := by rw [e43, Function.update_of_ne (show (8:ℕ) ≠ 1118 by decide), e42, Function.update_of_ne (show (8:ℕ) ≠ 1117 by decide), e41, Function.update_of_ne (show (8:ℕ) ≠ 1117 by decide), e40, Function.update_of_ne (show (8:ℕ) ≠ 1117 by decide), e39, Function.update_of_ne (show (8:ℕ) ≠ 1116 by decide), e38, Function.update_of_ne (show (8:ℕ) ≠ 1116 by decide)]; exact k57
  have k59 : c49.N 8 = initV23 Δ a b := by rw [e49, Function.update_of_ne (show (8:ℕ) ≠ 1126 by decide), e48, Function.update_of_ne (show (8:ℕ) ≠ 6 by decide), e47, Function.update_of_ne (show (8:ℕ) ≠ 6 by decide), e46, Function.update_of_ne (show (8:ℕ) ≠ 1126 by decide), e45, Function.update_of_ne (show (8:ℕ) ≠ 1126 by decide), e44, Function.update_of_ne (show (8:ℕ) ≠ 1118 by decide)]; exact k58
  have k60 : c55.N 8 = initV23 Δ a b := by rw [e55, Function.update_of_ne (show (8:ℕ) ≠ 1127 by decide), e54, Function.update_of_ne (show (8:ℕ) ≠ 1132 by decide), Function.update_of_ne (show (8:ℕ) ≠ 5 by decide), Function.update_of_ne (show (8:ℕ) ≠ 1131 by decide), Function.update_of_ne (show (8:ℕ) ≠ 1130 by decide), e53, Function.update_of_ne (show (8:ℕ) ≠ 15 by decide), e52, Function.update_of_ne (show (8:ℕ) ≠ 4 by decide), e51, Function.update_of_ne (show (8:ℕ) ≠ 4 by decide), e50, Function.update_of_ne (show (8:ℕ) ≠ 1126 by decide)]; exact k59
  have z8 : c57.N 8 = initV23 Δ a b := by rw [e57, Function.update_of_ne (show (8:ℕ) ≠ 9 by decide), e56, Function.update_of_ne (show (8:ℕ) ≠ 9 by decide)]; exact k60
  have z9 : c57.N 9 = initV57 Δ a b := f57_9
  refine ⟨z0, z14, z4, z5, z6, z15, z7, z8, z9, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi1 hi2
    simp only [initGlob, rZ, rK, rK2, rH, rEN, rED, rFS, rONE, rHm1, List.mem_cons,
      List.not_mem_nil, or_false, not_or] at hi2
    obtain ⟨q0, q4, q5, q6, q7, q8, q9, q14, q15⟩ := hi2
    have fr1 : c8.N i = c0.N i := by rw [e8, Function.update_of_ne (init_ne_blk hi1 (show (1105:ℕ) / 100 = 11 by decide)), e7, Function.update_of_ne (init_ne_blk hi1 (show (1132:ℕ) / 100 = 11 by decide)), Function.update_of_ne (init_ne_blk hi1 (show (1104:ℕ) / 100 = 11 by decide)), Function.update_of_ne (init_ne_blk hi1 (show (1131:ℕ) / 100 = 11 by decide)), Function.update_of_ne (init_ne_blk hi1 (show (1130:ℕ) / 100 = 11 by decide)), e6, Function.update_of_ne (init_ne_blk hi1 (show (1132:ℕ) / 100 = 11 by decide)), Function.update_of_ne (init_ne_blk hi1 (show (1103:ℕ) / 100 = 11 by decide)), Function.update_of_ne (init_ne_blk hi1 (show (1131:ℕ) / 100 = 11 by decide)), Function.update_of_ne (init_ne_blk hi1 (show (1130:ℕ) / 100 = 11 by decide)), e5, Function.update_of_ne (init_ne_blk hi1 (show (1102:ℕ) / 100 = 11 by decide)), e4, Function.update_of_ne (init_ne_blk hi1 (show (1101:ℕ) / 100 = 11 by decide)), e3, Function.update_of_ne (init_ne_blk hi1 (show (1100:ℕ) / 100 = 11 by decide)), e2, Function.update_of_ne (q14), e1, Function.update_of_ne (q0)]
    have fr2 : c16.N i = c8.N i := by rw [e16, Function.update_of_ne (init_ne_blk hi1 (show (1132:ℕ) / 100 = 11 by decide)), Function.update_of_ne (init_ne_blk hi1 (show (1110:ℕ) / 100 = 11 by decide)), Function.update_of_ne (init_ne_blk hi1 (show (1131:ℕ) / 100 = 11 by decide)), Function.update_of_ne (init_ne_blk hi1 (show (1130:ℕ) / 100 = 11 by decide)), e15, Function.update_of_ne (init_ne_blk hi1 (show (1109:ℕ) / 100 = 11 by decide)), e14, Function.update_of_ne (init_ne_blk hi1 (show (1132:ℕ) / 100 = 11 by decide)), Function.update_of_ne (init_ne_blk hi1 (show (1119:ℕ) / 100 = 11 by decide)), Function.update_of_ne (init_ne_blk hi1 (show (1131:ℕ) / 100 = 11 by decide)), Function.update_of_ne (init_ne_blk hi1 (show (1130:ℕ) / 100 = 11 by decide)), e13, Function.update_of_ne (init_ne_blk hi1 (show (1108:ℕ) / 100 = 11 by decide)), e12, Function.update_of_ne (init_ne_blk hi1 (show (1108:ℕ) / 100 = 11 by decide)), e11, Function.update_of_ne (init_ne_blk hi1 (show (1121:ℕ) / 100 = 11 by decide)), e10, Function.update_of_ne (init_ne_blk hi1 (show (1107:ℕ) / 100 = 11 by decide)), e9, Function.update_of_ne (init_ne_blk hi1 (show (1106:ℕ) / 100 = 11 by decide))]
    have fr3 : c24.N i = c16.N i := by rw [e24, Function.update_of_ne (init_ne_blk hi1 (show (1111:ℕ) / 100 = 11 by decide)), e23, Function.update_of_ne (q8), e22, Function.update_of_ne (q8), e21, Function.update_of_ne (init_ne_blk hi1 (show (1123:ℕ) / 100 = 11 by decide)), e20, Function.update_of_ne (init_ne_blk hi1 (show (1123:ℕ) / 100 = 11 by decide)), e19, Function.update_of_ne (init_ne_blk hi1 (show (1122:ℕ) / 100 = 11 by decide)), e18, Function.update_of_ne (q7), e17, Function.update_of_ne (q7)]
    have fr4 : c32.N i = c24.N i := by rw [e32, Function.update_of_ne (init_ne_blk hi1 (show (1125:ℕ) / 100 = 11 by decide)), e31, Function.update_of_ne (init_ne_blk hi1 (show (1125:ℕ) / 100 = 11 by decide)), e30, Function.update_of_ne (init_ne_blk hi1 (show (1113:ℕ) / 100 = 11 by decide)), e29, Function.update_of_ne (init_ne_blk hi1 (show (1112:ℕ) / 100 = 11 by decide)), e28, Function.update_of_ne (init_ne_blk hi1 (show (1124:ℕ) / 100 = 11 by decide)), e27, Function.update_of_ne (init_ne_blk hi1 (show (1112:ℕ) / 100 = 11 by decide)), e26, Function.update_of_ne (init_ne_blk hi1 (show (1112:ℕ) / 100 = 11 by decide)), e25, Function.update_of_ne (init_ne_blk hi1 (show (1111:ℕ) / 100 = 11 by decide))]
    have fr5 : c40.N i = c32.N i := by rw [e40, Function.update_of_ne (init_ne_blk hi1 (show (1117:ℕ) / 100 = 11 by decide)), e39, Function.update_of_ne (init_ne_blk hi1 (show (1116:ℕ) / 100 = 11 by decide)), e38, Function.update_of_ne (init_ne_blk hi1 (show (1116:ℕ) / 100 = 11 by decide)), e37, Function.update_of_ne (init_ne_blk hi1 (show (1115:ℕ) / 100 = 11 by decide)), e36, Function.update_of_ne (init_ne_blk hi1 (show (1115:ℕ) / 100 = 11 by decide)), e35, Function.update_of_ne (init_ne_blk hi1 (show (1115:ℕ) / 100 = 11 by decide)), e34, Function.update_of_ne (init_ne_blk hi1 (show (1114:ℕ) / 100 = 11 by decide)), e33, Function.update_of_ne (init_ne_blk hi1 (show (1125:ℕ) / 100 = 11 by decide))]
    have fr6 : c48.N i = c40.N i := by rw [e48, Function.update_of_ne (q6), e47, Function.update_of_ne (q6), e46, Function.update_of_ne (init_ne_blk hi1 (show (1126:ℕ) / 100 = 11 by decide)), e45, Function.update_of_ne (init_ne_blk hi1 (show (1126:ℕ) / 100 = 11 by decide)), e44, Function.update_of_ne (init_ne_blk hi1 (show (1118:ℕ) / 100 = 11 by decide)), e43, Function.update_of_ne (init_ne_blk hi1 (show (1118:ℕ) / 100 = 11 by decide)), e42, Function.update_of_ne (init_ne_blk hi1 (show (1117:ℕ) / 100 = 11 by decide)), e41, Function.update_of_ne (init_ne_blk hi1 (show (1117:ℕ) / 100 = 11 by decide))]
    have fr7 : c56.N i = c48.N i := by rw [e56, Function.update_of_ne (q9), e55, Function.update_of_ne (init_ne_blk hi1 (show (1127:ℕ) / 100 = 11 by decide)), e54, Function.update_of_ne (init_ne_blk hi1 (show (1132:ℕ) / 100 = 11 by decide)), Function.update_of_ne (q5), Function.update_of_ne (init_ne_blk hi1 (show (1131:ℕ) / 100 = 11 by decide)), Function.update_of_ne (init_ne_blk hi1 (show (1130:ℕ) / 100 = 11 by decide)), e53, Function.update_of_ne (q15), e52, Function.update_of_ne (q4), e51, Function.update_of_ne (q4), e50, Function.update_of_ne (init_ne_blk hi1 (show (1126:ℕ) / 100 = 11 by decide)), e49, Function.update_of_ne (init_ne_blk hi1 (show (1126:ℕ) / 100 = 11 by decide))]
    have fr8 : c57.N i = c56.N i := by rw [e57, Function.update_of_ne (q9)]
    rw [fr8, fr7, fr6, fr5, fr4, fr3, fr2, fr1]
  · rw [g57, g56, g55, g54, g53, g52, g51, g50, g49, g48, g47, g46, g45, g44, g43, g42, g41, g40, g39, g38, g37, g36, g35, g34, g33, g32, g31, g30, g29, g28, g27, g26, g25, g24, g23, g22, g21, g20, g19, g18, g17, g16, g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1]; simp only [initCost, Nat.add_assoc]
  · rw [gb57, gb56, gb55, gb54, gb53, gb52, gb51, gb50, gb49, gb48, gb47, gb46, gb45, gb44, gb43, gb42, gb41, gb40, gb39, gb38, gb37, gb36, gb35, gb34, gb33, gb32, gb31, gb30, gb29, gb28, gb27, gb26, gb25, gb24, gb23, gb22, gb21, gb20, gb19, gb18, gb17, gb16, gb15, gb14, gb13, gb12, gb11, gb10, gb9, gb8, gb7, gb6, gb5, gb4, gb3, gb2, gb1]; simp only [initCost, Nat.add_assoc]
  · rw [l57, l56, l55, l54, l53, l52, l51, l50, l49, l48, l47, l46, l45, l44, l43, l42, l41, l40, l39, l38, l37, l36, l35, l34, l33, l32, l31, l30, l29, l28, l27, l26, l25, l24, l23, l22, l21, l20, l19, l18, l17, l16, l15, l14, l13, l12, l11, l10, l9, l8, l7, l6, l5, l4, l3, l2, l1]
  · rw [a57, a56, a55, a54, a53, a52, a51, a50, a49, a48, a47, a46, a45, a44, a43, a42, a41, a40, a39, a38, a37, a36, a35, a34, a33, a32, a31, a30, a29, a28, a27, a26, a25, a24, a23, a22, a21, a20, a19, a18, a17, a16, a15, a14, a13, a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1]
  · rw [lm57, lm56, lm55, lm54, lm53, lm52, lm51, lm50, lm49, lm48, lm47, lm46, lm45, lm44, lm43, lm42, lm41, lm40, lm39, lm38, lm37, lm36, lm35, lm34, lm33, lm32, lm31, lm30, lm29, lm28, lm27, lm26, lm25, lm24, lm23, lm22, lm21, lm20, lm19, lm18, lm17, lm16, lm15, lm14, lm13, lm12, lm11, lm10, lm9, lm8, lm7, lm6, lm5, lm4, lm3, lm2, lm1]
  · rw [nm57, nm56, nm55, nm54, nm53, nm52, nm51, nm50, nm49, nm48, nm47, nm46, nm45, nm44, nm43, nm42, nm41, nm40, nm39, nm38, nm37, nm36, nm35, nm34, nm33, nm32, nm31, nm30, nm29, nm28, nm27, nm26, nm25, nm24, nm23, nm22, nm21, nm20, nm19, nm18, nm17, nm16, nm15, nm14, nm13, nm12, nm11, nm10, nm9, nm8, nm7, nm6, nm5, nm4, nm3, nm2, nm1]
  · rw [am57, am56, am55, am54, am53, am52, am51, am50, am49, am48, am47, am46, am45, am44, am43, am42, am41, am40, am39, am38, am37, am36, am35, am34, am33, am32, am31, am30, am29, am28, am27, am26, am25, am24, am23, am22, am21, am20, am19, am18, am17, am16, am15, am14, am13, am12, am11, am10, am9, am8, am7, am6, am5, am4, am3, am2, am1]
  · rw [r57, r56, r55, r54, r53, r52, r51, r50, r49, r48, r47, r46, r45, r44, r43, r42, r41, r40, r39, r38, r37, r36, r35, r34, r33, r32, r31, r30, r29, r28, r27, r26, r25, r24, r23, r22, r21, r20, r19, r18, r17, r16, r15, r14, r13, r12, r11, r10, r9, r8, r7, r6, r5, r4, r3, r2, r1]

theorem init_vals (Δ a b : ℕ) :
    initV52 Δ a b = (initKnum Δ a b + initKden Δ a b - 1) / initKden Δ a b + 1 ∧
    initV48 Δ a b = (initHnum Δ a b + initHden Δ a b - 1) / initHden Δ a b + 1 ∧
    initV53 Δ a b = initV48 Δ a b - 1 ∧ initV54 Δ a b = 2 ^ initV52 Δ a b ∧
    initV18 Δ a b = etaN Δ a b ∧ initV23 Δ a b = etaD Δ a b ∧ initV57 Δ a b = fsz Δ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp only [initV3, initV4, initV5, initV6, initV7, initV8, initV9, initV10, initV12, initV13, initV14, initV15, initV16, initV17, initV18, initV20, initV21, initV22, initV23, initV24, initV25, initV26, initV27, initV29, initV30, initV31, initV32, initV33, initV34, initV35, initV36, initV37, initV38, initV39, initV40, initV41, initV42, initV43, initV44, initV45, initV46, initV47, initV48, initV49, initV50, initV51, initV52, initV53, initV54, initV56, initV57, initKnum, initKden, initHnum, initHden, initYN, initYD, initDN, initDD,
    initGN, initGD, initRN, initRD, etaN, etaD, fsz]

theorem initCode_spec : InitSpec initCode := by
  refine ⟨initCode_WF, fun Δ lam hs => ⟨initCost Δ lam.num.toNat lam.den, fun O c hD hA hB => ?_⟩⟩
  obtain ⟨_, _, hk, hh⟩ := init_math Δ lam hs
  obtain ⟨v4, v6, v15, v5, v7, v8, v9⟩ := init_vals Δ lam.num.toNat lam.den
  obtain ⟨c', hd, z0, z14, z4, z5, z6, z15, z7, z8, z9, hfr, hw, hb, hl, ha, hlm, hnm, ham, hr⟩ :=
    init_run Δ lam.num.toNat lam.den O c hD hA hB
  have p1 : c'.N 1 = c.N 1 := hfr 1 (by decide) (by decide)
  have p2 : c'.N 2 = c.N 2 := hfr 2 (by decide) (by decide)
  have p3 : c'.N 3 = c.N 3 := hfr 3 (by decide) (by decide)
  refine ⟨c', hd, ?_, ⟨?_, ?_, hr⟩, ⟨hlm, hnm, ham⟩, ⟨by omega, by omega⟩⟩
  · refine ⟨z0, z14, p1.trans hD, p2.trans hA, p3.trans hB, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [z4, v4, hk]
    · rw [z5, v5, v4, hk]
    · rw [z6, v6, hh]
    · rw [z15, v15, v6, hh]
    · rw [z7, v7]
    · rw [z8, v8]
    · rw [z9, v9]
  · intro i hi1 hi2
    exact hfr i (by simpa using hi1) hi2
  · intro i _
    exact ⟨by rw [hl], by rw [ha]⟩

end HCLS

end


