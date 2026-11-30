-- Prove2me | Definitions.hex_f8.hex_1e.Def_HCLS_C5
-- name    : HCLS_C5
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T13:03:36.508051+00:00
-- url     : https://prove2.me/theorems/f81e130f-25cc-5cf5-b759-17be25be0e8f
-- title:
--   HCLS library C5: node preparation
-- statement:
--   Library unit for the hard-core local sampler (simplified rational factory): verified machine code that, for the vertex of a frame, computes its residual neighbors, the depth-h rounded unfolding centers and scales of all children, and the natural-number local quantities (sign coefficient, tail mass, common denominator) of the factory step.
-- source:
--   Library for: Thomas Chen, Perfect Local Sampling and Subquadratic Counting below the Hard-Core Uniqueness Threshold, STOC 2027 submission #462, Theorem 1 (simplified rational-coefficient factory).

import Definitions.hex_91.hex_4e.Def_HCLS_B2
import Definitions.hex_74.hex_9c.Def_HCLS_B3

section
namespace HCLS
open HardCoreLocalSampling.Local

def ndSl : List Instr → Stmt
  | [] => .skip
  | i :: l => .seq (.ins i) (ndSl l)

def ndRun (O : Oracle) (c : Config) : List Instr → Config
  | [] => c
  | i :: l => ndRun O (exec O (fun _ => false) noExt c i) l

def ND_ops (V lb : ℕ) (c : Config) : Instr → Prop
  | .nconst _ v => v ≤ V
  | .ncopy _ s => c.N s ≤ V
  | .add _ x y => c.N x ≤ V ∧ c.N y ≤ V
  | .sub _ x y => c.N x ≤ V ∧ c.N y ≤ V
  | .mul _ x y => c.N x ≤ V ∧ c.N y ≤ V
  | .n2a _ s => c.N s ≤ V
  | .nload _ a => c.A a ≤ V ∧ c.Nm (c.A a) ≤ V
  | .nstore a s => c.A a ≤ V ∧ c.N s ≤ V
  | .lload _ a => c.A a ≤ V ∧ Nat.size (c.Lm (c.A a)) ≤ lb
  | _ => False

def ND_allops (O : Oracle) (V lb : ℕ) (c : Config) : List Instr → Prop
  | [] => True
  | i :: l => ND_ops V lb c i ∧ ND_allops O V lb (exec O (fun _ => false) noExt c i) l

theorem ND_sz {x V : ℕ} (h : x ≤ V) : sz x ≤ V :=
  Nat.size_le.mpr (lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) h))

theorem ND_cost (O : Oracle) (V lb : ℕ) (c : Config) (i : Instr) (h : ND_ops V lb c i) :
    (exec O (fun _ => false) noExt c i).word ≤ c.word + 4 * (V + 1) ^ 2 ∧
      (exec O (fun _ => false) noExt c i).bit ≤ c.bit + 4 * (lb + 1) * (V + 1) ^ 2 := by
  have hV : 1 ≤ (V + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hV2 : V + 1 ≤ (V + 1) ^ 2 := by nlinarith
  have hlb : (V + 1) ^ 2 ≤ (lb + 1) * (V + 1) ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
  cases i <;> simp only [ND_ops] at h <;> simp only [exec, Config.charge, Config.next]
  case lload d a =>
    obtain ⟨h1, h2⟩ := h
    have := ND_sz h1
    constructor <;> nlinarith
  case n2a d s =>
    have := ND_sz h
    constructor <;> nlinarith
  case nconst d v =>
    have := ND_sz h
    constructor <;> nlinarith
  case ncopy d s =>
    have := ND_sz h
    constructor <;> nlinarith
  case nload d a =>
    obtain ⟨h1, h2⟩ := h
    have := ND_sz h1; have := ND_sz h2
    constructor <;> nlinarith
  case nstore a s =>
    obtain ⟨h1, h2⟩ := h
    have := ND_sz h1; have := ND_sz h2
    constructor <;> nlinarith
  case add d x y =>
    obtain ⟨h1, h2⟩ := h
    have := ND_sz h1; have := ND_sz h2; have := ND_sz (show c.N x + c.N y ≤ 2 * V by omega)
    constructor <;> nlinarith
  case sub d x y =>
    obtain ⟨h1, h2⟩ := h
    have := ND_sz h1; have := ND_sz h2
    have := ND_sz (show c.N x - c.N y ≤ V by omega)
    constructor <;> nlinarith
  case mul d x y =>
    obtain ⟨h1, h2⟩ := h
    have := ND_sz h1; have := ND_sz h2
    constructor <;> nlinarith

def ND_isFlip : Instr → Bool
  | .flip _ => true
  | _ => false

theorem ND_run (O : Oracle) : ∀ (l : List Instr), (l.all fun i => !ND_isFlip i) = true →
    ∀ c, DExec O noExt (ndSl l) c (ndRun O c l)
  | [], _, c => DExec.skip c
  | i :: l, hl, c => by
      simp only [List.all_cons, Bool.and_eq_true] at hl
      exact DExec.seq _ _ c _ _ (DExec.ins i c (fun d hd => by subst hd; simp [ND_isFlip] at hl))
        (ND_run O l hl.2 _)

theorem ND_run_cost (O : Oracle) (V lb : ℕ) : ∀ (l : List Instr) (c : Config),
    ND_allops O V lb c l →
    (ndRun O c l).word ≤ c.word + l.length * (4 * (V + 1) ^ 2) ∧
      (ndRun O c l).bit ≤ c.bit + l.length * (4 * (lb + 1) * (V + 1) ^ 2)
  | [], c, _ => by simp [ndRun]
  | i :: l, c, h => by
      obtain ⟨h1, h2⟩ := h
      have e1 := ND_cost O V lb c i h1
      have e2 := ND_run_cost O V lb l _ h2
      simp only [ndRun, List.length_cons]
      constructor <;> nlinarith [e1.1, e1.2, e2.1, e2.2]

theorem ND_sl_wf : ∀ l : List Instr, (∀ i ∈ l, instrPlain i = true) → (ndSl l).WF = true
  | [], _ => rfl
  | i :: l, h => by
      simp only [ndSl, Stmt.WF, Bool.and_eq_true]
      exact ⟨h i (by simp), ND_sl_wf l (fun i' hi' => h i' (by simp [hi']))⟩

theorem ND_loop (O : Oracle) (C : Cond) (s : Stmt) (Inv : ℕ → Config → Prop) (n : ℕ)
    (hstep : ∀ i < n, ∀ c, Inv i c → C.holds c = true ∧
      ∃ c₁, DExec O noExt s (C.after c) c₁ ∧ Inv (i + 1) (jmpC c₁))
    (hend : ∀ c, Inv n c → C.holds c = false) :
    ∀ c, Inv 0 c → ∃ c', Inv n c' ∧ DExec O noExt (.loop C s) c (jmpC (C.after c')) := by
  have key : ∀ m, m ≤ n → ∀ c, Inv (n - m) c →
      ∃ c', Inv n c' ∧ DExec O noExt (.loop C s) c (jmpC (C.after c')) := by
    intro m
    induction m with
    | zero =>
      intro _ c hc
      simp only [Nat.sub_zero] at hc
      exact ⟨c, hc, DExec.loopF C s c (hend c hc)⟩
    | succ m ih =>
      intro hm c hc
      obtain ⟨hh, c₁, hd, hi⟩ := hstep (n - (m + 1)) (by omega) c hc
      have : n - (m + 1) + 1 = n - m := by omega
      rw [this] at hi
      obtain ⟨c', h1, h2⟩ := ih (by omega) _ hi
      exact ⟨c', h1, DExec.loopT C s c c₁ _ hh hd h2⟩
  intro c hc
  exact key n le_rfl c (by simpa using hc)

theorem ND_rf_trans {bs bs' B g g' : List ℕ} {c₁ c₂ c₃ : Config}
    (h1 : RegFrame bs g c₁ c₂) (h2 : RegFrame bs' g' c₂ c₃)
    (hb : ∀ b ∈ bs, b ∈ B) (hb' : ∀ b ∈ bs', b ∈ B) (hg : ∀ x ∈ g, x / 100 ∈ B)
    (hg' : ∀ x ∈ g', x / 100 ∈ B) : RegFrame B [] c₁ c₃ := by
  obtain ⟨a1, b1, r1⟩ := h1
  obtain ⟨a2, b2, r2⟩ := h2
  refine ⟨fun i hi _ => ?_, fun i hi => ?_, r2.trans r1⟩
  · rw [a2 i (fun h => hi (hb' _ h)) (fun h => hi (hg' _ h)),
      a1 i (fun h => hi (hb _ h)) (fun h => hi (hg _ h))]
  · obtain ⟨x1, y1⟩ := b1 i (fun h => hi (hb _ h))
    obtain ⟨x2, y2⟩ := b2 i (fun h => hi (hb' _ h))
    exact ⟨x2.trans x1, y2.trans y1⟩

theorem ND_rf_refl (B : List ℕ) (c : Config) : RegFrame B [] c c :=
  ⟨fun _ _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩, rfl⟩

theorem ND_mb_trans {lo lo' : ℕ} {c₁ c₂ c₃ : Config} (h1 : MemBelow lo c₁ c₂) (h2 : MemBelow lo' c₂ c₃)
    (h : lo ≤ lo') : MemBelow lo c₁ c₃ := by
  intro a ha
  obtain ⟨x1, y1, z1⟩ := h1 a ha
  obtain ⟨x2, y2, z2⟩ := h2 a (by omega)
  exact ⟨x2.trans x1, y2.trans y1, z2.trans z1⟩

theorem ND_ctxOf_congr (Δ t : ℕ) (c c' : Config) (hcur : ∀ j < t, frCur Δ c j ≤ Δ + 1)
    (hm : MemBelow (fb Δ t) c c') : ctxOf Δ c' t = ctxOf Δ c t := by
  unfold ctxOf
  apply List.flatMap_congr
  intro j hj
  rw [List.mem_range] at hj
  have hfb : fb Δ j + fsz Δ ≤ fb Δ t := by
    unfold fb; rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj
  have hcj := hcur j hj
  have hfs : fsz Δ = 4 * Δ + 8 := rfl
  have e1 : c'.Nm (fb Δ j + oCur) = c.Nm (fb Δ j + oCur) := (hm _ (by simp [oCur]; omega)).2.1
  have e2 : c'.Lm (fb Δ j) = c.Lm (fb Δ j) := (hm _ (by omega)).1
  unfold frCtx frCur frV
  rw [e1, e2]
  split_ifs with h0
  · rfl
  · congr 1
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    unfold frCur at hcj
    exact (hm _ (by omega)).1

theorem ND_frCur_congr (Δ t : ℕ) (c c' : Config) (hm : MemBelow (fb Δ t) c c') :
    ∀ j < t, frCur Δ c' j = frCur Δ c j := by
  intro j hj
  have hfb : fb Δ j + fsz Δ ≤ fb Δ t := by
    unfold fb; rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj
  have hfs : fsz Δ = 4 * Δ + 8 := rfl
  exact (hm _ (by simp [oCur]; omega)).2.1

def ND_wr (B : List ℕ) : Instr → Bool
  | .nconst d _ => decide (d / 100 ∈ B)
  | .ncopy d _ => decide (d / 100 ∈ B)
  | .add d _ _ => decide (d / 100 ∈ B)
  | .sub d _ _ => decide (d / 100 ∈ B)
  | .mul d _ _ => decide (d / 100 ∈ B)
  | .nload d _ => decide (d / 100 ∈ B)
  | .n2a d _ => decide (d / 100 ∈ B)
  | .lload d _ => decide (d / 100 ∈ B)
  | .nstore _ _ => true
  | _ => false

theorem ND_wr_exec (O : Oracle) (B : List ℕ) (c : Config) (i : Instr) (h : ND_wr B i = true) :
    RegFrame B [] c (exec O (fun _ => false) noExt c i) := by
  refine ⟨fun r hr _ => ?_, fun r hr => ?_, ?_⟩ <;>
  cases i <;> simp only [ND_wr, decide_eq_true_eq, reduceCtorEq] at h <;>
    simp only [exec, Config.charge, Config.next, Function.update_apply] <;>
    (try split_ifs with hh) <;> (try subst hh) <;> (try exact absurd h hr) <;> simp

theorem ND_wr_run (O : Oracle) (B : List ℕ) : ∀ (l : List Instr), (l.all (ND_wr B)) = true →
    ∀ c, RegFrame B [] c (ndRun O c l)
  | [], _, c => ND_rf_refl B c
  | i :: l, h, c => by
      simp only [List.all_cons, Bool.and_eq_true] at h
      exact ND_rf_trans (ND_wr_exec O B c i h.1) (ND_wr_run O B l h.2 _)
        (fun b hb => hb) (fun b hb => hb) (by simp) (by simp)

def ndSetup : List Instr := [.mul 510 9 500, .ncopy 200 500]
def ndPre : List Instr := [.n2a 500 510, .nload 511 500, .nconst 512 0, .add 514 510 14,
  .ncopy 530 5, .nconst 531 1, .nconst 532 1, .nconst 533 1]
def ndC : List Instr := [.add 513 512 14, .n2a 501 514, .nstore 501 513, .add 515 514 512,
  .n2a 502 515, .lload 300 502, .add 300 500 14, .ncopy 301 6]
def ndD : List Instr := [.nconst 518 8, .add 517 510 518, .add 517 517 512, .n2a 503 517,
  .nstore 503 302, .add 536 5 302, .nconst 518 4, .mul 520 518 302, .mul 1300 520 536]
def ndE : List Instr := [.nconst 518 2, .mul 521 518 1, .add 522 517 521, .n2a 504 522,
  .nstore 504 1301, .mul 530 530 5, .mul 531 531 536, .mul 537 8 536, .mul 532 532 537,
  .mul 538 7 1301, .sub 539 537 538, .mul 533 533 539, .add 512 512 14]
def ndF1 : List Instr := [.n2a 501 514, .nstore 501 0, .nconst 518 4, .add 540 510 518,
  .n2a 505 540, .nload 541 505, .nconst 518 5, .add 540 510 518, .n2a 505 540, .nload 542 505]
def ndF2 : List Instr := [.mul 543 2 530, .mul 543 543 8, .mul 544 3 531, .mul 544 544 541,
  .mul 544 544 8, .mul 545 3 531, .mul 545 545 7, .mul 545 545 542, .sub 546 543 544,
  .sub 547 544 543, .add 546 546 547, .mul 502 546 533, .sub 548 532 533, .mul 548 543 548,
  .add 503 502 548, .mul 504 545 533]

def ndBody (unf sqrt : Stmt) : Stmt :=
  .seq (ndSl ndC) (.seq unf (.seq (ndSl ndD) (.seq sqrt (ndSl ndE))))

def ndSign : Stmt := .ite (.njlt 543 544) (.ins (.nconst 501 0)) (.ins (.nconst 501 1))

def nodeCode (resid unf sqrt : Stmt) : Stmt :=
  .seq (ndSl ndSetup) (.seq resid (.seq (ndSl ndPre)
    (.seq (.loop (.njlt 512 511) (ndBody unf sqrt))
      (.seq (ndSl ndF1) (.seq (ndSl ndF2) ndSign)))))

theorem nodeCode_wf (resid unf sqrt : Stmt) (h1 : resid.WF = true) (h2 : unf.WF = true)
    (h3 : sqrt.WF = true) : (nodeCode resid unf sqrt).WF = true := by
  have e : ∀ l : List Instr, (∀ i ∈ l, instrPlain i = true) → (ndSl l).WF = true := ND_sl_wf
  simp only [nodeCode, ndBody, ndSign, Stmt.WF, Bool.and_eq_true, h1, h2, h3]
  and_intros <;> first | exact e _ (by decide) | rfl | trivial

section Data
variable (O : Oracle) (Δ : ℕ) (lam : ℚ) (c0 : Config)

def ndL : List ℕ := ctxOf Δ c0 (c0.N 500)
def ndV : ℕ := frV Δ c0 (c0.N 500)
def ndUs : List ℕ := residO O Δ (ndL Δ c0) (ndV Δ c0)
def ndRs (i : ℕ) : ℕ :=
  unfoldO O Δ lam (kP Δ lam) (hP Δ lam) (ndL Δ c0 ++ ndV Δ c0 :: (ndUs O Δ c0).take i)
    ((ndUs O Δ c0).getD i 0)
def ndP1 (i : ℕ) : ℕ := ((List.range i).map fun i' => 2 ^ kP Δ lam + ndRs O Δ lam c0 i').prod
def ndPd (i : ℕ) : ℕ := ((List.range i).map fun i' =>
  etaD Δ lam.num.toNat lam.den * (2 ^ kP Δ lam + ndRs O Δ lam c0 i')).prod
def ndPm (i : ℕ) : ℕ := ((List.range i).map fun i' =>
  etaD Δ lam.num.toNat lam.den * (2 ^ kP Δ lam + ndRs O Δ lam c0 i') -
    etaN Δ lam.num.toNat lam.den * scaleS (kP Δ lam) (ndRs O Δ lam c0 i')).prod

end Data

def ndM (Δ : ℕ) (lam : ℚ) : ℕ :=
  lam.num.toNat + lam.den + etaN Δ lam.num.toNat lam.den + etaD Δ lam.num.toNat lam.den +
    2 ^ kP Δ lam + maxR Δ lam + Δ + hP Δ lam + fsz Δ + 10

def ndW (Δ : ℕ) (lam : ℚ) : ℕ := ndM Δ lam ^ (8 * Δ + 20)

def ndB (Δ : ℕ) (lam : ℚ) (j : ℕ) : ℕ := ndW Δ lam * (j + 1)

theorem ND_M10 (Δ : ℕ) (lam : ℚ) : 10 ≤ ndM Δ lam := by
  unfold ndM; generalize 2 ^ kP Δ lam = t; omega

theorem ND_pow_B (Δ : ℕ) (lam : ℚ) (j : ℕ) {x p : ℕ} (hx : x ≤ ndM Δ lam ^ p)
    (hp : p ≤ 8 * Δ + 20) : x ≤ ndB Δ lam j := by
  have h1 : ndM Δ lam ^ p ≤ ndW Δ lam :=
    Nat.pow_le_pow_right (by have := ND_M10 Δ lam; omega) hp
  unfold ndB
  calc x ≤ ndW Δ lam := hx.trans h1
    _ ≤ ndW Δ lam * (j + 1) := Nat.le_mul_of_pos_right _ (by omega)

theorem ND_M_B (Δ : ℕ) (lam : ℚ) (j : ℕ) {x : ℕ} (hx : x ≤ ndM Δ lam) : x ≤ ndB Δ lam j :=
  ND_pow_B Δ lam j (p := 1) (by simpa using hx) (by omega)

theorem ND_fsz' (Δ : ℕ) : fsz Δ = 4 * Δ + 8 := rfl

theorem ND_addr_B (Δ : ℕ) (lam : ℚ) (j : ℕ) {x : ℕ} (hx : x ≤ fsz Δ * (j + 1)) :
    x ≤ ndB Δ lam j := by
  have h1 : fsz Δ ≤ ndW Δ lam := by
    have : fsz Δ ≤ ndM Δ lam := by unfold ndM; generalize 2 ^ kP Δ lam = t; omega
    exact this.trans (Nat.le_self_pow (by omega) _)
  unfold ndB
  exact hx.trans (Nat.mul_le_mul_right _ h1)

theorem ND_fbB (Δ : ℕ) (lam : ℚ) (j o : ℕ) (ho : o ≤ fsz Δ) : fb Δ j + o ≤ ndB Δ lam j := by
  apply ND_addr_B
  unfold fb; rw [Nat.mul_succ]; omega

theorem ND_jB (Δ : ℕ) (lam : ℚ) (j : ℕ) : j ≤ ndB Δ lam j := by
  apply ND_addr_B
  exact (Nat.le_succ j).trans (Nat.le_mul_of_pos_left _ (by rw [ND_fsz']; omega))

theorem ND_fszB (Δ : ℕ) (lam : ℚ) (j : ℕ) : fsz Δ ≤ ndB Δ lam j := by
  apply ND_addr_B
  exact Nat.le_mul_of_pos_right _ (Nat.succ_pos j)

theorem ND_mulM {M x y p q : ℕ} (hx : x ≤ M ^ p) (hy : y ≤ M ^ q) : x * y ≤ M ^ (p + q) := by
  rw [pow_add]; exact Nat.mul_le_mul hx hy

theorem ND_takeWhile_len {α : Type} (p : α → Bool) (a : α) (ha : p a = false) :
    ∀ l : List α, ((l ++ [a]).takeWhile p).length ≤ l.length
  | [] => by simp [List.takeWhile, ha]
  | b :: l => by
      simp only [List.cons_append, List.takeWhile_cons]
      split
      · simp only [List.length_cons]; have := ND_takeWhile_len p a ha l; omega
      · simp

theorem ND_resid_len {O : Oracle} {Δ lb : ℕ} (hO : OracleOK O Δ lb) (L : List ℕ) (x : ℕ) :
    (residO O Δ L x).length ≤ Δ := by
  unfold residO
  rw [List.length_mergeSort]
  refine (List.length_filter_le _ _).trans ?_
  unfold adjO
  refine (List.length_filterMap_le _ _).trans ?_
  rw [List.range_succ, List.map_append]
  have := ND_takeWhile_len Option.isSome (O.neighbor x Δ) (by rw [hO.2.1 x]; rfl)
    ((List.range Δ).map (O.neighbor x))
  simpa using this

theorem ND_rs_le (O : Oracle) (Δ : ℕ) (lam : ℚ) (c0 : Config) (i : ℕ) :
    ndRs O Δ lam c0 i ≤ maxR Δ lam := unfoldO_le _ _ _ _ _ _ _

def ndAw (Δ : ℕ) (lam : ℚ) (Kr j : ℕ) : ℕ := 10 * (4 * (ndB Δ lam j + 1) ^ 2) + Kr * (j + 1) ^ 2
def ndAb (Δ : ℕ) (lam : ℚ) (Kr lb j : ℕ) : ℕ :=
  10 * (4 * (lb + 1) * (ndB Δ lam j + 1) ^ 2) + Kr * (lb + 1) * (j + 1) ^ 2

def ND_inv (O : Oracle) (Δ : ℕ) (lam : ℚ) (lb : ℕ) (c0 : Config) (Aw Ab Iw Ib : ℕ) (i : ℕ)
    (c : Config) : Prop :=
  ParamsOK Δ lam c ∧ LabOK lb c ∧ RegFrame bsNode [] c0 c ∧ MemBelow (fb Δ (c0.N 500)) c0 c ∧
  c.Lm (fb Δ (c0.N 500)) = ndV Δ c0 ∧ c.Nm (fb Δ (c0.N 500)) = (ndUs O Δ c0).length ∧
  (∀ i' < (ndUs O Δ c0).length, c.Lm (fb Δ (c0.N 500) + 1 + i') = (ndUs O Δ c0).getD i' 0) ∧
  (∀ o, 2 ≤ o → o < 8 → c.Nm (fb Δ (c0.N 500) + o) = c0.Nm (fb Δ (c0.N 500) + o)) ∧
  (∀ i' < Δ, c.Nm (fb Δ (c0.N 500) + oAl Δ i') = c0.Nm (fb Δ (c0.N 500) + oAl Δ i')) ∧
  (∀ i' < i, c.Nm (fb Δ (c0.N 500) + oR i') = ndRs O Δ lam c0 i' ∧
    c.Nm (fb Δ (c0.N 500) + oS Δ i') = scaleS (kP Δ lam) (ndRs O Δ lam c0 i')) ∧
  c.N 500 = c0.N 500 ∧ c.N 510 = fb Δ (c0.N 500) ∧ c.N 511 = (ndUs O Δ c0).length ∧
  c.N 512 = i ∧ c.N 514 = fb Δ (c0.N 500) + 1 ∧ c.N 530 = (2 ^ kP Δ lam) ^ (i + 1) ∧
  c.N 531 = ndP1 O Δ lam c0 i ∧ c.N 532 = ndPd O Δ lam c0 i ∧ c.N 533 = ndPm O Δ lam c0 i ∧
  i ≤ (ndUs O Δ c0).length ∧
  c.word ≤ c0.word + Aw + i * Iw ∧ c.bit ≤ c0.bit + Ab + i * Ib

theorem ND_params_rf {Δ : ℕ} {lam : ℚ} {B : List ℕ} {c c' : Config} (hP : ParamsOK Δ lam c)
    (h : RegFrame B [] c c') (hB : 0 ∉ B) : ParamsOK Δ lam c' := by
  have e : ∀ r, r < 100 → c'.N r = c.N r := fun r hr =>
    h.1 r (by rw [Nat.div_eq_of_lt hr]; exact hB) (by simp)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hP
  exact ⟨(e _ (by decide)).trans h1, (e _ (by decide)).trans h2, (e _ (by decide)).trans h3,
    (e _ (by decide)).trans h4, (e _ (by decide)).trans h5, (e _ (by decide)).trans h6,
    (e _ (by decide)).trans h7, (e _ (by decide)).trans h8, (e _ (by decide)).trans h9,
    (e _ (by decide)).trans h10, (e _ (by decide)).trans h11, (e _ (by decide)).trans h12⟩

theorem ND_fsz (Δ : ℕ) : fsz Δ = 4 * Δ + 8 := rfl

theorem ND_fb_succ (Δ j : ℕ) : fb Δ (j + 1) = fb Δ j + fsz Δ := by
  unfold fb; ring

set_option maxHeartbeats 1000000 in
theorem ND_init (resid : Stmt) (hr : ResidSpec resid) {Δ : ℕ} {lam : ℚ} (hst : Standing Δ lam)
    (O : Oracle) (lb : ℕ) (c0 : Config) (hO : OracleOK O Δ lb) (hL : LabOK lb c0)
    (hP : ParamsOK Δ lam c0) (hfr : ∀ j' < c0.N 500, frCur Δ c0 j' ≤ Δ + 1) (Iw Ib : ℕ) :
    ∃ c₁, DExec O noExt (.seq (ndSl ndSetup) (.seq resid (ndSl ndPre))) c0 c₁ ∧
      ND_inv O Δ lam lb c0 (ndAw Δ lam (hr.2 Δ lam hst).choose (c0.N 500))
        (ndAb Δ lam (hr.2 Δ lam hst).choose lb (c0.N 500)) Iw Ib 0 c₁ := by
  have hKr := (hr.2 Δ lam hst).choose_spec
  set Kr := (hr.2 Δ lam hst).choose
  set j := c0.N 500 with hj
  set V := ndB Δ lam j
  have hP' := hP
  obtain ⟨hZ, hONE, hD, hA, hB, hK, hK2, hH, hHm1, hEN, hED, hFS⟩ := hP'
  change c0.N 9 = fsz Δ at hFS
  change c0.N 14 = 1 at hONE
  change c0.N 5 = 2 ^ kP Δ lam at hK2

  set cs := ndRun O c0 ndSetup with hcs
  have dS : DExec O noExt (ndSl ndSetup) c0 cs := ND_run O _ (by decide) c0
  have cS := ND_run_cost O V lb ndSetup c0 (by
    simp only [ND_allops, ndSetup, ND_ops, exec, Config.next, Config.charge, Function.update_apply]
    refine ⟨⟨?_, ?_⟩, ?_, trivial⟩
    · rw [hFS]; exact ND_fszB Δ lam j
    · exact ND_jB Δ lam j
    · simp only [if_neg (by decide : (500 : ℕ) ≠ 510)]
      exact ND_jB Δ lam j)
  have rfS : RegFrame [bNode, bResid] [] c0 cs := ND_wr_run O _ ndSetup (by decide) c0
  have csN200 : cs.N (blk bResid 0) = j := by
    simp [cs, ndRun, ndSetup, exec, Config.next, Config.charge, j, bResid, Function.update_apply]
  have csN510 : cs.N 510 = fb Δ j := by
    simp [cs, ndRun, ndSetup, exec, Config.next, Config.charge, hFS, fb, j]
  have csM : cs.Lm = c0.Lm ∧ cs.Nm = c0.Nm ∧ cs.Am = c0.Am := ⟨rfl, rfl, rfl⟩
  have hLs : LabOK lb cs := LabOK_DExec hO dS hL
  have hPs : ParamsOK Δ lam cs := ND_params_rf hP rfS (by decide)
  have hctx : ctxOf Δ cs j = ndL Δ c0 := by
    unfold ndL ctxOf frCtx frCur frV; rw [csM.1, csM.2.1]
  have hv : frV Δ cs j = ndV Δ c0 := by unfold ndV frV; rw [csM.1]
  obtain ⟨cR, dR, rfR, hRNm, hRAm, hRLm, hRus, hRc⟩ := hKr O lb cs hO hLs hPs
    (by rw [csN200]; intro j' hj'; unfold frCur; rw [csM.2.1]; exact hfr j' hj')
  simp only [csN200, hctx, hv] at hRNm hRLm hRus hRc
  change cR.Nm = Function.update cs.Nm (fb Δ j) (ndUs O Δ c0).length at hRNm
  change frUs Δ cR j = ndUs O Δ c0 at hRus
  have hLR : LabOK lb cR := LabOK_DExec hO dR hLs

  set cp := ndRun O cR ndPre with hcp
  have dP : DExec O noExt (ndSl ndPre) cR cp := ND_run O _ (by decide) cR
  have rfP : RegFrame [bNode] [] cR cp := ND_wr_run O _ ndPre (by decide) cR
  have rRN : ∀ r, r / 100 ≠ 2 → r / 100 ≠ 1 → cR.N r = cs.N r := fun r h1 h2 =>
    rfR.1 r (by simp [h1, h2]) (by simp)
  have R510 : cR.N 510 = fb Δ j := (rRN 510 (by decide) (by decide)).trans csN510
  have R500 : cR.N 500 = j := by
    rw [rRN 500 (by decide) (by decide)]
    simp [cs, ndRun, ndSetup, exec, Config.next, Config.charge, j, Function.update_apply]
  have rf2 : RegFrame bsNode [] c0 cR := ND_rf_trans rfS rfR (by decide) (by decide) (by simp) (by simp)
  have hPR : ParamsOK Δ lam cR := ND_params_rf hP rf2 (by decide)
  obtain ⟨-, hONE', -, -, -, -, hK2', -, -, -, -, -⟩ := hPR
  change cR.N 14 = 1 at hONE'
  change cR.N 5 = 2 ^ kP Δ lam at hK2'
  have hdlen : (ndUs O Δ c0).length ≤ Δ := ND_resid_len hO _ _
  have hfbV : fb Δ j ≤ V := (ND_fbB Δ lam j 0 (Nat.zero_le _))
  have hfb1V : fb Δ j + 1 ≤ V := ND_fbB Δ lam j 1 (by rw [ND_fsz]; omega)
  have hKV : 2 ^ kP Δ lam ≤ V := ND_M_B Δ lam j (by unfold ndM; omega)
  have hΔV : Δ ≤ V := ND_M_B Δ lam j (by unfold ndM; generalize 2 ^ kP Δ lam = t; omega)
  have hV1 : 1 ≤ V := le_trans Nat.one_le_two_pow hKV
  have cP := ND_run_cost O V lb ndPre cR (by
    simp [ND_allops, ndPre, ND_ops, exec, Config.next, Config.charge, Function.update_apply,
      R510, hRNm, hONE', hK2']
    exact ⟨hfbV, ⟨hfbV, by omega⟩, ⟨hfbV, by omega⟩, hKV, by omega⟩)
  have dAll : DExec O noExt (.seq (ndSl ndSetup) (.seq resid (ndSl ndPre))) c0 cp :=
    DExec.seq _ _ _ _ _ dS (DExec.seq _ _ _ _ _ dR dP)
  have cpN : ∀ r, cp.N r = (if r = 533 then 1 else if r = 532 then 1 else if r = 531 then 1 else
      if r = 530 then 2 ^ kP Δ lam else if r = 514 then fb Δ j + 1 else if r = 512 then 0 else
      if r = 511 then (ndUs O Δ c0).length else cR.N r) := by
    intro r
    simp [cp, ndRun, ndPre, exec, Config.next, Config.charge, Function.update_apply, R510,
      hRNm, hONE', hK2']
  have cpM : cp.Lm = cR.Lm ∧ cp.Nm = cR.Nm ∧ cp.Am = cR.Am := ⟨rfl, rfl, rfl⟩
  have rf3 : RegFrame bsNode [] c0 cp :=
    ND_rf_trans rf2 rfP (by decide) (by decide) (by simp) (by simp)
  have hfsz : fsz Δ = 4 * Δ + 8 := rfl
  refine ⟨cp, dAll, ND_params_rf hP rf3 (by decide), LabOK_DExec hO dAll hL, rf3, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega, ?_, ?_⟩ <;> simp only [← hj] at *
  · intro a ha
    rw [cpM.1, cpM.2.1, cpM.2.2, hRNm, hRAm, hRLm a (Or.inl ha.le), Function.update_apply,
      if_neg (by omega)]
    exact ⟨rfl, rfl, rfl⟩
  · rw [cpM.1, hRLm _ (Or.inl le_rfl)]; rfl
  · rw [cpM.2.1, hRNm, Function.update_self]
  · intro i' hi'
    rw [cpM.1, ← hRus]
    unfold frUs frD
    rw [hRNm, Function.update_self]
    simp [List.getD_eq_getElem?_getD, hi']
  · intro o ho1 ho2
    rw [cpM.2.1, hRNm, Function.update_apply, if_neg (by omega)]; rfl
  · intro i' hi'
    rw [cpM.2.1, hRNm, Function.update_apply, if_neg (by unfold oAl; omega)]; rfl
  · intro i' hi'; omega
  · rw [cpN]; simpa using R500
  · rw [cpN]; simpa using R510
  · rw [cpN]; simp
  · rw [cpN]; simp
  · rw [cpN]; simp
  · rw [cpN]; simp
  · rw [cpN]; simp [ndP1]
  · rw [cpN]; simp [ndPd]
  · rw [cpN]; simp [ndPm]
  · have h1 : cR.word ≤ cs.word + Kr * (j + 1) ^ 2 := hRc.1
    have h2 : cs.word ≤ c0.word + 2 * (4 * (V + 1) ^ 2) := cS.1
    have h3 : cp.word ≤ cR.word + 8 * (4 * (V + 1) ^ 2) := cP.1
    show cp.word ≤ c0.word + (10 * (4 * (V + 1) ^ 2) + Kr * (j + 1) ^ 2) + 0 * Iw
    omega
  · have h1 : cR.bit ≤ cs.bit + Kr * (lb + 1) * (j + 1) ^ 2 := hRc.2
    have h2 : cs.bit ≤ c0.bit + 2 * (4 * (lb + 1) * (V + 1) ^ 2) := cS.2
    have h3 : cp.bit ≤ cR.bit + 8 * (4 * (lb + 1) * (V + 1) ^ 2) := cP.2
    show cp.bit ≤ c0.bit + (10 * (4 * (lb + 1) * (V + 1) ^ 2) + Kr * (lb + 1) * (j + 1) ^ 2) + 0 * Ib
    omega

theorem ND_take_eq (l : List ℕ) (i : ℕ) (hi : i ≤ l.length) :
    (List.range i).map (fun i' => l.getD i' 0) = l.take i := by
  apply List.ext_getElem
  · simp; omega
  · intro n h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show n < l.length by omega)]

theorem ND_ctx_succ (Δ : ℕ) (c : Config) (t : ℕ) :
    ctxOf Δ c (t + 1) = ctxOf Δ c t ++ frCtx Δ c t := by
  simp [ctxOf, List.range_succ, List.flatMap_append]

theorem ND_prod_succ (f : ℕ → ℕ) (i : ℕ) :
    ((List.range (i + 1)).map f).prod = ((List.range i).map f).prod * f i := by
  simp [List.range_succ, List.prod_append]

theorem ND_prod_le (f : ℕ → ℕ) (B i : ℕ) (h : ∀ i', f i' ≤ B) :
    ((List.range i).map f).prod ≤ B ^ i := by
  have := List.prod_le_pow_card ((List.range i).map f) B (by
    intro x hx; simp only [List.mem_map] at hx; obtain ⟨a, -, rfl⟩ := hx; exact h a)
  simpa using this

theorem ND_KrM (Δ : ℕ) (lam : ℚ) (r : ℕ) (hr : r ≤ maxR Δ lam) : 2 ^ kP Δ lam + r ≤ ndM Δ lam := by
  unfold ndM; generalize 2 ^ kP Δ lam = t at *; omega

theorem ND_SM (Δ : ℕ) (lam : ℚ) (r : ℕ) (hr : r ≤ maxR Δ lam) :
    scaleS (kP Δ lam) r ≤ ndM Δ lam ^ 2 := by
  have h1 := (mc_scale_facts (kP Δ lam) r).2.1
  have h2 := ND_KrM Δ lam r hr
  have h3 := ND_M10 Δ lam
  calc scaleS (kP Δ lam) r ≤ 2 * ndM Δ lam := by
        generalize 2 ^ kP Δ lam = t at h1 h2; generalize ndM Δ lam = m at h2 h3 ⊢; omega
    _ ≤ ndM Δ lam * ndM Δ lam := Nat.mul_le_mul_right _ (by omega)
    _ = ndM Δ lam ^ 2 := (sq _).symm

theorem ND_EDM (Δ : ℕ) (lam : ℚ) : etaD Δ lam.num.toNat lam.den ≤ ndM Δ lam := by
  unfold ndM; generalize 2 ^ kP Δ lam = t; omega

theorem ND_ENM (Δ : ℕ) (lam : ℚ) : etaN Δ lam.num.toNat lam.den ≤ ndM Δ lam := by
  unfold ndM; generalize 2 ^ kP Δ lam = t; omega

theorem ND_fac1 (Δ : ℕ) (lam : ℚ) (r : ℕ) (hr : r ≤ maxR Δ lam) :
    etaD Δ lam.num.toNat lam.den * (2 ^ kP Δ lam + r) ≤ ndM Δ lam ^ 2 := by
  rw [sq]; exact Nat.mul_le_mul (ND_EDM Δ lam) (ND_KrM Δ lam r hr)

theorem ND_P1_le (O : Oracle) (Δ : ℕ) (lam : ℚ) (c0 : Config) (i : ℕ) :
    ndP1 O Δ lam c0 i ≤ ndM Δ lam ^ i :=
  ND_prod_le _ _ _ (fun i' => ND_KrM Δ lam _ (ND_rs_le O Δ lam c0 i'))

theorem ND_Pd_le (O : Oracle) (Δ : ℕ) (lam : ℚ) (c0 : Config) (i : ℕ) :
    ndPd O Δ lam c0 i ≤ ndM Δ lam ^ (2 * i) := by
  rw [pow_mul]
  exact ND_prod_le _ _ _ (fun i' => ND_fac1 Δ lam _ (ND_rs_le O Δ lam c0 i'))

theorem ND_Pm_le (O : Oracle) (Δ : ℕ) (lam : ℚ) (c0 : Config) (i : ℕ) :
    ndPm O Δ lam c0 i ≤ ndM Δ lam ^ (2 * i) := by
  rw [pow_mul]
  exact ND_prod_le _ _ _ (fun i' => (Nat.sub_le _ _).trans (ND_fac1 Δ lam _ (ND_rs_le O Δ lam c0 i')))

theorem ND_Pm_le_Pd (O : Oracle) (Δ : ℕ) (lam : ℚ) (c0 : Config) (i : ℕ) :
    ndPm O Δ lam c0 i ≤ ndPd O Δ lam c0 i := by
  unfold ndPm ndPd
  induction i with
  | zero => simp
  | succ i ih =>
    rw [ND_prod_succ, ND_prod_succ]
    exact Nat.mul_le_mul ih (Nat.sub_le _ _)

theorem ND_rf_charge (B : List ℕ) (c : Config) (a b : ℕ) : RegFrame B [] c (c.charge a b) :=
  ⟨fun _ _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩, rfl⟩

theorem ND_rfN {B : List ℕ} {c c' : Config} (h : RegFrame B [] c c') (r : ℕ) (hr : r / 100 ∉ B) :
    c'.N r = c.N r := h.1 r hr (by simp)

theorem ND_mb_upd (lo a v : ℕ) (c c' : Config) (h : c'.Nm = Function.update c.Nm a v)
    (hL : c'.Lm = c.Lm) (hA : c'.Am = c.Am) (ha : lo ≤ a) : MemBelow lo c c' := by
  intro x hx
  rw [h, hL, hA, Function.update_apply, if_neg (by omega)]
  exact ⟨rfl, rfl, rfl⟩

theorem ND_lab_charge (lb : ℕ) (c : Config) (a b : ℕ) (h : LabOK lb c) : LabOK lb (c.charge a b) := h

def ndXm (Δ : ℕ) (lam : ℚ) : ℕ := 4 * maxR Δ lam * (2 ^ kP Δ lam + maxR Δ lam)
def ndIw (Δ : ℕ) (lam : ℚ) (Ku Cx j : ℕ) : ℕ :=
  31 * (4 * (ndB Δ lam j + 1) ^ 2) + Ku * (j + 2) ^ 2 + Cx + 1
def ndIb (Δ : ℕ) (lam : ℚ) (Ku Cx lb j : ℕ) : ℕ :=
  31 * (4 * (lb + 1) * (ndB Δ lam j + 1) ^ 2) + Ku * (lb + 1) * (j + 2) ^ 2 + Cx + 1

section Tables
variable (O : Oracle) (c : Config)

theorem ND_C_N (r : ℕ) : (ndRun O c ndC).N r =
    if r = 301 then c.N 6 else if r = 300 then c.N 500 + c.N 14 else
    if r = 515 then c.N 514 + c.N 512 else if r = 513 then c.N 512 + c.N 14 else c.N r := by
  simp [ndRun, ndC, exec, Config.next, Config.charge, Function.update_apply]

theorem ND_C_L (r : ℕ) : (ndRun O c ndC).L r =
    if r = 300 then c.Lm (c.N 514 + c.N 512) else c.L r := by
  simp [ndRun, ndC, exec, Config.next, Config.charge, Function.update_apply]

theorem ND_C_A (r : ℕ) : (ndRun O c ndC).A r =
    if r = 502 then c.N 514 + c.N 512 else if r = 501 then c.N 514 else c.A r := by
  simp [ndRun, ndC, exec, Config.next, Config.charge, Function.update_apply]

theorem ND_C_M : (ndRun O c ndC).Nm = Function.update c.Nm (c.N 514) (c.N 512 + c.N 14) ∧
    (ndRun O c ndC).Lm = c.Lm ∧ (ndRun O c ndC).Am = c.Am := by
  simp [ndRun, ndC, exec, Config.next, Config.charge, Function.update_apply]

theorem ND_C_ops (V lb : ℕ) (h1 : c.N 512 + 1 ≤ V) (h14 : c.N 14 = 1)
    (h2 : c.N 514 + c.N 512 ≤ V) (h3 : c.N 500 ≤ V) (h4 : c.N 6 ≤ V)
    (h5 : Nat.size (c.Lm (c.N 514 + c.N 512)) ≤ lb) : ND_allops O V lb c ndC := by
  simp [ND_allops, ndC, ND_ops, exec, Config.next, Config.charge, Function.update_apply, h14]
  omega

theorem ND_D_N (r : ℕ) : (ndRun O c ndD).N r =
    if r = 1300 then 4 * c.N 302 * (c.N 5 + c.N 302) else if r = 520 then 4 * c.N 302 else
    if r = 518 then 4 else if r = 536 then c.N 5 + c.N 302 else
    if r = 517 then c.N 510 + 8 + c.N 512 else c.N r := by
  simp [ndRun, ndD, exec, Config.next, Config.charge, Function.update_apply]
  split_ifs <;> rfl

theorem ND_D_M : (ndRun O c ndD).Nm = Function.update c.Nm (c.N 510 + 8 + c.N 512) (c.N 302) ∧
    (ndRun O c ndD).Lm = c.Lm ∧ (ndRun O c ndD).Am = c.Am := by
  simp [ndRun, ndD, exec, Config.next, Config.charge, Function.update_apply]

theorem ND_D_ops (V lb : ℕ) (h1 : c.N 510 + 8 + c.N 512 ≤ V) (h2 : c.N 302 + c.N 5 ≤ V)
    (h3 : 4 * c.N 302 ≤ V) : ND_allops O V lb c ndD := by
  simp [ND_allops, ndD, ND_ops, exec, Config.next, Config.charge, Function.update_apply]
  omega

theorem ND_E_N (r : ℕ) : (ndRun O c ndE).N r =
    if r = 512 then c.N 512 + c.N 14 else
    if r = 533 then c.N 533 * (c.N 8 * c.N 536 - c.N 7 * c.N 1301) else
    if r = 539 then c.N 8 * c.N 536 - c.N 7 * c.N 1301 else
    if r = 538 then c.N 7 * c.N 1301 else
    if r = 532 then c.N 532 * (c.N 8 * c.N 536) else if r = 537 then c.N 8 * c.N 536 else
    if r = 531 then c.N 531 * c.N 536 else if r = 530 then c.N 530 * c.N 5 else
    if r = 522 then c.N 517 + 2 * c.N 1 else if r = 521 then 2 * c.N 1 else
    if r = 518 then 2 else c.N r := by
  simp [ndRun, ndE, exec, Config.next, Config.charge, Function.update_apply]

theorem ND_E_M : (ndRun O c ndE).Nm = Function.update c.Nm (c.N 517 + 2 * c.N 1) (c.N 1301) ∧
    (ndRun O c ndE).Lm = c.Lm ∧ (ndRun O c ndE).Am = c.Am := by
  simp [ndRun, ndE, exec, Config.next, Config.charge, Function.update_apply]

theorem ND_E_ops (V lb : ℕ) (h1 : c.N 517 + 2 * c.N 1 ≤ V) (h2 : 2 ≤ V) (h3 : c.N 1 ≤ V)
    (h4 : c.N 1301 ≤ V) (h5 : c.N 530 ≤ V) (h6 : c.N 5 ≤ V) (h7 : c.N 531 ≤ V)
    (h8 : c.N 536 ≤ V) (h9 : c.N 8 ≤ V) (h10 : c.N 532 ≤ V) (h11 : c.N 8 * c.N 536 ≤ V)
    (h12 : c.N 7 ≤ V) (h13 : c.N 7 * c.N 1301 ≤ V) (h14 : c.N 533 ≤ V) (h15 : c.N 512 ≤ V)
    (h16 : c.N 14 ≤ V) (h17 : c.N 517 ≤ V) : ND_allops O V lb c ndE := by
  simp [ND_allops, ndE, ND_ops, exec, Config.next, Config.charge, Function.update_apply]
  refine ⟨by omega, ⟨by omega, h3⟩, ⟨h17, by omega⟩, h1, ⟨h1, h4⟩, ⟨h5, h6⟩, ⟨h7, h8⟩, ⟨h9, h8⟩,
    ⟨h10, h11⟩, ⟨h12, h4⟩, ⟨h11, h13⟩, ⟨h14, by omega⟩, h15, h16⟩

end Tables

theorem ND_glob {B : List ℕ} {c c' : Config} (h : RegFrame B [] c c') (hB : 0 ∉ B) :
    ∀ x, x < 100 → c'.N x = c.N x := fun x hx =>
  h.1 x (by rw [Nat.div_eq_of_lt hx]; exact hB) (by simp)

theorem ND_condB (V lb : ℕ) : 1 + V + V ≤ 4 * (V + 1) ^ 2 ∧ 1 + V + V ≤ 4 * (lb + 1) * (V + 1) ^ 2 := by
  constructor <;> nlinarith

theorem ND_4r (Δ : ℕ) (lam : ℚ) (r : ℕ) (hr : r ≤ maxR Δ lam) : 4 * r ≤ ndM Δ lam ^ 2 := by
  have h3 := ND_M10 Δ lam
  have h2 : r ≤ ndM Δ lam := by unfold ndM; generalize 2 ^ kP Δ lam = t; omega
  rw [sq]
  calc 4 * r ≤ 4 * ndM Δ lam := by omega
    _ ≤ ndM Δ lam * ndM Δ lam := Nat.mul_le_mul_right _ (by omega)

theorem ND_KM (Δ : ℕ) (lam : ℚ) : 2 ^ kP Δ lam ≤ ndM Δ lam := by
  unfold ndM; generalize 2 ^ kP Δ lam = t; omega

theorem ND_DM (Δ : ℕ) (lam : ℚ) : Δ ≤ ndM Δ lam := by
  unfold ndM; generalize 2 ^ kP Δ lam = t; omega

theorem ND_hM (Δ : ℕ) (lam : ℚ) : hP Δ lam ≤ ndM Δ lam := by
  unfold ndM; generalize 2 ^ kP Δ lam = t; omega

theorem ND_inv_succ_w {cw w0 Aw i Iw X Y Z a : ℕ} (h : cw ≤ w0 + Aw + i * Iw)
    (hI : Iw = X + Y + Z + 1) (ha : a ≤ cw + X + Y + Z) : a + 1 ≤ w0 + Aw + (i + 1) * Iw := by
  rw [Nat.succ_mul]; omega

set_option maxHeartbeats 2000000 in
theorem ND_iter (unf sqrt : Stmt) (hu : UnfSpec unf) (hs : SqrtSpec sqrt) {Δ : ℕ} {lam : ℚ}
    (hst : Standing Δ lam) (O : Oracle) (lb : ℕ) (c0 : Config) (hO : OracleOK O Δ lb)
    (hfr : ∀ j' < c0.N 500, frCur Δ c0 j' ≤ Δ + 1) (Aw Ab i : ℕ)
    (hi : i < (ndUs O Δ c0).length) (c : Config)
    (hc : ND_inv O Δ lam lb c0 Aw Ab
      (ndIw Δ lam (hu.2 Δ lam hst).choose (hs.2.choose (ndXm Δ lam)) (c0.N 500))
      (ndIb Δ lam (hu.2 Δ lam hst).choose (hs.2.choose (ndXm Δ lam)) lb (c0.N 500)) i c) :
    (Cond.njlt 512 511).holds c = true ∧ ∃ c₁,
      DExec O noExt (ndBody unf sqrt) ((Cond.njlt 512 511).after c) c₁ ∧
      ND_inv O Δ lam lb c0 Aw Ab
        (ndIw Δ lam (hu.2 Δ lam hst).choose (hs.2.choose (ndXm Δ lam)) (c0.N 500))
        (ndIb Δ lam (hu.2 Δ lam hst).choose (hs.2.choose (ndXm Δ lam)) lb (c0.N 500)) (i + 1)
        (jmpC c₁) := by
  have hKu := (hu.2 Δ lam hst).choose_spec
  obtain ⟨hsm, hsS⟩ := hs.2.choose_spec
  set Ku := (hu.2 Δ lam hst).choose
  set Cs := hs.2.choose
  set j := c0.N 500 with hj
  set V := ndB Δ lam j with hV
  set Iw := ndIw Δ lam Ku (Cs (ndXm Δ lam)) j with hIw
  set Ib := ndIb Δ lam Ku (Cs (ndXm Δ lam)) lb j with hIb
  set F := fb Δ j with hF
  set us := ndUs O Δ c0 with hus
  set r := ndRs O Δ lam c0 i with hr
  set K := 2 ^ kP Δ lam with hK
  obtain ⟨hPc, hLc, rfc, mbc, cV, cDd, cUs, cHd, cAl, cOld, c500, c510, c511, c512, c514, c530,
    c531, c532, c533, -, cw, cb⟩ := hc
  have hPc' := hPc
  obtain ⟨-, hONE, hD, -, -, -, hK2, hH, -, hEN, hED, -⟩ := hPc'
  change c.N 14 = 1 at hONE
  change c.N 5 = K at hK2
  change c.N 6 = hP Δ lam at hH
  change c.N 1 = Δ at hD
  change c.N 7 = etaN Δ lam.num.toNat lam.den at hEN
  change c.N 8 = etaD Δ lam.num.toNat lam.den at hED
  have hdΔ : us.length ≤ Δ := ND_resid_len hO _ _
  have hfsz : fsz Δ = 4 * Δ + 8 := rfl
  have hM10 := ND_M10 Δ lam
  have hMV : ndM Δ lam ≤ V := ND_M_B Δ lam j le_rfl
  have hrM : r ≤ maxR Δ lam := ND_rs_le O Δ lam c0 i
  have hholds : (Cond.njlt 512 511).holds c = true := by
    simp only [Cond.holds, c512, c511, decide_eq_true_eq]; exact hi
  refine ⟨hholds, ?_⟩

  obtain ⟨ca, hca⟩ : ∃ x, x = (Cond.njlt 512 511).after c := ⟨_, rfl⟩
  rw [← hca]
  have haN : ca.N = c.N := by rw [hca]; rfl
  have haL : ca.L = c.L := by rw [hca]; rfl
  have haA : ca.A = c.A := by rw [hca]; rfl
  have haM : ca.Lm = c.Lm ∧ ca.Nm = c.Nm ∧ ca.Am = c.Am := by rw [hca]; exact ⟨rfl, rfl, rfl⟩
  have haw : ca.word = c.word + (1 + sz i + sz us.length) := by
    rw [hca, ← c512, ← c511]; rfl
  have hab : ca.bit = c.bit + (1 + sz i + sz us.length) := by
    rw [hca, ← c512, ← c511]; rfl
  have hLa : LabOK lb ca := by rw [hca]; exact hLc
  have rfa : RegFrame bsNode [] c ca := by rw [hca]; exact ND_rf_charge _ _ _ _
  have hPa : ParamsOK Δ lam ca := ND_params_rf hPc rfa (by decide)

  obtain ⟨cC, hcC⟩ : ∃ x, x = ndRun O ca ndC := ⟨_, rfl⟩
  have dC : DExec O noExt (ndSl ndC) ca cC := hcC ▸ ND_run O _ (by decide) ca
  have hi1V : i + 1 ≤ V := ND_M_B Δ lam j (by have := ND_DM Δ lam; omega)
  have hFiV : F + 1 + i ≤ V := by
    have := ND_fbB Δ lam j (1 + i) (by omega); rw [← add_assoc] at this; exact this
  have costC := ND_run_cost O V lb ndC ca (ND_C_ops O ca V lb (by rw [haN, c512]; omega)
    (by rw [haN, hONE]) (by rw [haN, c514, c512]; exact hFiV) (by rw [haN, c500]; exact ND_jB Δ lam j)
    (by rw [haN, hH]; exact ND_M_B Δ lam j (ND_hM Δ lam)) (by rw [haM.1]; exact hLc.2 _))
  rw [← hcC] at costC
  have rfC : RegFrame [bNode, bUnf] [] ca cC := hcC ▸ ND_wr_run O _ ndC (by decide) ca
  have C300 : cC.N (blk bUnf 0) = j + 1 := by
    show cC.N 300 = j + 1
    rw [hcC, ND_C_N]; simp [haN, c500, hONE] <;> rfl
  have C301 : cC.N (blk bUnf 1) = hP Δ lam := by
    show cC.N 301 = hP Δ lam
    rw [hcC, ND_C_N]; simp [haN, hH]
  have CL300 : cC.L (blk bUnf 0) = us.getD i 0 := by
    show cC.L 300 = us.getD i 0
    rw [hcC, ND_C_L, if_pos rfl, haN, c514, c512, haM.1]; exact cUs i hi
  have CNm : cC.Nm = Function.update c.Nm (F + 1) (i + 1) := by
    rw [hcC, (ND_C_M O ca).1, haN, c514, c512, hONE, haM.2.1]
  have CLm : cC.Lm = c.Lm := by rw [hcC, (ND_C_M O ca).2.1, haM.1]
  have CAm : cC.Am = c.Am := by rw [hcC, (ND_C_M O ca).2.2, haM.2.2]
  have hLC : LabOK lb cC := LabOK_DExec hO dC hLa
  have hPC : ParamsOK Δ lam cC := ND_params_rf hPa rfC (by decide)
  have mbcC : MemBelow F c cC := ND_mb_upd F (F + 1) (i + 1) c cC CNm CLm CAm (by omega)
  have mb0C : MemBelow F c0 cC := ND_mb_trans mbc mbcC le_rfl
  have curC : frCur Δ cC j = i + 1 := by
    unfold frCur; rw [CNm]; simp [oCur, ← hF]

  obtain ⟨cU, dU, rfU, mbU, hU302, hUc⟩ := hKu O lb cC hO hLC hPC (by rw [C301]) (by
    rw [C300]; intro j' hj'
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with h | h
    · rw [ND_frCur_congr Δ j c0 cC mb0C j' h]; exact hfr j' h
    · rw [h, curC]; omega)
  have hframe : frCtx Δ cC j = ndV Δ c0 :: us.take i := by
    unfold frCtx
    rw [curC, if_neg (by omega), Nat.add_sub_cancel]
    unfold frV
    rw [CLm, cV, ← ND_take_eq us i hi.le]
    refine List.cons_eq_cons.mpr ⟨rfl, List.map_congr_left fun i' hi' => ?_⟩
    rw [List.mem_range] at hi'
    exact cUs i' (lt_trans hi' hi)
  have hctxC : ctxOf Δ cC (j + 1) = ndL Δ c0 ++ ndV Δ c0 :: us.take i := by
    rw [ND_ctx_succ, ND_ctxOf_congr Δ j c0 cC hfr mb0C, hframe]; rfl
  have U302 : cU.N 302 = r := by
    have := hU302; rw [C301, C300, hctxC, CL300] at this; exact this
  have mbU' : MemBelow (F + fsz Δ) cC cU := by
    have := mbU; rw [C300, ND_fb_succ] at this; exact this
  have hUw : cU.word ≤ cC.word + Ku * (j + 2) ^ 2 := by
    have := hUc.1; rw [C300] at this; exact this
  have hUb : cU.bit ≤ cC.bit + Ku * (lb + 1) * (j + 2) ^ 2 := by
    have := hUc.2; rw [C300] at this; exact this
  have hUN : ∀ x, (x < 100 ∨ (500 ≤ x ∧ x < 600 ∧ x ≠ 513 ∧ x ≠ 515)) → cU.N x = c.N x := by
    intro x hx
    rw [rfU.1 x (by intro hm; simp only [List.mem_cons, List.mem_nil_iff, or_false, bUnf, bResid, bMemb] at hm; omega) (by simp), hcC, ND_C_N, if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), haN]
  have U510 : cU.N 510 = F := (hUN 510 (by omega)).trans c510
  have U512 : cU.N 512 = i := (hUN 512 (by omega)).trans c512
  have U5 : cU.N 5 = K := (hUN 5 (by omega)).trans hK2
  have hLU : LabOK lb cU := LabOK_DExec hO dU hLC

  obtain ⟨cD, hcD⟩ : ∃ x, x = ndRun O cU ndD := ⟨_, rfl⟩
  have dD : DExec O noExt (ndSl ndD) cU cD := hcD ▸ ND_run O _ (by decide) cU
  have hFi8 : F + 8 + i ≤ V := by
    have := ND_fbB Δ lam j (8 + i) (by omega); rw [← add_assoc] at this; exact this
  have hKrM := ND_KrM Δ lam r hrM
  have h4r : 4 * r ≤ V := ND_pow_B Δ lam j (ND_4r Δ lam r hrM) (by omega)
  have costD := ND_run_cost O V lb ndD cU (ND_D_ops O cU V lb (by rw [U510, U512]; exact hFi8)
    (by rw [U302, U5]; omega) (by rw [U302]; exact h4r))
  rw [← hcD] at costD
  have rfD : RegFrame [bNode, bSqrt] [] cU cD := hcD ▸ ND_wr_run O _ ndD (by decide) cU
  have D1300 : cD.N (blk bSqrt 0) = 4 * r * (K + r) := by
    show cD.N 1300 = _
    rw [hcD, ND_D_N, if_pos rfl, U302, U5]
  have hDN : ∀ x, x ≠ 1300 → x ≠ 520 → x ≠ 518 → x ≠ 536 → x ≠ 517 → cD.N x = cU.N x := by
    intro x h1 h2 h3 h4 h5
    rw [hcD, ND_D_N, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5]
  have D517 : cD.N 517 = F + 8 + i := by rw [hcD, ND_D_N]; simp [U510, U512]
  have D536 : cD.N 536 = K + r := by rw [hcD, ND_D_N]; simp [U302, U5]

  obtain ⟨cS, dS, rfS, meS, hS1301, hSc⟩ := hsS O cD
  rw [D1300] at hS1301 hSc
  have S1301 : cS.N 1301 = scaleS (kP Δ lam) r := hS1301
  have hXm : 4 * r * (K + r) ≤ ndXm Δ lam :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 4 hrM) (Nat.add_le_add_left hrM _)
  have hCs := hsm hXm
  have hSN : ∀ x, x / 100 ≠ 13 → cS.N x = cD.N x := fun x hx => rfS.1 x (by intro hm; simp only [List.mem_cons, List.mem_nil_iff, or_false, bSqrt] at hm; omega) (by simp)
  have hSN' : ∀ x, (x < 100 ∨ (500 ≤ x ∧ x < 600 ∧ x ≠ 513 ∧ x ≠ 515 ∧ x ≠ 520 ∧ x ≠ 518 ∧
      x ≠ 536 ∧ x ≠ 517)) → cS.N x = c.N x := by
    intro x hx
    rw [hSN x (by omega), hDN x (by omega) (by omega) (by omega) (by omega) (by omega),
      hUN x (by omega)]
  have S517 : cS.N 517 = F + 8 + i := (hSN 517 (by omega)).trans D517
  have S536 : cS.N 536 = K + r := (hSN 536 (by omega)).trans D536
  have hLS : LabOK lb cS := LabOK_DExec hO dS (LabOK_DExec hO dD hLU)

  obtain ⟨cE, hcE⟩ : ∃ x, x = ndRun O cS ndE := ⟨_, rfl⟩
  have dE : DExec O noExt (ndSl ndE) cS cE := hcE ▸ ND_run O _ (by decide) cS
  set S := scaleS (kP Δ lam) r with hSdef
  set ED := etaD Δ lam.num.toNat lam.den with hEDdef
  set EN := etaN Δ lam.num.toNat lam.den with hENdef
  have S1 : cS.N 1 = Δ := (hSN' 1 (by omega)).trans hD
  have S5 : cS.N 5 = K := (hSN' 5 (by omega)).trans hK2
  have S7 : cS.N 7 = EN := (hSN' 7 (by omega)).trans hEN
  have S8 : cS.N 8 = ED := (hSN' 8 (by omega)).trans hED
  have S14 : cS.N 14 = 1 := (hSN' 14 (by omega)).trans hONE
  have S512 : cS.N 512 = i := (hSN' 512 (by omega)).trans c512
  have S530 : cS.N 530 = K ^ (i + 1) := (hSN' 530 (by omega)).trans c530
  have S531 : cS.N 531 = ndP1 O Δ lam c0 i := (hSN' 531 (by omega)).trans c531
  have S532 : cS.N 532 = ndPd O Δ lam c0 i := (hSN' 532 (by omega)).trans c532
  have S533 : cS.N 533 = ndPm O Δ lam c0 i := (hSN' 533 (by omega)).trans c533
  have hSM := ND_SM Δ lam r hrM
  have hiΔ : i < Δ := lt_of_lt_of_le hi hdΔ
  have hFE : F + 8 + i + 2 * Δ ≤ V := by
    have := ND_fbB Δ lam j (8 + i + 2 * Δ) (by omega)
    rw [show F + (8 + i + 2 * Δ) = F + 8 + i + 2 * Δ by ring] at this; exact this
  have hKp : K ^ (i + 1) ≤ V :=
    ND_pow_B Δ lam j (Nat.pow_le_pow_left (ND_KM Δ lam) _) (by omega)
  have hENS : EN * S ≤ V := ND_pow_B Δ lam j
    (ND_mulM (p := 1) (by rw [pow_one]; exact ND_ENM Δ lam) hSM) (by omega)
  have costE := ND_run_cost O V lb ndE cS (ND_E_ops O cS V lb (by rw [S517, S1]; exact hFE)
    (by omega) (by rw [S1]; exact ND_M_B Δ lam j (ND_DM Δ lam))
    (by rw [S1301]; exact ND_pow_B Δ lam j hSM (by omega)) (by rw [S530]; exact hKp)
    (by rw [S5]; exact ND_M_B Δ lam j (ND_KM Δ lam))
    (by rw [S531]; exact ND_pow_B Δ lam j (ND_P1_le O Δ lam c0 i) (by omega))
    (by rw [S536]; exact ND_M_B Δ lam j hKrM)
    (by rw [S8]; exact ND_M_B Δ lam j (ND_EDM Δ lam))
    (by rw [S532]; exact ND_pow_B Δ lam j (ND_Pd_le O Δ lam c0 i) (by omega))
    (by rw [S8, S536]; exact ND_pow_B Δ lam j (ND_fac1 Δ lam r hrM) (by omega))
    (by rw [S7]; exact ND_M_B Δ lam j (ND_ENM Δ lam))
    (by rw [S7, S1301]; exact hENS)
    (by rw [S533]; exact ND_pow_B Δ lam j (ND_Pm_le O Δ lam c0 i) (by omega))
    (by rw [S512]; omega) (by rw [S14]; omega) (by rw [S517]; exact hFi8))
  rw [← hcE] at costE
  have rfE : RegFrame [bNode] [] cS cE := hcE ▸ ND_wr_run O _ ndE (by decide) cS
  have hEN' : ∀ x, x ≠ 512 → x ≠ 533 → x ≠ 539 → x ≠ 538 → x ≠ 532 → x ≠ 537 → x ≠ 531 →
      x ≠ 530 → x ≠ 522 → x ≠ 521 → x ≠ 518 → cE.N x = cS.N x := by
    intro x h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    rw [hcE, ND_E_N, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7,
      if_neg h8, if_neg h9, if_neg h10, if_neg h11]
  have hEN2 : ∀ x, (500 ≤ x ∧ x < 512) ∨ x = 514 → cE.N x = c.N x := by
    intro x hx
    rw [hEN' x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega), hSN' x (by omega)]
  have hEm : ∀ a, a < F + fsz Δ → cE.Lm a = c.Lm a ∧ cE.Am a = c.Am a ∧
      cE.Nm a = (if a = F + 8 + i + 2 * Δ then S else if a = F + 8 + i then r else
        if a = F + 1 then i + 1 else c.Nm a) := by
    intro a ha
    obtain ⟨m1, m2, m3⟩ := mbU' a ha
    refine ⟨?_, ?_, ?_⟩
    · rw [hcE, (ND_E_M O cS).2.1, meS.1, hcD, (ND_D_M O cU).2.1, m1, CLm]
    · rw [hcE, (ND_E_M O cS).2.2, meS.2.2, hcD, (ND_D_M O cU).2.2, m3, CAm]
    · rw [hcE, (ND_E_M O cS).1, S517, S1, S1301, meS.2.1, hcD, (ND_D_M O cU).1, U510, U512,
        U302, Function.update_apply, Function.update_apply, m2, CNm, Function.update_apply]

  have dBody : DExec O noExt (ndBody unf sqrt) ca cE :=
    DExec.seq _ _ _ _ _ dC (DExec.seq _ _ _ _ _ dU (DExec.seq _ _ _ _ _ dD
      (DExec.seq _ _ _ _ _ dS dE)))
  have rf1 : RegFrame bsNode [] c cC := ND_rf_trans rfa rfC (by decide) (by decide) (by simp) (by simp)
  have rf2 : RegFrame bsNode [] c cU := ND_rf_trans rf1 rfU (by decide) (by decide) (by simp) (by simp)
  have rf3 : RegFrame bsNode [] c cD := ND_rf_trans rf2 rfD (by decide) (by decide) (by simp) (by simp)
  have rf4 : RegFrame bsNode [] c cS := ND_rf_trans rf3 rfS (by decide) (by decide) (by simp) (by simp)
  have rfcE : RegFrame bsNode [] c cE :=
    ND_rf_trans rf4 rfE (by decide) (by decide) (by simp) (by simp)
  have hfszF : F + fsz Δ = F + (4 * Δ + 8) := rfl
  have mbE : MemBelow F c cE := by
    intro a ha
    obtain ⟨h1, h2, h3⟩ := hEm a (by omega)
    rw [h3, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    exact ⟨h1, rfl, h2⟩
  have hEold : ∀ a, a < F + fsz Δ → a ≠ F + 8 + i + 2 * Δ → a ≠ F + 8 + i → a ≠ F + 1 →
      cE.Nm a = c.Nm a := by
    intro a ha h1 h2 h3
    rw [(hEm a ha).2.2, if_neg h1, if_neg h2, if_neg h3]
  have hsi : sz i ≤ V := ND_sz (by omega)
  have hsd : sz us.length ≤ V := ND_sz (ND_M_B Δ lam j (by have := ND_DM Δ lam; omega))
  have hcond := ND_condB V lb
  have i1 : ParamsOK Δ lam cE := ND_params_rf hPc rfcE (by decide)
  have i2 : LabOK lb cE := LabOK_DExec hO dBody hLa
  have i3 : RegFrame bsNode [] c0 cE :=
    ND_rf_trans rfc rfcE (by decide) (by decide) (by simp) (by simp)
  have i4 : MemBelow F c0 cE := ND_mb_trans mbc mbE le_rfl
  refine ⟨cE, dBody, i1, i2, i3, i4,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hi, ?_, ?_⟩ <;>
    try simp only [← hj, ← hF, ← hus]
  · exact ((hEm F (by omega)).1).trans cV
  · exact (hEold F (by omega) (by omega) (by omega) (by omega)).trans cDd
  · intro i' hi'
    exact ((hEm _ (by omega)).1).trans (cUs i' hi')
  · intro o ho1 ho2
    exact (hEold _ (by omega) (by omega) (by omega) (by omega)).trans (cHd o ho1 ho2)
  · intro i' hi'
    unfold oAl
    exact (hEold _ (by omega) (by omega) (by omega) (by omega)).trans (cAl i' hi')
  · intro i' hi'
    unfold oR oS
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with h | h
    · obtain ⟨o1, o2⟩ := cOld i' h
      simp only [oR, oS] at o1 o2
      exact ⟨(hEold _ (by omega) (by omega) (by omega) (by omega)).trans o1,
        (hEold _ (by omega) (by omega) (by omega) (by omega)).trans o2⟩
    · rw [h]
      refine ⟨?_, ?_⟩
      · show cE.Nm (F + (8 + i)) = r
        rw [(hEm _ (by omega)).2.2, if_neg (by omega), if_pos (by omega)]
      · show cE.Nm (F + (8 + 2 * Δ + i)) = S
        rw [(hEm _ (by omega)).2.2, if_pos (by omega)]
  · exact (hEN2 500 (by omega)).trans c500
  · exact (hEN2 510 (by omega)).trans c510
  · exact (hEN2 511 (by omega)).trans c511
  · show cE.N 512 = i + 1
    rw [hcE, ND_E_N, if_pos rfl, S512, S14]
  · exact (hEN2 514 (by omega)).trans c514
  · show cE.N 530 = K ^ (i + 1 + 1)
    rw [hcE, ND_E_N]; simp only [show (530 : ℕ) ≠ 512 by decide, show (530 : ℕ) ≠ 533 by decide,
      show (530 : ℕ) ≠ 539 by decide, show (530 : ℕ) ≠ 538 by decide,
      show (530 : ℕ) ≠ 532 by decide, show (530 : ℕ) ≠ 537 by decide,
      show (530 : ℕ) ≠ 531 by decide, if_false, if_true, S530, S5]
    rw [pow_succ K (i + 1)]
  · show cE.N 531 = ndP1 O Δ lam c0 (i + 1)
    rw [hcE, ND_E_N]; simp only [show (531 : ℕ) ≠ 512 by decide, show (531 : ℕ) ≠ 533 by decide,
      show (531 : ℕ) ≠ 539 by decide, show (531 : ℕ) ≠ 538 by decide,
      show (531 : ℕ) ≠ 532 by decide, show (531 : ℕ) ≠ 537 by decide, if_false, if_true, S531, S536]
    unfold ndP1; rw [ND_prod_succ]
  · show cE.N 532 = ndPd O Δ lam c0 (i + 1)
    rw [hcE, ND_E_N]; simp only [show (532 : ℕ) ≠ 512 by decide, show (532 : ℕ) ≠ 533 by decide,
      show (532 : ℕ) ≠ 539 by decide, show (532 : ℕ) ≠ 538 by decide, if_false, if_true, S532,
      S536, S8]
    unfold ndPd; rw [ND_prod_succ]
  · show cE.N 533 = ndPm O Δ lam c0 (i + 1)
    rw [hcE, ND_E_N]; simp only [show (533 : ℕ) ≠ 512 by decide, if_false, if_true, S533,
      S536, S8, S7, S1301]
    unfold ndPm; rw [ND_prod_succ]
  · show cE.word + 1 ≤ c0.word + Aw + (i + 1) * Iw
    have e1 : cE.word ≤ cS.word + 13 * (4 * (V + 1) ^ 2) := costE.1
    have e2 : cS.word ≤ cD.word + Cs (4 * r * (K + r)) := hSc.1
    have e3 : cD.word ≤ cU.word + 9 * (4 * (V + 1) ^ 2) := costD.1
    have e4 : cC.word ≤ ca.word + 8 * (4 * (V + 1) ^ 2) := costC.1
    exact ND_inv_succ_w cw (X := 31 * (4 * (V + 1) ^ 2)) (Y := Ku * (j + 2) ^ 2)
      (Z := Cs (ndXm Δ lam)) rfl (by omega)
  · show cE.bit + 1 ≤ c0.bit + Ab + (i + 1) * Ib
    have e1 : cE.bit ≤ cS.bit + 13 * (4 * (lb + 1) * (V + 1) ^ 2) := costE.2
    have e2 : cS.bit ≤ cD.bit + Cs (4 * r * (K + r)) := hSc.2
    have e3 : cD.bit ≤ cU.bit + 9 * (4 * (lb + 1) * (V + 1) ^ 2) := costD.2
    have e4 : cC.bit ≤ ca.bit + 8 * (4 * (lb + 1) * (V + 1) ^ 2) := costC.2
    exact ND_inv_succ_w cb (X := 31 * (4 * (lb + 1) * (V + 1) ^ 2)) (Y := Ku * (lb + 1) * (j + 2) ^ 2)
      (Z := Cs (ndXm Δ lam)) rfl (by omega)

section Tables2
variable (O : Oracle) (c : Config)

theorem ND_F1_N (h1 : c.N 514 = c.N 510 + 1) (h0 : c.N 0 = 0) (r : ℕ) : (ndRun O c ndF1).N r =
    if r = 542 then c.Nm (c.N 510 + 5) else if r = 540 then c.N 510 + 5 else if r = 518 then 5 else
    if r = 541 then c.Nm (c.N 510 + 4) else c.N r := by
  simp [ndRun, ndF1, exec, Config.next, Config.charge, Function.update_apply, h1, h0]
  split_ifs <;> rfl

theorem ND_F1_M (h1 : c.N 514 = c.N 510 + 1) (h0 : c.N 0 = 0) :
    (ndRun O c ndF1).Nm = Function.update c.Nm (c.N 510 + 1) 0 ∧
    (ndRun O c ndF1).Lm = c.Lm ∧ (ndRun O c ndF1).Am = c.Am := by
  simp [ndRun, ndF1, exec, Config.next, Config.charge, Function.update_apply, h1, h0]

theorem ND_F1_ops (V lb : ℕ) (h1 : c.N 514 = c.N 510 + 1) (h0 : c.N 0 = 0) (hV : c.N 510 + 5 ≤ V)
    (h4 : c.Nm (c.N 510 + 4) ≤ V) (h5 : c.Nm (c.N 510 + 5) ≤ V) : ND_allops O V lb c ndF1 := by
  simp [ND_allops, ndF1, ND_ops, exec, Config.next, Config.charge, Function.update_apply, h1, h0]
  omega

theorem ND_F2_N : let N1 := c.N 2 * c.N 530 * c.N 8
    let N2 := c.N 3 * c.N 531 * c.N 541 * c.N 8
    (ndRun O c ndF2).N 543 = N1 ∧ (ndRun O c ndF2).N 544 = N2 ∧
    (ndRun O c ndF2).N 502 = ((N1 - N2) + (N2 - N1)) * c.N 533 ∧
    (ndRun O c ndF2).N 503 = ((N1 - N2) + (N2 - N1)) * c.N 533 + N1 * (c.N 532 - c.N 533) ∧
    (ndRun O c ndF2).N 504 = c.N 3 * c.N 531 * c.N 7 * c.N 542 * c.N 533 := by
  simp [ndRun, ndF2, exec, Config.next, Config.charge, Function.update_apply]

theorem ND_F2_M : (ndRun O c ndF2).Nm = c.Nm ∧ (ndRun O c ndF2).Lm = c.Lm ∧
    (ndRun O c ndF2).Am = c.Am := by
  simp [ndRun, ndF2, exec, Config.next, Config.charge, Function.update_apply]

theorem ND_F2_ops (V lb : ℕ) (h1 : c.N 2 ≤ V) (h2 : c.N 530 ≤ V) (h3 : c.N 2 * c.N 530 ≤ V)
    (h4 : c.N 8 ≤ V) (h5 : c.N 3 ≤ V) (h6 : c.N 531 ≤ V) (h7 : c.N 3 * c.N 531 ≤ V)
    (h8 : c.N 541 ≤ V) (h9 : c.N 3 * c.N 531 * c.N 541 ≤ V) (h10 : c.N 7 ≤ V)
    (h11 : c.N 3 * c.N 531 * c.N 7 ≤ V) (h12 : c.N 542 ≤ V)
    (h13 : c.N 2 * c.N 530 * c.N 8 ≤ V) (h14 : c.N 3 * c.N 531 * c.N 541 * c.N 8 ≤ V)
    (h15 : c.N 533 ≤ V) (h16 : c.N 532 ≤ V)
    (h17 : ((c.N 2 * c.N 530 * c.N 8 - c.N 3 * c.N 531 * c.N 541 * c.N 8) +
      (c.N 3 * c.N 531 * c.N 541 * c.N 8 - c.N 2 * c.N 530 * c.N 8)) * c.N 533 ≤ V)
    (h18 : c.N 2 * c.N 530 * c.N 8 * (c.N 532 - c.N 533) ≤ V)
    (h19 : c.N 3 * c.N 531 * c.N 7 * c.N 542 ≤ V) : ND_allops O V lb c ndF2 := by
  simp [ND_allops, ndF2, ND_ops, exec, Config.next, Config.charge, Function.update_apply]
  omega

end Tables2

theorem ND_sign (O : Oracle) (c : Config) (V lb : ℕ) (h1 : c.N 543 ≤ V) (h2 : c.N 544 ≤ V) :
    ∃ cZ, DExec O noExt ndSign c cZ ∧
      cZ.N = Function.update c.N 501 (if c.N 544 ≤ c.N 543 then 1 else 0) ∧ cZ.L = c.L ∧
      cZ.A = c.A ∧ cZ.Lm = c.Lm ∧ cZ.Nm = c.Nm ∧ cZ.Am = c.Am ∧ cZ.result = c.result ∧
      cZ.word ≤ c.word + 3 * (4 * (V + 1) ^ 2) ∧ cZ.bit ≤ c.bit + 3 * (4 * (lb + 1) * (V + 1) ^ 2) := by
  have hs1 := ND_sz h1
  have hs2 := ND_sz h2
  have hc := ND_condB V lb
  have hV1 : 1 ≤ 4 * (V + 1) ^ 2 := by have := Nat.one_le_pow 2 (V + 1) (by omega); omega
  have hV2 : 4 * (V + 1) ^ 2 ≤ 4 * (lb + 1) * (V + 1) ^ 2 := by
    have := Nat.le_mul_of_pos_left ((V + 1) ^ 2) (show 0 < lb + 1 by omega)
    rw [mul_assoc]; omega
  by_cases h : c.N 543 < c.N 544
  · have hn : ¬ c.N 544 ≤ c.N 543 := by omega
    refine ⟨_, DExec.iteT _ _ _ c _ (by simp [Cond.holds, h])
      (DExec.ins (.nconst 501 0) _ (fun d hd => by cases hd)), ?_⟩
    refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · simp only [exec, Config.next, Config.charge, Cond.after, if_neg hn]
    · simp only [exec, Config.next, Config.charge, Cond.after, Cond.cw]; simp; omega
    · simp only [exec, Config.next, Config.charge, Cond.after, Cond.cb]; simp; omega
  · have hn : c.N 544 ≤ c.N 543 := by omega
    refine ⟨_, DExec.iteF _ _ _ c _ (by simp [Cond.holds, h])
      (DExec.ins (.nconst 501 1) _ (fun d hd => by cases hd)), ?_⟩
    refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · simp only [exec, Config.next, Config.charge, Cond.after, jmpC, if_pos hn]
    · simp only [exec, Config.next, Config.charge, Cond.after, Cond.cw, jmpC]; simp; omega
    · simp only [exec, Config.next, Config.charge, Cond.after, Cond.cb, jmpC]; simp; omega

theorem ND_zip (h : ℕ → ℕ → ℕ) (g : ℕ → ℕ) : ∀ l : List ℕ,
    List.zipWith h l (l.map g) = l.map (fun x => h x (g x))
  | [] => rfl
  | a :: l => by simp [ND_zip h g l]

def ndRsL (O : Oracle) (Δ : ℕ) (lam : ℚ) (c0 : Config) : List ℕ :=
  (childrenO O Δ (ndL Δ c0) (ndV Δ c0)).map fun cu =>
    unfoldO O Δ lam (kP Δ lam) (hP Δ lam) cu.1 cu.2

theorem ND_rsL (O : Oracle) (Δ : ℕ) (lam : ℚ) (c0 : Config) :
    ndRsL O Δ lam c0 = (List.range (ndUs O Δ c0).length).map (ndRs O Δ lam c0) := by
  unfold ndRsL childrenO; rw [List.map_map]; rfl

theorem ND_locQ (O : Oracle) (Δ : ℕ) (lam : ℚ) (c0 : Config) (a b r0 S0 : ℕ) :
    locQ a b (kP Δ lam) (etaN Δ lam.num.toNat lam.den) (etaD Δ lam.num.toNat lam.den) r0 S0
      (ndRsL O Δ lam c0) ((ndRsL O Δ lam c0).map (scaleS (kP Δ lam))) =
    (if b * ndP1 O Δ lam c0 (ndUs O Δ c0).length * r0 * etaD Δ lam.num.toNat lam.den ≤
        a * (2 ^ kP Δ lam) ^ ((ndUs O Δ c0).length + 1) * etaD Δ lam.num.toNat lam.den then 1 else 0,
      ((a * (2 ^ kP Δ lam) ^ ((ndUs O Δ c0).length + 1) * etaD Δ lam.num.toNat lam.den -
        b * ndP1 O Δ lam c0 (ndUs O Δ c0).length * r0 * etaD Δ lam.num.toNat lam.den) +
       (b * ndP1 O Δ lam c0 (ndUs O Δ c0).length * r0 * etaD Δ lam.num.toNat lam.den -
        a * (2 ^ kP Δ lam) ^ ((ndUs O Δ c0).length + 1) * etaD Δ lam.num.toNat lam.den)) *
        ndPm O Δ lam c0 (ndUs O Δ c0).length,
      ((a * (2 ^ kP Δ lam) ^ ((ndUs O Δ c0).length + 1) * etaD Δ lam.num.toNat lam.den -
        b * ndP1 O Δ lam c0 (ndUs O Δ c0).length * r0 * etaD Δ lam.num.toNat lam.den) +
       (b * ndP1 O Δ lam c0 (ndUs O Δ c0).length * r0 * etaD Δ lam.num.toNat lam.den -
        a * (2 ^ kP Δ lam) ^ ((ndUs O Δ c0).length + 1) * etaD Δ lam.num.toNat lam.den)) *
        ndPm O Δ lam c0 (ndUs O Δ c0).length +
        a * (2 ^ kP Δ lam) ^ ((ndUs O Δ c0).length + 1) * etaD Δ lam.num.toNat lam.den *
          (ndPd O Δ lam c0 (ndUs O Δ c0).length - ndPm O Δ lam c0 (ndUs O Δ c0).length),
      b * ndP1 O Δ lam c0 (ndUs O Δ c0).length * etaN Δ lam.num.toNat lam.den * S0 *
        ndPm O Δ lam c0 (ndUs O Δ c0).length) := by
  unfold locQ ndP1 ndPd ndPm
  simp only [ND_rsL]
  simp only [ND_zip]
  simp only [List.length_map, List.length_range, List.map_map]
  rfl

theorem ND_powe {M x p q : ℕ} (h : x ≤ M ^ p) (e : p = q) : x ≤ M ^ q := e ▸ h

theorem ND_maxRM (Δ : ℕ) (lam : ℚ) : maxR Δ lam ≤ ndM Δ lam := by
  unfold ndM; generalize 2 ^ kP Δ lam = t; omega

theorem ND_aM (Δ : ℕ) (lam : ℚ) : lam.num.toNat ≤ ndM Δ lam := by
  unfold ndM; generalize 2 ^ kP Δ lam = t; omega

theorem ND_bM (Δ : ℕ) (lam : ℚ) : lam.den ≤ ndM Δ lam := by
  unfold ndM; generalize 2 ^ kP Δ lam = t; omega

set_option maxHeartbeats 2000000 in
theorem ND_final {Δ : ℕ} {lam : ℚ} (O : Oracle) (lb : ℕ) (c0 : Config) (hO : OracleOK O Δ lb)
    (hown : frOwn Δ c0 (c0.N 500) ≤ maxR Δ lam)
    (hsown : frSown Δ c0 (c0.N 500) = scaleS (kP Δ lam) (frOwn Δ c0 (c0.N 500)))
    (Aw Ab Iw Ib : ℕ) (c : Config)
    (hc : ND_inv O Δ lam lb c0 Aw Ab Iw Ib (ndUs O Δ c0).length c) :
    ∃ cZ, DExec O noExt (.seq (ndSl ndF1) (.seq (ndSl ndF2) ndSign))
        (jmpC ((Cond.njlt 512 511).after c)) cZ ∧
      RegFrame bsNode [] c0 cZ ∧ MemBelow (fb Δ (c0.N 500)) c0 cZ ∧
      frV Δ cZ (c0.N 500) = ndV Δ c0 ∧ frUs Δ cZ (c0.N 500) = ndUs O Δ c0 ∧
      frRs Δ cZ (c0.N 500) = ndRsL O Δ lam c0 ∧
      frSs Δ cZ (c0.N 500) = (ndRsL O Δ lam c0).map (scaleS (kP Δ lam)) ∧
      frCur Δ cZ (c0.N 500) = 0 ∧
      (∀ o, 2 ≤ o → o < 8 → cZ.Nm (fb Δ (c0.N 500) + o) = c0.Nm (fb Δ (c0.N 500) + o)) ∧
      (∀ i < Δ, cZ.Nm (fb Δ (c0.N 500) + oAl Δ i) = c0.Nm (fb Δ (c0.N 500) + oAl Δ i)) ∧
      (cZ.N 501, cZ.N 502, cZ.N 503, cZ.N 504) =
        locQ lam.num.toNat lam.den (kP Δ lam) (etaN Δ lam.num.toNat lam.den)
          (etaD Δ lam.num.toNat lam.den) (frOwn Δ c0 (c0.N 500)) (frSown Δ c0 (c0.N 500))
          (ndRsL O Δ lam c0) ((ndRsL O Δ lam c0).map (scaleS (kP Δ lam))) ∧
      cZ.word ≤ c0.word + Aw + (ndUs O Δ c0).length * Iw +
        32 * (4 * (ndB Δ lam (c0.N 500) + 1) ^ 2) ∧
      cZ.bit ≤ c0.bit + Ab + (ndUs O Δ c0).length * Ib +
        32 * (4 * (lb + 1) * (ndB Δ lam (c0.N 500) + 1) ^ 2) := by
  rw [ND_locQ]
  set j := c0.N 500 with hj
  set V := ndB Δ lam j with hV
  set F := fb Δ j with hF
  set us := ndUs O Δ c0 with hus
  set d := us.length with hd
  set K := 2 ^ kP Δ lam with hK
  set ED := etaD Δ lam.num.toNat lam.den with hEDd
  set EN := etaN Δ lam.num.toNat lam.den with hENd
  set a := lam.num.toNat with ha
  set b := lam.den with hb
  set r0 := frOwn Δ c0 j with hr0d
  set S0 := frSown Δ c0 j with hS0d
  obtain ⟨hPc, hLc, rfc, mbc, cV, cDd, cUs, cHd, cAl, cOld, c500, c510, c511, c512, c514, c530,
    c531, c532, c533, -, cw, cb⟩ := hc
  obtain ⟨hZ, -, -, hA, hB, -, -, -, -, hEN, hED, -⟩ := hPc
  change c.N 0 = 0 at hZ
  change c.N 2 = a at hA
  change c.N 3 = b at hB
  change c.N 7 = EN at hEN
  change c.N 8 = ED at hED
  have hdΔ : d ≤ Δ := ND_resid_len hO _ _
  have hfsz : fsz Δ = 4 * Δ + 8 := rfl
  have hM10 := ND_M10 Δ lam

  obtain ⟨cL, hcL⟩ : ∃ x, x = jmpC ((Cond.njlt 512 511).after c) := ⟨_, rfl⟩
  rw [← hcL]
  have hLN : cL.N = c.N := by rw [hcL]; rfl
  have hLM : cL.Lm = c.Lm ∧ cL.Nm = c.Nm ∧ cL.Am = c.Am := by rw [hcL]; exact ⟨rfl, rfl, rfl⟩
  have hLw : cL.word = c.word + (1 + sz d + sz d) + 1 := by
    rw [hcL]; show c.word + (1 + sz (c.N 512) + sz (c.N 511)) + 1 = _; rw [c512, c511]
  have hLb : cL.bit = c.bit + (1 + sz d + sz d) + 1 := by
    rw [hcL]; show c.bit + (1 + sz (c.N 512) + sz (c.N 511)) + 1 = _; rw [c512, c511]
  have rfL : RegFrame bsNode [] c cL := by
    rw [hcL]; exact ⟨fun _ _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩, rfl⟩

  have h1 : cL.N 514 = cL.N 510 + 1 := by rw [hLN, c514, c510]
  have h0 : cL.N 0 = 0 := by rw [hLN, hZ]
  obtain ⟨cF1, hcF1⟩ : ∃ x, x = ndRun O cL ndF1 := ⟨_, rfl⟩
  have dF1 : DExec O noExt (ndSl ndF1) cL cF1 := hcF1 ▸ ND_run O _ (by decide) cL
  have hr0 : c.Nm (F + 4) = r0 := cHd 4 (by omega) (by omega)
  have hS0 : c.Nm (F + 5) = S0 := cHd 5 (by omega) (by omega)
  have Br0 : r0 ≤ ndM Δ lam := hown.trans (ND_maxRM Δ lam)
  have BS0 : S0 ≤ ndM Δ lam ^ 2 := by
    have := ND_SM Δ lam _ hown; rw [← hsown] at this; exact this
  have costF1 := ND_run_cost O V lb ndF1 cL (ND_F1_ops O cL V lb h1 h0
    (by rw [hLN, c510]; exact ND_fbB Δ lam j 5 (by omega))
    (by rw [hLN, c510, hLM.2.1, hr0]; exact ND_M_B Δ lam j Br0)
    (by rw [hLN, c510, hLM.2.1, hS0]; exact ND_pow_B Δ lam j BS0 (by omega)))
  rw [← hcF1] at costF1
  have rfF1 : RegFrame [bNode] [] cL cF1 := hcF1 ▸ ND_wr_run O _ ndF1 (by decide) cL
  have hF1N : ∀ x, x ≠ 542 → x ≠ 540 → x ≠ 518 → x ≠ 541 → cF1.N x = c.N x := by
    intro x e1 e2 e3 e4
    rw [hcF1, ND_F1_N O cL h1 h0, if_neg e1, if_neg e2, if_neg e3, if_neg e4, hLN]
  have G541 : cF1.N 541 = r0 := by
    rw [hcF1, ND_F1_N O cL h1 h0, if_neg (by decide), if_neg (by decide), if_neg (by decide),
      if_pos rfl, hLM.2.1, hLN, c510, hr0]
  have G542 : cF1.N 542 = S0 := by
    rw [hcF1, ND_F1_N O cL h1 h0, if_pos rfl, hLM.2.1, hLN, c510, hS0]
  have F1M : cF1.Nm = Function.update c.Nm (F + 1) 0 ∧ cF1.Lm = c.Lm ∧ cF1.Am = c.Am := by
    rw [hcF1, (ND_F1_M O cL h1 h0).1, (ND_F1_M O cL h1 h0).2.1, (ND_F1_M O cL h1 h0).2.2, hLN,
      c510, hLM.1, hLM.2.1, hLM.2.2]
    exact ⟨rfl, rfl, rfl⟩
  have G2 : cF1.N 2 = a := (hF1N 2 (by decide) (by decide) (by decide) (by decide)).trans hA
  have G3 : cF1.N 3 = b := (hF1N 3 (by decide) (by decide) (by decide) (by decide)).trans hB
  have G7 : cF1.N 7 = EN := (hF1N 7 (by decide) (by decide) (by decide) (by decide)).trans hEN
  have G8 : cF1.N 8 = ED := (hF1N 8 (by decide) (by decide) (by decide) (by decide)).trans hED
  have G530 : cF1.N 530 = K ^ (d + 1) :=
    (hF1N 530 (by decide) (by decide) (by decide) (by decide)).trans c530
  have G531 : cF1.N 531 = ndP1 O Δ lam c0 d :=
    (hF1N 531 (by decide) (by decide) (by decide) (by decide)).trans c531
  have G532 : cF1.N 532 = ndPd O Δ lam c0 d :=
    (hF1N 532 (by decide) (by decide) (by decide) (by decide)).trans c532
  have G533 : cF1.N 533 = ndPm O Δ lam c0 d :=
    (hF1N 533 (by decide) (by decide) (by decide) (by decide)).trans c533

  obtain ⟨cF2, hcF2⟩ : ∃ x, x = ndRun O cF1 ndF2 := ⟨_, rfl⟩
  have dF2 : DExec O noExt (ndSl ndF2) cF1 cF2 := hcF2 ▸ ND_run O _ (by decide) cF1
  set M := ndM Δ lam with hMd
  have BA : a ≤ M ^ 1 := by rw [pow_one]; exact ND_aM Δ lam
  have BB : b ≤ M ^ 1 := by rw [pow_one]; exact ND_bM Δ lam
  have BED : ED ≤ M ^ 1 := by rw [pow_one]; exact ND_EDM Δ lam
  have BEN : EN ≤ M ^ 1 := by rw [pow_one]; exact ND_ENM Δ lam
  have Br0' : r0 ≤ M ^ 1 := by rw [pow_one]; exact Br0
  have BK : K ^ (d + 1) ≤ M ^ (d + 1) := Nat.pow_le_pow_left (ND_KM Δ lam) _
  have BP1 : ndP1 O Δ lam c0 d ≤ M ^ d := ND_P1_le O Δ lam c0 d
  have BPd : ndPd O Δ lam c0 d ≤ M ^ (2 * d) := ND_Pd_le O Δ lam c0 d
  have BPm : ndPm O Δ lam c0 d ≤ M ^ (2 * d) := ND_Pm_le O Δ lam c0 d
  have BN1 : a * K ^ (d + 1) * ED ≤ M ^ (d + 3) :=
    ND_powe (ND_mulM (ND_mulM BA BK) BED) (by ring)
  have BN2 : b * ndP1 O Δ lam c0 d * r0 * ED ≤ M ^ (d + 3) :=
    ND_powe (ND_mulM (ND_mulM (ND_mulM BB BP1) Br0') BED) (by ring)
  have BDen : b * ndP1 O Δ lam c0 d * EN * S0 ≤ M ^ (d + 4) :=
    ND_powe (ND_mulM (ND_mulM (ND_mulM BB BP1) BEN) BS0) (by ring)
  have BT : (a * K ^ (d + 1) * ED - b * ndP1 O Δ lam c0 d * r0 * ED) +
      (b * ndP1 O Δ lam c0 d * r0 * ED - a * K ^ (d + 1) * ED) ≤ M ^ (d + 3) := by omega
  have hB := fun {x p : ℕ} (h : x ≤ M ^ p) (hp : p ≤ 8 * Δ + 20) => ND_pow_B Δ lam j h hp
  have hops := ND_F2_ops O cF1 V lb
  rw [G2, G3, G7, G8, G530, G531, G532, G533, G541, G542] at hops
  have costF2 := ND_run_cost O V lb ndF2 cF1 (hops (hB BA (by omega)) (hB BK (by omega))
    (hB (ND_mulM BA BK) (by omega)) (hB BED (by omega)) (hB BB (by omega)) (hB BP1 (by omega))
    (hB (ND_mulM BB BP1) (by omega)) (hB Br0' (by omega)) (hB (ND_mulM (ND_mulM BB BP1) Br0') (by omega))
    (hB BEN (by omega)) (hB (ND_mulM (ND_mulM BB BP1) BEN) (by omega)) (hB BS0 (by omega))
    (hB BN1 (by omega)) (hB BN2 (by omega)) (hB BPm (by omega)) (hB BPd (by omega))
    (hB (ND_mulM BT BPm) (by omega)) (hB (ND_mulM BN1 ((Nat.sub_le _ _).trans BPd)) (by omega))
    (hB BDen (by omega)))
  rw [← hcF2] at costF2
  have rfF2 : RegFrame [bNode] [] cF1 cF2 := hcF2 ▸ ND_wr_run O _ ndF2 (by decide) cF1
  obtain ⟨E543, E544, E502, E503, E504⟩ := ND_F2_N O cF1
  simp only [← hcF2, G2, G3, G7, G8, G530, G531, G532, G533, G541, G542] at E543 E544 E502 E503 E504
  have F2M := ND_F2_M O cF1
  rw [← hcF2] at F2M

  obtain ⟨cZ, dZ, hZN, hZL, hZA, hZLm, hZNm, hZAm, hZres, hZw, hZb⟩ :=
    ND_sign O cF2 V lb (by rw [E543]; exact hB BN1 (by omega)) (by rw [E544]; exact hB BN2 (by omega))
  have ZNm : cZ.Nm = Function.update c.Nm (F + 1) 0 := by rw [hZNm, F2M.1, F1M.1]
  have ZLm : cZ.Lm = c.Lm := by rw [hZLm, F2M.2.1, F1M.2.1]
  have ZAm : cZ.Am = c.Am := by rw [hZAm, F2M.2.2, F1M.2.2]
  have rfZ : RegFrame [bNode] [] cF2 cZ :=
    ⟨fun x hx _ => by rw [hZN, Function.update_apply, if_neg (fun h => hx (by subst h; decide))],
      fun x _ => ⟨by rw [hZL], by rw [hZA]⟩, hZres⟩
  have ZN : ∀ x, x ≠ 501 → cZ.N x = cF2.N x := fun x hx => by
    rw [hZN, Function.update_apply, if_neg hx]
  have rfa : RegFrame bsNode [] c cF1 := ND_rf_trans rfL rfF1 (by decide) (by decide) (by simp) (by simp)
  have rfb : RegFrame bsNode [] c cF2 := ND_rf_trans rfa rfF2 (by decide) (by decide) (by simp) (by simp)
  have rfZc : RegFrame bsNode [] c cZ := ND_rf_trans rfb rfZ (by decide) (by decide) (by simp) (by simp)
  have hsd : sz d ≤ V := ND_sz (ND_M_B Δ lam j (by have := ND_DM Δ lam; omega))
  have hcond := ND_condB V lb
  have hV1 : 1 ≤ 4 * (V + 1) ^ 2 := by have := Nat.one_le_pow 2 (V + 1) (by omega); omega
  have hV2 : 4 * (V + 1) ^ 2 ≤ 4 * (lb + 1) * (V + 1) ^ 2 := by
    have := Nat.le_mul_of_pos_left ((V + 1) ^ 2) (show 0 < lb + 1 by omega)
    rw [mul_assoc]; omega
  refine ⟨cZ, DExec.seq _ _ _ _ _ dF1 (DExec.seq _ _ _ _ _ dF2 dZ),
    ND_rf_trans rfc rfZc (by decide) (by decide) (by simp) (by simp),
    ND_mb_trans mbc (ND_mb_upd F (F + 1) 0 c cZ ZNm ZLm ZAm (by omega)) le_rfl,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold frV; rw [ZLm]; exact cV
  · unfold frUs frD
    rw [ZNm, Function.update_apply, if_neg (by omega), cDd, ZLm]
    calc (List.range d).map (fun i => c.Lm (F + 1 + i)) =
        (List.range d).map (fun i => us.getD i 0) :=
          List.map_congr_left (fun i hi => cUs i (List.mem_range.mp hi))
      _ = us := by rw [ND_take_eq us d le_rfl, List.take_length]
  · unfold frRs frD
    rw [ZNm, Function.update_apply, if_neg (by omega), cDd, ND_rsL]
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    rw [Function.update_apply, if_neg (by unfold oR; omega)]
    exact (cOld i hi).1
  · unfold frSs frD
    rw [ZNm, Function.update_apply, if_neg (by omega), cDd, ND_rsL, List.map_map]
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    rw [Function.update_apply, if_neg (by unfold oS; omega)]
    exact (cOld i hi).2
  · unfold frCur; rw [ZNm, Function.update_apply, if_pos rfl]
  · intro o h1 h2
    rw [ZNm, Function.update_apply, if_neg (by omega)]; exact cHd o h1 h2
  · intro i hi
    rw [ZNm, Function.update_apply, if_neg (by unfold oAl; omega)]; exact cAl i hi
  · rw [hZN, Function.update_self, Function.update_of_ne (show (502 : ℕ) ≠ 501 by decide),
      Function.update_of_ne (show (503 : ℕ) ≠ 501 by decide),
      Function.update_of_ne (show (504 : ℕ) ≠ 501 by decide), E502, E503, E504, E543, E544]
  · have e1 : cF1.word ≤ cL.word + 10 * (4 * (V + 1) ^ 2) := costF1.1
    have e2 : cF2.word ≤ cF1.word + 16 * (4 * (V + 1) ^ 2) := costF2.1
    omega
  · have e1 : cF1.bit ≤ cL.bit + 10 * (4 * (lb + 1) * (V + 1) ^ 2) := costF1.2
    have e2 : cF2.bit ≤ cF1.bit + 16 * (4 * (lb + 1) * (V + 1) ^ 2) := costF2.2
    omega

theorem ND_arith (V W j Kr Ku Cx d Δ L : ℕ) (hL : 1 ≤ L) (hV : V = W * (j + 1)) (hd : d ≤ Δ) :
    10 * (4 * L * (V + 1) ^ 2) + Kr * L * (j + 1) ^ 2 +
      d * (31 * (4 * L * (V + 1) ^ 2) + Ku * L * (j + 2) ^ 2 + Cx + 1) +
      32 * (4 * L * (V + 1) ^ 2) ≤
    ((42 + 31 * Δ) * (4 * (W + 1) ^ 2) + Kr + 4 * Δ * Ku + Δ * (Cx + 1)) * L * (j + 1) ^ 2 := by
  have hA : (V + 1) ^ 2 ≤ (W + 1) ^ 2 * (j + 1) ^ 2 := by
    rw [← mul_pow]; apply Nat.pow_le_pow_left; rw [hV]; nlinarith
  have hB : (j + 2) ^ 2 ≤ 4 * (j + 1) ^ 2 := by nlinarith
  have hC : 1 ≤ (j + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hLt : 1 ≤ L * (j + 1) ^ 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hX : 4 * L * (V + 1) ^ 2 ≤ 4 * L * ((W + 1) ^ 2 * (j + 1) ^ 2) := Nat.mul_le_mul_left _ hA
  have hY : Ku * L * (j + 2) ^ 2 ≤ Ku * L * (4 * (j + 1) ^ 2) := Nat.mul_le_mul_left _ hB
  have hZ : Cx + 1 ≤ (Cx + 1) * (L * (j + 1) ^ 2) := Nat.le_mul_of_pos_right _ hLt
  have hI : 31 * (4 * L * (V + 1) ^ 2) + Ku * L * (j + 2) ^ 2 + Cx + 1 ≤
      31 * (4 * L * ((W + 1) ^ 2 * (j + 1) ^ 2)) + Ku * L * (4 * (j + 1) ^ 2) +
        (Cx + 1) * (L * (j + 1) ^ 2) := by omega
  have hdI := Nat.mul_le_mul hd hI
  calc _ ≤ 42 * (4 * L * ((W + 1) ^ 2 * (j + 1) ^ 2)) + Kr * L * (j + 1) ^ 2 +
        Δ * (31 * (4 * L * ((W + 1) ^ 2 * (j + 1) ^ 2)) + Ku * L * (4 * (j + 1) ^ 2) +
          (Cx + 1) * (L * (j + 1) ^ 2)) := by omega
    _ = _ := by ring

theorem ND_seq3 {O : Oracle} {a b c e : Stmt} {x y z : Config}
    (h1 : DExec O noExt (.seq a (.seq b c)) x y) (h2 : DExec O noExt e y z) :
    DExec O noExt (.seq a (.seq b (.seq c e))) x z := by
  cases h1 with
  | seq _ _ _ c1 _ ha hbc =>
    cases hbc with
    | seq _ _ _ c2 _ hb hc =>
      exact .seq _ _ _ _ _ ha (.seq _ _ _ _ _ hb (.seq _ _ _ _ _ hc h2))

theorem nodeCode_spec (resid unf sqrt : Stmt) (hr : ResidSpec resid) (hu : UnfSpec unf)
    (hs : SqrtSpec sqrt) : NodeSpec (nodeCode resid unf sqrt) := by
  refine ⟨nodeCode_wf resid unf sqrt hr.1 hu.1 hs.1, fun Δ lam hst => ?_⟩
  refine ⟨(42 + 31 * Δ) * (4 * (ndW Δ lam + 1) ^ 2) + (hr.2 Δ lam hst).choose +
    4 * Δ * (hu.2 Δ lam hst).choose + Δ * (hs.2.choose (ndXm Δ lam) + 1), ?_⟩
  intro O lb c0 hO hL hP j k L v us rs Ss hfr hown hsown
  set Kr := (hr.2 Δ lam hst).choose with hKr
  set Ku := (hu.2 Δ lam hst).choose with hKu
  set Cx := hs.2.choose (ndXm Δ lam) with hCx
  have hfr' : ∀ j' < c0.N 500, frCur Δ c0 j' ≤ Δ + 1 := hfr
  obtain ⟨c₁, d1, hinv0⟩ := ND_init resid hr hst O lb c0 hO hL hP hfr'
    (ndIw Δ lam Ku Cx (c0.N 500)) (ndIb Δ lam Ku Cx lb (c0.N 500))
  obtain ⟨c', hinvd, dL⟩ := ND_loop O (.njlt 512 511) (ndBody unf sqrt)
    (ND_inv O Δ lam lb c0 (ndAw Δ lam Kr (c0.N 500)) (ndAb Δ lam Kr lb (c0.N 500))
      (ndIw Δ lam Ku Cx (c0.N 500)) (ndIb Δ lam Ku Cx lb (c0.N 500)))
    (ndUs O Δ c0).length
    (fun i hi c hc => ND_iter unf sqrt hu hs hst O lb c0 hO hfr' _ _ i hi c hc)
    (fun c hc => by
      have h1 := hc.2.2.2.2.2.2.2.2.2.2.2.2.1
      have h2 := hc.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      simp [Cond.holds, h1, h2]) c₁ hinv0
  obtain ⟨cZ, dF, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, zw, zb⟩ :=
    ND_final O lb c0 hO hown hsown _ _ _ _ c' hinvd
  have hdΔ : (ndUs O Δ c0).length ≤ Δ := ND_resid_len hO _ _
  have aw := ND_arith (ndB Δ lam (c0.N 500)) (ndW Δ lam) (c0.N 500) Kr Ku Cx
    (ndUs O Δ c0).length Δ 1 le_rfl rfl hdΔ
  have ab := ND_arith (ndB Δ lam (c0.N 500)) (ndW Δ lam) (c0.N 500) Kr Ku Cx
    (ndUs O Δ c0).length Δ (lb + 1) (by omega) rfl hdΔ
  simp only [mul_one] at aw
  refine ⟨cZ, ND_seq3 d1 (DExec.seq _ _ _ _ _ dL dF), z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, ?_, ?_⟩
  · have e : cZ.word ≤ c0.word + (10 * (4 * (ndB Δ lam (c0.N 500) + 1) ^ 2) + Kr * (c0.N 500 + 1) ^ 2) +
        (ndUs O Δ c0).length * (31 * (4 * (ndB Δ lam (c0.N 500) + 1) ^ 2) + Ku * (c0.N 500 + 2) ^ 2 +
          Cx + 1) + 32 * (4 * (ndB Δ lam (c0.N 500) + 1) ^ 2) := zw
    show cZ.word ≤ c0.word + ((42 + 31 * Δ) * (4 * (ndW Δ lam + 1) ^ 2) + Kr + 4 * Δ * Ku +
      Δ * (Cx + 1)) * (c0.N 500 + 1) ^ 2
    omega
  · have e : cZ.bit ≤ c0.bit + (10 * (4 * (lb + 1) * (ndB Δ lam (c0.N 500) + 1) ^ 2) +
        Kr * (lb + 1) * (c0.N 500 + 1) ^ 2) +
        (ndUs O Δ c0).length * (31 * (4 * (lb + 1) * (ndB Δ lam (c0.N 500) + 1) ^ 2) +
          Ku * (lb + 1) * (c0.N 500 + 2) ^ 2 + Cx + 1) +
        32 * (4 * (lb + 1) * (ndB Δ lam (c0.N 500) + 1) ^ 2) := zb
    show cZ.bit ≤ c0.bit + ((42 + 31 * Δ) * (4 * (ndW Δ lam + 1) ^ 2) + Kr + 4 * Δ * Ku +
      Δ * (Cx + 1)) * (lb + 1) * (c0.N 500 + 1) ^ 2
    omega

end HCLS

end


