-- Prove2me | Definitions.hex_66.hex_3f.Def_CMatch_IF
-- name    : CMatch_IF
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T13:30:49.149436+00:00
-- url     : https://prove2.me/theorems/663f8391-b215-4456-badd-c835713fea06
-- title:
--   Catalytic matching: L1 language and interfaces
-- statement:
--   Defines the register language L1: states with registers, input and catalyst heads, catalyst and output tapes; programs with sequencing, tests and loops; and their cost-annotated big-step semantics. It also contains the specifications (interfaces) of every layer: basic macros, $K$-bit catalyst arithmetic, the coefficient engine for $\mathrm{coeff}_k\,\mathrm{charpolyRev}(M)$, matrix-entry oracles, the rank and determinant-valuation procedures, improvement search, Phase 1 and Phase 2, together with the statements of the mathematical facts used. It is one unit of the machine-checked proof that maximum matching is in catalytic logspace with polynomial time (main theorem `maximum_matching_in_clp`). The proof works in a register language L1, which is compiled to the platform's catalytic Turing machine model. The algorithm combines compress-or-compute over catalyst blocks, Geelen's local search for maximum-rank evaluations of the Tutte matrix, and isolation via a threshold test on weighted determinants, all evaluated by a catalytic Berkowitz engine working modulo $2^K$.
-- source:
--   Agarwala–Mertz, Maximum Matching and Related Problems in Catalytic Logspace (mission resources), §3; implementation of the catalytic algorithm

import Mathlib
import Definitions.hex_24.hex_82.Def_CatalyticMatching_General_Encoding
import Definitions.hex_ef.hex_24.Def_CatalyticMatching_General_Matching
import Definitions.hex_4f.hex_36.Def_CatalyticMatching_General_CatalyticSpace
import Definitions.hex_7a.hex_41.Def_CatalyticMatching_General_SearchRelations

section
namespace CatalyticMatching.Impl
structure St (R : ℕ) where
  reg : Fin R → ℕ
  ih : ℕ
  ch : ℕ
  cat : List Bool
  out : List Bool
inductive Cond (R : ℕ) where
  | zero (r : Fin R)
  | lt (r s : Fin R)
  | odd (r : Fin R)
  | inSym (v : Option Bool)
  | catSym (v : Option Bool)
  | inOrigin
  | catOrigin
  | neg (c : Cond R)
inductive Op (R : ℕ) where
  | inc (r : Fin R)
  | dec (r : Fin R)
  | clr (r : Fin R)
  | mov (r s : Fin R)
  | add (r s : Fin R)
  | sub (r s : Fin R)
  | shl (r : Fin R)
  | shr (r : Fin R)
  | inL
  | inR
  | catL
  | catR
  | catW (b : Bool)
  | emit (b : Bool)
inductive Prog (R : ℕ) where
  | skip
  | op (o : Op R)
  | seq (p q : Prog R)
  | ite (c : Cond R) (p q : Prog R)
  | loop (c : Cond R) (p : Prog R)
variable {R : ℕ}
def inSymAt (x : List Bool) (s : St R) : Option Bool :=
  if s.ih = 0 then none else x[s.ih - 1]?
def Cond.eval (x : List Bool) : Cond R → St R → Bool
  | .zero r, s => s.reg r == 0
  | .lt r t, s => decide (s.reg r < s.reg t)
  | .odd r, s => s.reg r % 2 == 1
  | .inSym v, s => inSymAt x s == v
  | .catSym v, s => s.cat[s.ch]? == v
  | .inOrigin, s => s.ih == 0
  | .catOrigin, s => s.ch == 0
  | .neg c, s => !(c.eval x s)
def setReg (s : St R) (r : Fin R) (v : ℕ) : St R :=
  { s with reg := Function.update s.reg r v }
def Op.sem (x : List Bool) (w : ℕ) : Op R → St R → St R
  | .inc r, s => setReg s r ((s.reg r + 1) % 2 ^ w)
  | .dec r, s => setReg s r (s.reg r - 1)
  | .clr r, s => setReg s r 0
  | .mov r t, s => setReg s r (s.reg t)
  | .add r t, s => setReg s r ((s.reg r + s.reg t) % 2 ^ w)
  | .sub r t, s => setReg s r (s.reg r - s.reg t)
  | .shl r, s => setReg s r ((2 * s.reg r) % 2 ^ w)
  | .shr r, s => setReg s r (s.reg r / 2)
  | .inL, s => { s with ih := s.ih - 1 }
  | .inR, s => { s with ih := if s.ih ≤ x.length then s.ih + 1 else s.ih }
  | .catL, s => { s with ch := s.ch - 1 }
  | .catR, s => { s with ch := if s.ch < s.cat.length then s.ch + 1 else s.ch }
  | .catW b, s => { s with cat := s.cat.set s.ch b }
  | .emit b, s => { s with out := s.out ++ [b] }
inductive Exec (x : List Bool) (w : ℕ) : Prog R → St R → St R → ℕ → Prop
  | skip (s : St R) : Exec x w .skip s s 0
  | op (o : Op R) (s : St R) : Exec x w (.op o) s (o.sem x w s) 1
  | seq {p q : Prog R} {s s₁ s₂ : St R} {t₁ t₂ : ℕ} :
      Exec x w p s s₁ t₁ → Exec x w q s₁ s₂ t₂ → Exec x w (.seq p q) s s₂ (t₁ + t₂)
  | iteT {c : Cond R} {p q : Prog R} {s s' : St R} {t : ℕ} :
      c.eval x s = true → Exec x w p s s' t → Exec x w (.ite c p q) s s' (t + 1)
  | iteF {c : Cond R} {p q : Prog R} {s s' : St R} {t : ℕ} :
      c.eval x s = false → Exec x w q s s' t → Exec x w (.ite c p q) s s' (t + 1)
  | loopF {c : Cond R} {p : Prog R} {s : St R} :
      c.eval x s = false → Exec x w (.loop c p) s s 1
  | loopT {c : Cond R} {p : Prog R} {s s₁ s₂ : St R} {t₁ t₂ : ℕ} :
      c.eval x s = true → Exec x w p s s₁ t₁ → Exec x w (.loop c p) s₁ s₂ t₂ →
      Exec x w (.loop c p) s s₂ (t₁ + t₂ + 1)
def initSt (x τ : List Bool) : St R :=
  ⟨fun r => if r.val = 0 then x.length + 2 else 0, 0, 0, τ, []⟩
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
variable {R : ℕ} {x : List Bool} {w : ℕ}
theorem Exec.det {P : Prog R} {s s₁ s₂ : St R} {t₁ t₂ : ℕ}
    (h₁ : Exec x w P s s₁ t₁) (h₂ : Exec x w P s s₂ t₂) : s₁ = s₂ ∧ t₁ = t₂ := by
  induction h₁ generalizing s₂ t₂ with
  | skip => cases h₂; exact ⟨rfl, rfl⟩
  | op => cases h₂; exact ⟨rfl, rfl⟩
  | seq _ _ ih₁ ih₂ =>
    cases h₂ with
    | seq ha hb =>
      obtain ⟨rfl, rfl⟩ := ih₁ ha
      obtain ⟨rfl, rfl⟩ := ih₂ hb
      exact ⟨rfl, rfl⟩
  | iteT hc _ ih =>
    cases h₂ with
    | iteT _ hb => obtain ⟨rfl, rfl⟩ := ih hb; exact ⟨rfl, rfl⟩
    | iteF hc' _ => simp_all
  | iteF hc _ ih =>
    cases h₂ with
    | iteT hc' _ => simp_all
    | iteF _ hb => obtain ⟨rfl, rfl⟩ := ih hb; exact ⟨rfl, rfl⟩
  | loopF hc =>
    cases h₂ with
    | loopF => exact ⟨rfl, rfl⟩
    | loopT hc' _ _ => simp_all
  | loopT hc _ _ ih₁ ih₂ =>
    cases h₂ with
    | loopF hc' => simp_all
    | loopT _ ha hb =>
      obtain ⟨rfl, rfl⟩ := ih₁ ha
      obtain ⟨rfl, rfl⟩ := ih₂ hb
      exact ⟨rfl, rfl⟩
def Terminates (x : List Bool) (w : ℕ) (P : Prog R) (s : St R) (Q : St R → Prop) (B : ℕ) : Prop :=
  ∃ s' t, Exec x w P s s' t ∧ Q s' ∧ t ≤ B
theorem Terminates.mono {P : Prog R} {s : St R} {Q Q' : St R → Prop} {B B' : ℕ}
    (h : Terminates x w P s Q B) (hQ : ∀ s', Q s' → Q' s') (hB : B ≤ B') :
    Terminates x w P s Q' B' := by
  obtain ⟨s', t, he, hq, ht⟩ := h
  exact ⟨s', t, he, hQ s' hq, ht.trans hB⟩
theorem Terminates.seq {P Q : Prog R} {s : St R} {M F : St R → Prop} {B₁ B₂ : ℕ}
    (h₁ : Terminates x w P s M B₁) (h₂ : ∀ s', M s' → Terminates x w Q s' F B₂) :
    Terminates x w (.seq P Q) s F (B₁ + B₂) := by
  obtain ⟨s₁, t₁, he₁, hm, ht₁⟩ := h₁
  obtain ⟨s₂, t₂, he₂, hf, ht₂⟩ := h₂ s₁ hm
  exact ⟨s₂, t₁ + t₂, .seq he₁ he₂, hf, by omega⟩
theorem Terminates.skip {s : St R} {Q : St R → Prop} {B : ℕ} (h : Q s) :
    Terminates x w (.skip : Prog R) s Q B :=
  ⟨s, 0, .skip s, h, Nat.zero_le _⟩
theorem Terminates.op {o : Op R} {s : St R} {Q : St R → Prop} {B : ℕ} (h : Q (o.sem x w s))
    (hB : 1 ≤ B) : Terminates x w (.op o) s Q B :=
  ⟨_, 1, .op o s, h, hB⟩
theorem Terminates.ite {c : Cond R} {P Q : Prog R} {s : St R} {F : St R → Prop} {B : ℕ}
    (hT : c.eval x s = true → Terminates x w P s F B)
    (hF : c.eval x s = false → Terminates x w Q s F B) :
    Terminates x w (.ite c P Q) s F (B + 1) := by
  cases hc : c.eval x s
  · obtain ⟨s', t, he, hf, ht⟩ := hF hc
    exact ⟨s', t + 1, .iteF hc he, hf, by omega⟩
  · obtain ⟨s', t, he, hf, ht⟩ := hT hc
    exact ⟨s', t + 1, .iteT hc he, hf, by omega⟩
theorem Terminates.loop {c : Cond R} {p : Prog R} (I : St R → Prop) (μ : St R → ℕ) (B : ℕ)
    (hstep : ∀ s, I s → c.eval x s = true →
      Terminates x w p s (fun s' => I s' ∧ μ s' < μ s) B) :
    ∀ s, I s → Terminates x w (.loop c p) s (fun s' => I s' ∧ c.eval x s' = false)
      ((μ s + 1) * (B + 1)) := by
  intro s
  induction h : μ s using Nat.strong_induction_on generalizing s with
  | _ m ih =>
    intro hI
    cases hc : c.eval x s
    · exact ⟨s, 1, .loopF hc, ⟨hI, hc⟩, by nlinarith⟩
    · obtain ⟨s₁, t₁, he₁, ⟨hI₁, hμ⟩, ht₁⟩ := hstep s hI hc
      obtain ⟨s₂, t₂, he₂, hf, ht₂⟩ := ih (μ s₁) (h ▸ hμ) s₁ rfl hI₁
      refine ⟨s₂, t₁ + t₂ + 1, .loopT hc he₁ he₂, hf, ?_⟩
      have : (μ s₁ + 1) * (B + 1) ≤ m * (B + 1) := Nat.mul_le_mul_right _ (by omega)
      nlinarith
def forUp (i n : Fin R) (body : Prog R) : Prog R :=
  .loop (.lt i n) (.seq body (.op (.inc i)))
theorem Terminates.forUp {i n : Fin R} {body : Prog R} (I : ℕ → St R → Prop) (N B : ℕ)
    (hN : N < 2 ^ w) (hIi : ∀ k s v, I k s → I k (setReg s i v))
    (hbody : ∀ k s, k < N → I k s → s.reg i = k → s.reg n = N →
      Terminates x w body s (fun s' => I (k + 1) s' ∧ s'.reg i = k ∧ s'.reg n = N) B) :
    ∀ k₀ s, k₀ ≤ N → I k₀ s → s.reg i = k₀ → s.reg n = N →
      Terminates x w (forUp i n body) s (fun s' => I N s' ∧ s'.reg i = N ∧ s'.reg n = N)
        ((N - k₀ + 1) * (B + 2)) := by
  intro k₀ s hk₀ hI hi hn
  have hin : i ≠ n ∨ i = n := by tauto
  have key := Terminates.loop (x := x) (w := w) (c := .lt i n) (p := .seq body (.op (.inc i)))
    (fun s => ∃ k, k ≤ N ∧ I k s ∧ s.reg i = k ∧ s.reg n = N) (fun s => N - s.reg i) (B + 1)
    (by
      rintro s ⟨k, hk, hIk, hik, hnk⟩ hc
      simp only [Cond.eval, decide_eq_true_eq] at hc
      have hkN : k < N := by omega
      have h1 := hbody k s hkN hIk hik hnk
      refine (Terminates.seq h1 (fun s' hs' => Terminates.op ?_ le_rfl)).mono (fun s' h => h) le_rfl
      obtain ⟨hI', hi', hn'⟩ := hs'
      have hidx : i ≠ n := by
        intro h; subst h; omega
      refine ⟨⟨k + 1, by omega, ?_, ?_, ?_⟩, ?_⟩
      · exact hIi _ _ _ hI'
      · simp [Op.sem, setReg, hi', Nat.mod_eq_of_lt (show k + 1 < 2 ^ w by omega)]
      · simp [Op.sem, setReg, Function.update_of_ne hidx.symm, hn']
      · simp [Op.sem, setReg, hi', Nat.mod_eq_of_lt (show k + 1 < 2 ^ w by omega)]; omega)
    s ⟨k₀, hk₀, hI, hi, hn⟩
  refine key.mono ?_ ?_
  · rintro s' ⟨⟨k, hk, hIk, hik, hnk⟩, hc⟩
    simp only [Cond.eval, decide_eq_false_iff_not, not_lt] at hc
    have : k = N := by omega
    subst this
    exact ⟨hIk, hik, hnk⟩
  · simp [hi]
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
abbrev NR : ℕ := 512
abbrev Reg := Fin NR
def rg (k : ℕ) : Reg := ⟨k % NR, Nat.mod_lt _ (by norm_num)⟩
def RegOK (w : ℕ) (s : St NR) : Prop := ∀ q, s.reg q < 2 ^ w
def Scr (tb k : ℕ) (q : Reg) : Prop := tb ≤ q.val ∧ q.val < tb + k
def Frame (S : Reg → Prop) (s s' : St NR) : Prop :=
  (∀ q, ¬ S q → s'.reg q = s.reg q) ∧ s'.cat = s.cat ∧ s'.out = s.out
def FrameC (S : Reg → Prop) (s s' : St NR) : Prop :=
  (∀ q, ¬ S q → s'.reg q = s.reg q) ∧ s'.out = s.out ∧ s'.cat.length = s.cat.length
def bitsVal (cat : List Bool) (a len : ℕ) : ℕ :=
  ∑ i ∈ Finset.range len, if cat.getD (a + i) false then 2 ^ i else 0
def bitsSet (cat : List Bool) (a len v : ℕ) : List Bool :=
  cat.mapIdx (fun j b => if a ≤ j ∧ j < a + len then v.testBit (j - a) else b)
def inBit (x : List Bool) (p : ℕ) : Bool := if p = 0 then false else x.getD (p - 1) false
structure LibOps where
  setK : Reg → ℕ → ℕ → Prog NR
  mul : Reg → Reg → Reg → ℕ → Prog NR
  divmod : Reg → Reg → Reg → Reg → ℕ → Prog NR
  readIn : Reg → Reg → ℕ → Prog NR
  readBits : Reg → Reg → Reg → ℕ → Prog NR
  writeBits : Reg → Reg → Reg → ℕ → Prog NR
abbrev libScr : ℕ := 8
structure LibOK (L : LibOps) : Prop where
  setK : ∀ (x : List Bool) (w : ℕ) (r : Reg) (k tb : ℕ) (s : St NR),
    tb + libScr ≤ NR → ¬ Scr tb libScr r → RegOK w s → k < 2 ^ w →
    Terminates x w (L.setK r k tb) s
      (fun s' => s'.reg r = k ∧ Frame (fun q => q = r ∨ Scr tb libScr q) s s' ∧ RegOK w s')
      (10 * (Nat.log 2 k + 2))
  mul : ∀ (x : List Bool) (w : ℕ) (r a b : Reg) (tb : ℕ) (s : St NR),
    tb + libScr ≤ NR → ¬ Scr tb libScr r → ¬ Scr tb libScr a → ¬ Scr tb libScr b →
    RegOK w s → 2 * (s.reg a * s.reg b) < 2 ^ w →
    Terminates x w (L.mul r a b tb) s
      (fun s' => s'.reg r = s.reg a * s.reg b ∧
        Frame (fun q => q = r ∨ Scr tb libScr q) s s' ∧ RegOK w s')
      (20 * (w + 2))
  divmod : ∀ (x : List Bool) (w : ℕ) (q m a b : Reg) (tb : ℕ) (s : St NR),
    tb + libScr ≤ NR → ¬ Scr tb libScr q → ¬ Scr tb libScr m → ¬ Scr tb libScr a →
    ¬ Scr tb libScr b → q ≠ m → 0 < s.reg b → RegOK w s →
    Terminates x w (L.divmod q m a b tb) s
      (fun s' => s'.reg q = s.reg a / s.reg b ∧ s'.reg m = s.reg a % s.reg b ∧
        Frame (fun q' => q' = q ∨ q' = m ∨ Scr tb libScr q') s s' ∧ RegOK w s')
      (20 * (s.reg a / s.reg b + 2))
  readIn : ∀ (x : List Bool) (w : ℕ) (d p : Reg) (tb : ℕ) (s : St NR),
    tb + libScr ≤ NR → ¬ Scr tb libScr d → ¬ Scr tb libScr p → RegOK w s → 1 ≤ w →
    s.ih ≤ x.length + 1 → s.reg p ≤ x.length + 1 →
    Terminates x w (L.readIn d p tb) s
      (fun s' => s'.reg d = (if inBit x (s.reg p) then 1 else 0) ∧
        Frame (fun q => q = d ∨ Scr tb libScr q) s s' ∧ RegOK w s' ∧ s'.ih ≤ x.length + 1)
      (10 * (s.ih + s.reg p + 2))
  readBits : ∀ (x : List Bool) (w : ℕ) (d a len : Reg) (tb : ℕ) (s : St NR),
    tb + libScr ≤ NR → ¬ Scr tb libScr d → ¬ Scr tb libScr a → ¬ Scr tb libScr len →
    RegOK w s → s.reg len < w → s.ch ≤ s.cat.length → s.reg a + s.reg len ≤ s.cat.length →
    Terminates x w (L.readBits d a len tb) s
      (fun s' => s'.reg d = bitsVal s.cat (s.reg a) (s.reg len) ∧
        Frame (fun q => q = d ∨ Scr tb libScr q) s s' ∧ RegOK w s' ∧ s'.ch ≤ s'.cat.length)
      (10 * (s.ch + s.reg a + s.reg len + 2))
  writeBits : ∀ (x : List Bool) (w : ℕ) (a len v : Reg) (tb : ℕ) (s : St NR),
    tb + libScr ≤ NR → ¬ Scr tb libScr a → ¬ Scr tb libScr len → ¬ Scr tb libScr v →
    RegOK w s → s.reg len < w → s.ch ≤ s.cat.length → s.reg a + s.reg len ≤ s.cat.length →
    Terminates x w (L.writeBits a len v tb) s
      (fun s' => s'.cat = bitsSet s.cat (s.reg a) (s.reg len) (s.reg v) ∧
        (∀ q, ¬ Scr tb libScr q → s'.reg q = s.reg q) ∧ s'.out = s.out ∧ RegOK w s' ∧
        s'.ch ≤ s'.cat.length)
      (10 * (s.ch + s.reg a + s.reg len + 2))
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
variable {x : List Bool} {w : ℕ}
@[simp] theorem setReg_reg_self (s : St NR) (r : Reg) (v : ℕ) : (setReg s r v).reg r = v := by
  simp [setReg]
theorem setReg_reg_ne (s : St NR) {r q : Reg} (v : ℕ) (h : q ≠ r) : (setReg s r v).reg q = s.reg q := by
  simp [setReg, Function.update_of_ne h]
@[simp] theorem setReg_ih (s : St NR) (r : Reg) (v : ℕ) : (setReg s r v).ih = s.ih := rfl
@[simp] theorem setReg_ch (s : St NR) (r : Reg) (v : ℕ) : (setReg s r v).ch = s.ch := rfl
@[simp] theorem setReg_cat (s : St NR) (r : Reg) (v : ℕ) : (setReg s r v).cat = s.cat := rfl
@[simp] theorem setReg_out (s : St NR) (r : Reg) (v : ℕ) : (setReg s r v).out = s.out := rfl
theorem RegOK.setReg {s : St NR} (h : RegOK w s) {r : Reg} {v : ℕ} (hv : v < 2 ^ w) :
    RegOK w (setReg s r v) := by
  intro q
  by_cases hq : q = r
  · subst hq; simpa using hv
  · rw [setReg_reg_ne _ _ hq]; exact h q
theorem RegOK.sem {s : St NR} (h : RegOK w s) (o : Op NR) : RegOK w (o.sem x w s) := by
  have hp : 0 < 2 ^ w := Nat.pos_of_ne_zero (by positivity)
  cases o with
  | inc r => exact h.setReg (Nat.mod_lt _ hp)
  | dec r => exact h.setReg (lt_of_le_of_lt (Nat.sub_le _ _) (h r))
  | clr r => exact h.setReg hp
  | mov r t => exact h.setReg (h t)
  | add r t => exact h.setReg (Nat.mod_lt _ hp)
  | sub r t => exact h.setReg (lt_of_le_of_lt (Nat.sub_le _ _) (h r))
  | shl r => exact h.setReg (Nat.mod_lt _ hp)
  | shr r => exact h.setReg (lt_of_le_of_lt (Nat.div_le_self _ _) (h r))
  | inL => exact h
  | inR => exact h
  | catL => exact h
  | catR => exact h
  | catW b => exact h
  | emit b => exact h
theorem Exec.regOK {P : Prog NR} {s s' : St NR} {t : ℕ} (he : Exec x w P s s' t) (h : RegOK w s) :
    RegOK w s' := by
  induction he with
  | skip => exact h
  | op o s => exact h.sem o
  | seq _ _ ih₁ ih₂ => exact ih₂ (ih₁ h)
  | iteT _ _ ih => exact ih h
  | iteF _ _ ih => exact ih h
  | loopF _ => exact h
  | loopT _ _ _ ih₁ ih₂ => exact ih₂ (ih₁ h)
theorem Op.sem_catLen (o : Op NR) (s : St NR) : (o.sem x w s).cat.length = s.cat.length := by
  cases o <;> simp [Op.sem, setReg]
theorem Op.sem_heads (o : Op NR) (s : St NR) (h1 : s.ih ≤ x.length + 1) (h2 : s.ch ≤ s.cat.length) :
    (o.sem x w s).ih ≤ x.length + 1 ∧ (o.sem x w s).ch ≤ (o.sem x w s).cat.length := by
  cases o <;> simp only [Op.sem, setReg] <;> (try split_ifs) <;> simp_all <;> omega
theorem Exec.heads {P : Prog NR} {s s' : St NR} {t : ℕ} (he : Exec x w P s s' t)
    (h1 : s.ih ≤ x.length + 1) (h2 : s.ch ≤ s.cat.length) :
    s'.ih ≤ x.length + 1 ∧ s'.ch ≤ s'.cat.length := by
  induction he with
  | skip => exact ⟨h1, h2⟩
  | op o s => exact Op.sem_heads o s h1 h2
  | seq _ _ ih₁ ih₂ => exact ih₂ (ih₁ h1 h2).1 (ih₁ h1 h2).2
  | iteT _ _ ih => exact ih h1 h2
  | iteF _ _ ih => exact ih h1 h2
  | loopF _ => exact ⟨h1, h2⟩
  | loopT _ _ _ ih₁ ih₂ => exact ih₂ (ih₁ h1 h2).1 (ih₁ h1 h2).2
theorem Exec.catLen {P : Prog NR} {s s' : St NR} {t : ℕ} (he : Exec x w P s s' t) :
    s'.cat.length = s.cat.length := by
  induction he with
  | skip => rfl
  | op o s => exact Op.sem_catLen o s
  | seq _ _ ih₁ ih₂ => rw [ih₂, ih₁]
  | iteT _ _ ih => exact ih
  | iteF _ _ ih => exact ih
  | loopF _ => rfl
  | loopT _ _ _ ih₁ ih₂ => rw [ih₂, ih₁]
theorem rg_val {k : ℕ} (hk : k < NR) : (rg k).val = k := Nat.mod_eq_of_lt hk
theorem scr_rg {tb i k : ℕ} (hi : i < k) (hk : tb + k ≤ NR) : Scr tb k (rg (tb + i)) := by
  unfold Scr; rw [rg_val (by omega)]; omega
theorem ne_of_scr {tb k : ℕ} {q r : Reg} (hq : Scr tb k q) (hr : ¬ Scr tb k r) : r ≠ q := by
  rintro rfl; exact hr hq
theorem rg_ne {tb i j : ℕ} (hij : i ≠ j) (hi : tb + i < NR) (hj : tb + j < NR) :
    rg (tb + i) ≠ rg (tb + j) := by
  intro h
  have := congrArg Fin.val h
  rw [rg_val hi, rg_val hj] at this
  omega
theorem scr_mono {tb k k' : ℕ} {q : Reg} (h : Scr tb k q) (hk : k ≤ k') : Scr tb k' q := by
  unfold Scr at *; omega
def catHome : Prog NR := .loop (.neg .catOrigin) (.op .catL)
def inHome : Prog NR := .loop (.neg .inOrigin) (.op .inL)
def catFwd (t : Reg) : Prog NR := .loop (.neg (.zero t)) (.seq (.op .catR) (.op (.dec t)))
def inFwd (t : Reg) : Prog NR := .loop (.neg (.zero t)) (.seq (.op .inR) (.op (.dec t)))
theorem exec_catHome : ∀ (k : ℕ) (s : St NR), s.ch = k →
    Exec x w catHome s { s with ch := 0 } (2 * k + 1) := by
  intro k
  induction k with
  | zero =>
    intro s hs
    have : ({ s with ch := 0 } : St NR) = s := by cases s; simp_all
    rw [this]; exact .loopF (by simp [Cond.eval, hs])
  | succ k ih =>
    intro s hs
    have h1 := Exec.op (x := x) (w := w) Op.catL s
    have h2 := ih (Op.catL.sem x w s) (by simp [Op.sem, hs])
    have := Exec.loopT (c := .neg .catOrigin) (by simp [Cond.eval, hs]) h1 h2
    simpa [Op.sem, catHome, show 1 + (2 * k + 1) + 1 = 2 * (k + 1) + 1 by ring] using this
theorem exec_inHome : ∀ (k : ℕ) (s : St NR), s.ih = k →
    Exec x w inHome s { s with ih := 0 } (2 * k + 1) := by
  intro k
  induction k with
  | zero =>
    intro s hs
    have : ({ s with ih := 0 } : St NR) = s := by cases s; simp_all
    rw [this]; exact .loopF (by simp [Cond.eval, hs])
  | succ k ih =>
    intro s hs
    have h1 := Exec.op (x := x) (w := w) Op.inL s
    have h2 := ih (Op.inL.sem x w s) (by simp [Op.sem, hs])
    have := Exec.loopT (c := .neg .inOrigin) (by simp [Cond.eval, hs]) h1 h2
    simpa [Op.sem, inHome, show 1 + (2 * k + 1) + 1 = 2 * (k + 1) + 1 by ring] using this
theorem exec_catFwd (t : Reg) : ∀ (k : ℕ) (s : St NR), s.reg t = k → s.ch + k ≤ s.cat.length →
    Exec x w (catFwd t) s { setReg s t 0 with ch := s.ch + k } (3 * k + 1) := by
  intro k
  induction k with
  | zero =>
    intro s hs _
    have : ({ setReg s t 0 with ch := s.ch + 0 } : St NR) = s := by
      cases s; simp only [setReg, Nat.add_zero, St.mk.injEq, and_true]
      funext q; by_cases h : q = t <;> simp_all
    rw [this]; exact .loopF (by simp [Cond.eval, hs])
  | succ k ih =>
    intro s hs hk
    have h1 : Exec x w (.seq (.op .catR) (.op (.dec t))) s
        (Op.sem x w (.dec t) (Op.sem x w .catR s)) 2 := .seq (.op _ _) (.op _ _)
    set s1 := Op.sem x w (.dec t) (Op.sem x w .catR s) with hs1
    have e1 : s1.reg t = k := by simp [s1, Op.sem, setReg, hs]
    have e2 : s1.ch = s.ch + 1 := by simp [s1, Op.sem, setReg]; omega
    have e3 : s1.cat = s.cat := by simp [s1, Op.sem, setReg]
    have h2 := ih s1 e1 (by rw [e2, e3]; omega)
    have := Exec.loopT (c := .neg (.zero t)) (by simp [Cond.eval, hs]) h1 h2
    have hfin : ({ setReg s1 t 0 with ch := s1.ch + k } : St NR) = { setReg s t 0 with ch := s.ch + (k + 1) } := by
      have hlt : s.ch < s.cat.length := by omega
      simp [s1, Op.sem, setReg, hlt, Function.update_idem]; omega
    rw [hfin] at this
    simpa [catFwd, show 2 + (3 * k + 1) + 1 = 3 * (k + 1) + 1 by ring] using this
theorem exec_inFwd (t : Reg) : ∀ (k : ℕ) (s : St NR), s.reg t = k → s.ih + k ≤ x.length + 1 →
    Exec x w (inFwd t) s { setReg s t 0 with ih := s.ih + k } (3 * k + 1) := by
  intro k
  induction k with
  | zero =>
    intro s hs _
    have : ({ setReg s t 0 with ih := s.ih + 0 } : St NR) = s := by
      cases s; simp only [setReg, Nat.add_zero, St.mk.injEq, and_true]
      funext q; by_cases h : q = t <;> simp_all
    rw [this]; exact .loopF (by simp [Cond.eval, hs])
  | succ k ih =>
    intro s hs hk
    have h1 : Exec x w (.seq (.op .inR) (.op (.dec t))) s
        (Op.sem x w (.dec t) (Op.sem x w .inR s)) 2 := .seq (.op _ _) (.op _ _)
    set s1 := Op.sem x w (.dec t) (Op.sem x w .inR s) with hs1
    have e1 : s1.reg t = k := by simp [s1, Op.sem, setReg, hs]
    have e2 : s1.ih = s.ih + 1 := by simp [s1, Op.sem, setReg]; omega
    have h2 := ih s1 e1 (by rw [e2]; omega)
    have := Exec.loopT (c := .neg (.zero t)) (by simp [Cond.eval, hs]) h1 h2
    have hfin : ({ setReg s1 t 0 with ih := s1.ih + k } : St NR) = { setReg s t 0 with ih := s.ih + (k + 1) } := by
      have hlt : s.ih ≤ x.length := by omega
      simp [s1, Op.sem, setReg, hlt, Function.update_idem]; omega
    rw [hfin] at this
    simpa [inFwd, show 2 + (3 * k + 1) + 1 = 3 * (k + 1) + 1 by ring] using this
def Op.inS (S : Reg → Prop) : Op NR → Prop
  | .inc r => S r
  | .dec r => S r
  | .clr r => S r
  | .mov r _ => S r
  | .add r _ => S r
  | .sub r _ => S r
  | .shl r => S r
  | .shr r => S r
  | .inL => True
  | .inR => True
  | .catL => True
  | .catR => True
  | .catW _ => False
  | .emit _ => False
theorem Frame.refl' (S : Reg → Prop) (s : St NR) : Frame S s s := ⟨fun _ _ => rfl, rfl, rfl⟩
theorem Frame.trans' {S : Reg → Prop} {s₁ s₂ s₃ : St NR} (h₁ : Frame S s₁ s₂) (h₂ : Frame S s₂ s₃) :
    Frame S s₁ s₃ :=
  ⟨fun q hq => (h₂.1 q hq).trans (h₁.1 q hq), h₂.2.1.trans h₁.2.1, h₂.2.2.trans h₁.2.2⟩
theorem Frame.mono' {S S' : Reg → Prop} {s s' : St NR} (h : Frame S s s') (hS : ∀ q, S q → S' q) :
    Frame S' s s' :=
  ⟨fun q hq => h.1 q (fun h' => hq (hS q h')), h.2⟩
theorem Frame.setReg' {S : Reg → Prop} {s₀ s : St NR} (h : Frame S s₀ s) {r : Reg} (hr : S r) (v : ℕ) :
    Frame S s₀ (setReg s r v) :=
  ⟨fun q hq => by
    rw [setReg_reg_ne _ _ (fun (e : q = r) => hq (e ▸ hr))]; exact h.1 q hq, h.2.1, h.2.2⟩
theorem Frame.sem {S : Reg → Prop} {s₀ s : St NR} (h : Frame S s₀ s) (o : Op NR) (ho : o.inS S) :
    Frame S s₀ (o.sem x w s) := by
  cases o <;> simp only [Op.inS] at ho
  all_goals first
    | exact Frame.setReg' h ho _
    | exact ho.elim
    | exact ⟨h.1, h.2.1, h.2.2⟩
theorem Terminates.op' {o : Op NR} {s : St NR} {Q : St NR → Prop} (h : Q (o.sem x w s)) :
    Terminates x w (.op o) s Q 1 := Terminates.op h le_rfl
theorem Terminates.ofExec {P : Prog NR} {s s' : St NR} {t : ℕ} {Q : St NR → Prop}
    (he : Exec x w P s s' t) (hq : Q s') : Terminates x w P s Q t := ⟨s', t, he, hq, le_rfl⟩
theorem size_half_lt {k : ℕ} (hk : 0 < k) : Nat.size (k / 2) < Nat.size k := by
  have h1 := Nat.lt_size_self k
  have hpos : 0 < Nat.size k := Nat.size_pos.2 hk
  have h2 : 2 ^ (Nat.size k) = 2 * 2 ^ (Nat.size k - 1) := by
    rw [← pow_succ']; congr 1; omega
  have : k / 2 < 2 ^ (Nat.size k - 1) := by omega
  exact lt_of_le_of_lt (Nat.size_le.2 this) (by omega)
theorem size_le_log (k : ℕ) : Nat.size k ≤ Nat.log 2 k + 1 :=
  Nat.size_le.2 (Nat.lt_pow_succ_log_self (by norm_num) k)
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
def zadd (K v : ℕ) (c : ℤ) : ℕ := (((v : ℤ) + c) % (2 ^ K : ℤ)).toNat
def sgn (sg : ℕ) : ℤ := if sg = 0 then 1 else -1
def Disj (a b K : ℕ) : Prop := a + K ≤ b ∨ b + K ≤ a
structure KOps where
  addVal : Reg → Reg → Reg → Reg → Reg → ℕ → Prog NR
  mulAdd : Reg → Reg → Reg → Reg → Reg → ℕ → Prog NR
abbrev kScr : ℕ := 32
structure KOK (O : KOps) : Prop where
  addVal : ∀ (x : List Bool) (w : ℕ) (a sg mag sh K : Reg) (tb : ℕ) (s : St NR),
    tb + kScr ≤ NR → (∀ q ∈ [a, sg, mag, sh, K], ¬ Scr tb kScr q) → RegOK w s →
    1 ≤ s.reg K → s.ch ≤ s.cat.length → s.reg a + s.reg K ≤ s.cat.length →
    s.cat.length < 2 ^ w → 2 * s.reg mag < 2 ^ w →
    Terminates x w (O.addVal a sg mag sh K tb) s
      (fun s' => s'.cat = bitsSet s.cat (s.reg a) (s.reg K)
          (zadd (s.reg K) (bitsVal s.cat (s.reg a) (s.reg K))
            (sgn (s.reg sg) * s.reg mag * 2 ^ s.reg sh)) ∧
        (∀ q, ¬ Scr tb kScr q → s'.reg q = s.reg q) ∧ s'.out = s.out ∧ RegOK w s' ∧
        s'.ch ≤ s'.cat.length)
      (100 * (s.reg K + 2) * (s.cat.length + w + 2))
  mulAdd : ∀ (x : List Bool) (w : ℕ) (r a b sg K : Reg) (tb : ℕ) (s : St NR),
    tb + kScr ≤ NR → (∀ q ∈ [r, a, b, sg, K], ¬ Scr tb kScr q) → RegOK w s →
    1 ≤ s.reg K → s.ch ≤ s.cat.length →
    s.reg r + s.reg K ≤ s.cat.length → s.reg a + s.reg K ≤ s.cat.length →
    s.reg b + s.reg K ≤ s.cat.length → s.cat.length < 2 ^ w →
    Disj (s.reg r) (s.reg a) (s.reg K) → Disj (s.reg r) (s.reg b) (s.reg K) →
    Terminates x w (O.mulAdd r a b sg K tb) s
      (fun s' => s'.cat = bitsSet s.cat (s.reg r) (s.reg K)
          (zadd (s.reg K) (bitsVal s.cat (s.reg r) (s.reg K))
            (sgn (s.reg sg) * bitsVal s.cat (s.reg a) (s.reg K) * bitsVal s.cat (s.reg b) (s.reg K))) ∧
        (∀ q, ¬ Scr tb kScr q → s'.reg q = s.reg q) ∧ s'.out = s.out ∧ RegOK w s' ∧
        s'.ch ≤ s'.cat.length)
      (100 * (s.reg K + 2) ^ 2 * (s.cat.length + w + 2))
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
def entVal (sg mag sh : ℕ) : ℤ := sgn sg * mag * 2 ^ sh
def matOf (d : ℕ) (M : ℕ → ℕ → ℤ) : Matrix (Fin d) (Fin d) ℤ := fun i j => M i j
def HeadsOK (x : List Bool) (s : St NR) : Prop := s.ih ≤ x.length + 1 ∧ s.ch ≤ s.cat.length
abbrev EntCode := Reg → Reg → Reg → Reg → Reg → ℕ → Prog NR
def EntOK (x : List Bool) (w : ℕ) (ent : EntCode) (oscr : ℕ) (Pinv : St NR → Prop) (d : ℕ)
    (M : ℕ → ℕ → ℤ) (Bo : ℕ) : Prop :=
  ∀ (ei ej osg omag osh : Reg) (ob : ℕ) (s : St NR), ob + oscr ≤ NR →
    64 ≤ ob →
    (∀ s₁ s₂ : St NR, Pinv s₁ → (∀ q, ¬ Scr ob oscr q → s₂.reg q = s₁.reg q) →
      s₂.cat = s₁.cat → s₂.out = s₁.out → Pinv s₂) →
    (∀ q ∈ [ei, ej, osg, omag, osh], ¬ Scr ob oscr q) → [ei, ej, osg, omag, osh].Nodup →
    Pinv s → RegOK w s → HeadsOK x s → s.reg ei < d → s.reg ej < d →
    Terminates x w (ent ei ej osg omag osh ob) s
      (fun s' => entVal (s'.reg osg) (s'.reg omag) (s'.reg osh) = M (s.reg ei) (s.reg ej) ∧
        Frame (fun q => q = osg ∨ q = omag ∨ q = osh ∨ Scr ob oscr q) s s' ∧
        RegOK w s' ∧ HeadsOK x s' ∧ 2 * s'.reg omag < 2 ^ w)
      Bo
def lowBitZ (K : ℕ) (c : ℤ) : ℕ :=
  if c % (2 ^ K : ℤ) = 0 then K else padicValNat 2 (c % (2 ^ K : ℤ)).toNat
abbrev engScr : ℕ := 128
def engCost (d K m : ℕ) : ℕ := 1000000 * (d + 2) ^ 16 * (K + 2) ^ 3 * m
structure EngOps where
  size : ℕ → ℕ → ℕ
  run : EntCode → ℕ → Reg → Reg → Reg → Reg → Reg → ℕ → Prog NR
  lowBit : EntCode → ℕ → Reg → Reg → Reg → Reg → Reg → ℕ → Prog NR
def EngStable (Pinv : St NR → Prop) (tb tot eb sz : ℕ) : Prop :=
  ∀ s s' : St NR, Pinv s → (∀ q, ¬ Scr tb tot q → s'.reg q = s.reg q) →
    s'.cat.length = s.cat.length → s'.out = s.out →
    (∀ i, (i < eb ∨ eb + sz ≤ i) → s'.cat.getD i false = s.cat.getD i false) → Pinv s'
structure EngOK (E : EngOps) : Prop where
  size_le : ∀ d K, E.size d K ≤ 64 * (d + 2) ^ 3 * (K + 1)
  size_ge : ∀ d K, K ≤ E.size d K
  run : ∀ (x : List Bool) (w : ℕ) (ent : EntCode) (oscr : ℕ) (Pinv : St NR → Prop)
    (M : ℕ → ℕ → ℤ) (Bo : ℕ) (eb dR kR KR sgR : Reg) (tb : ℕ) (s : St NR),
    tb + engScr + oscr ≤ NR → (∀ q ∈ [eb, dR, kR, KR, sgR], ¬ Scr tb (engScr + oscr) q) →
    EntOK x w ent oscr Pinv (s.reg dR) M Bo →
    EngStable Pinv tb (engScr + oscr) (s.reg eb) (E.size (s.reg dR) (s.reg KR)) →
    Pinv s → RegOK w s → HeadsOK x s →
    1 ≤ s.reg KR → s.reg eb + E.size (s.reg dR) (s.reg KR) ≤ s.cat.length →
    s.cat.length < 2 ^ w → (s.reg dR + 2) ^ 3 < 2 ^ w → s.reg kR ≤ s.reg dR →
    Terminates x w (E.run ent oscr eb dR kR KR sgR tb) s
      (fun s' => s'.cat = bitsSet s.cat (s.reg eb) (s.reg KR)
          (zadd (s.reg KR) (bitsVal s.cat (s.reg eb) (s.reg KR))
            (sgn (s.reg sgR) * ((matOf (s.reg dR) M).charpolyRev.coeff (s.reg kR)))) ∧
        (∀ q, ¬ Scr tb (engScr + oscr) q → s'.reg q = s.reg q) ∧ s'.out = s.out ∧
        RegOK w s' ∧ HeadsOK x s')
      (engCost (s.reg dR) (s.reg KR) (s.cat.length + w + Bo + 2))
  lowBit : ∀ (x : List Bool) (w : ℕ) (ent : EntCode) (oscr : ℕ) (Pinv : St NR → Prop)
    (M : ℕ → ℕ → ℤ) (Bo : ℕ) (eb dR kR KR out : Reg) (tb : ℕ) (s : St NR),
    tb + engScr + oscr ≤ NR → (∀ q ∈ [eb, dR, kR, KR, out], ¬ Scr tb (engScr + oscr) q) →
    out ∉ [eb, dR, kR, KR] →
    EntOK x w ent oscr Pinv (s.reg dR) M Bo →
    EngStable Pinv tb (engScr + oscr) (s.reg eb) (E.size (s.reg dR) (s.reg KR)) →
    (∀ s s' : St NR, Pinv s → (∀ q, q ≠ out → ¬ Scr tb (engScr + oscr) q → s'.reg q = s.reg q) →
      s'.cat = s.cat → s'.out = s.out → Pinv s') →
    Pinv s → RegOK w s → HeadsOK x s →
    1 ≤ s.reg KR → s.reg eb + E.size (s.reg dR) (s.reg KR) ≤ s.cat.length →
    s.cat.length < 2 ^ w → (s.reg dR + 2) ^ 3 < 2 ^ w → s.reg kR ≤ s.reg dR →
    Terminates x w (E.lowBit ent oscr eb dR kR KR out tb) s
      (fun s' => s'.reg out = lowBitZ (s.reg KR) ((matOf (s.reg dR) M).charpolyRev.coeff (s.reg kR)) ∧
        (∀ q, q ≠ out → ¬ Scr tb (engScr + oscr) q → s'.reg q = s.reg q) ∧
        s'.cat = s.cat ∧ s'.out = s.out ∧ RegOK w s' ∧ HeadsOK x s')
      (4 * (s.reg KR + 2) * engCost (s.reg dR) (s.reg KR) (s.cat.length + w + Bo + 2))
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
open CatalyticMatching.General
open Classical in
noncomputable def tmat {n : ℕ} (G : SimpleGraph (Fin n)) (a : Fin n → Fin n → ℚ) :
    Matrix (Fin n) (Fin n) ℚ :=
  fun i j => if G.Adj i j then (if i < j then a i j else -a j i) else 0
def upd {n : ℕ} {α : Type*} (a : Fin n → Fin n → α) (i j : Fin n) (y : α) : Fin n → Fin n → α :=
  fun p q => if p = i ∧ q = j then y else a p q
def zrc {n : ℕ} {α : Type*} [Zero α] (A : Matrix (Fin n) (Fin n) α) (u : Fin n) :
    Matrix (Fin n) (Fin n) α :=
  fun i j => if i = u ∨ j = u then 0 else A i j
noncomputable def defi {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun u => (zrc A u).rank = A.rank)
def Improves {n : ℕ} (A A' : Matrix (Fin n) (Fin n) ℚ) : Prop :=
  A.rank < A'.rank ∨ (A'.rank = A.rank ∧ defi A ⊂ defi A')
open Classical in
noncomputable def wmat {n : ℕ} (G : SimpleGraph (Fin n)) (a : Fin n → Fin n → ℚ)
    (W : Fin n → Fin n → ℕ) : Matrix (Fin n) (Fin n) (Polynomial ℚ) :=
  fun i j => if G.Adj i j then
    (if i < j then Polynomial.monomial (W i j) (a i j) else -Polynomial.monomial (W j i) (a j i))
    else 0
def zeroE {n : ℕ} {α : Type*} [Zero α] (A : Matrix (Fin n) (Fin n) α) (i j : Fin n) :
    Matrix (Fin n) (Fin n) α :=
  fun p q => if (p = i ∧ q = j) ∨ (p = j ∧ q = i) then 0 else A p q
def idRC {n : ℕ} {α : Type*} [Zero α] [One α] (A : Matrix (Fin n) (Fin n) α) (i j : Fin n) :
    Matrix (Fin n) (Fin n) α :=
  fun p q => if p = i ∨ p = j ∨ q = i ∨ q = j then (if p = q then 1 else 0) else A p q
def thr {n : ℕ} (G : SimpleGraph (Fin n)) (a : Fin n → Fin n → ℚ) (W : Fin n → Fin n → ℕ)
    (i j : Fin n) : Prop :=
  (zeroE (wmat G a W) i j).det ≠ 0 ∧ (idRC (wmat G a W) i j).det ≠ 0 ∧
  (zeroE (wmat G a W) i j).det.natTrailingDegree =
    (idRC (wmat G a W) i j).det.natTrailingDegree + 2 * W i j
def inM {n : ℕ} (G : SimpleGraph (Fin n)) (a : Fin n → Fin n → ℚ) (W : Fin n → Fin n → ℕ)
    (i j : Fin n) : Prop :=
  G.Adj i j ∧ ¬ ((zeroE (wmat G a W) i j).det ≠ 0 ∧
    (zeroE (wmat G a W) i j).det.natTrailingDegree = (wmat G a W).det.natTrailingDegree)
def IsPMPairs {m : ℕ} (H : SimpleGraph (Fin m)) (S : Fin m → Fin m → Prop) : Prop :=
  (∀ p q, S p q → p < q ∧ H.Adj p q) ∧ ∀ v, ∃! pq : Fin m × Fin m, S pq.1 pq.2 ∧ (v = pq.1 ∨ v = pq.2)
def dummyAdj {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ) (p q : Fin (n + d)) : Prop :=
  (∃ (hp : p.val < n) (hq : q.val < n), G.Adj ⟨p.val, hp⟩ ⟨q.val, hq⟩) ∨
    (p.val < n ∧ n ≤ q.val) ∨ (n ≤ p.val ∧ q.val < n)
theorem dummyAdj_symm {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ) (p q : Fin (n + d))
    (h : dummyAdj G d p q) : dummyAdj G d q p := by
  rcases h with ⟨hp, hq, h⟩ | h | h
  · exact Or.inl ⟨hq, hp, h.symm⟩
  · exact Or.inr (Or.inr ⟨h.2, h.1⟩)
  · exact Or.inr (Or.inl ⟨h.2, h.1⟩)
theorem dummyAdj_irrefl {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ) (p : Fin (n + d)) :
    ¬ dummyAdj G d p p := by
  intro h
  rcases h with ⟨hp, _, h⟩ | h | h
  · exact G.loopless.irrefl _ h
  · omega
  · omega
def dummyG {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ) : SimpleGraph (Fin (n + d)) where
  Adj := dummyAdj G d
  symm := ⟨fun p q h => dummyAdj_symm G d p q h⟩
  loopless := ⟨fun p h => dummyAdj_irrefl G d p h⟩
noncomputable def srStep {m : ℕ} (H : SimpleGraph (Fin m)) (pq : Fin m × Fin m) :
    SimpleGraph (Fin m) := by
  classical
  exact if pq.1 < pq.2 ∧ H.Adj pq.1 pq.2 ∧
      (∃ S, IsPMPairs (H.deleteEdges {s(pq.1, pq.2)}) S) then
    H.deleteEdges {s(pq.1, pq.2)} else H
noncomputable def srRun {m : ℕ} (G : SimpleGraph (Fin m)) : SimpleGraph (Fin m) :=
  (vertexPairs m).foldl srStep G
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
def gLg (n : ℕ) : ℕ := Nat.log 2 (4 * n * n + 4 * n + 4) + 1
def gN2 (n : ℕ) : ℕ := 2 * n
def gS (n : ℕ) : ℕ := gN2 n * gN2 n
def gB (n : ℕ) : ℕ := 8 * gLg n
def gBS (n : ℕ) : ℕ := gS n * gB n
def gY (n : ℕ) : ℕ := gN2 n + 2
def gs (n : ℕ) : ℕ := gN2 n * (gLg n + gB n) + 2
def gK (n : ℕ) : ℕ := (gN2 n * (gLg n + 2 * gB n) + 2) + (gs n * (gN2 n * 2 ^ gB n + 1) + 1)
def gRA (_n : ℕ) : ℕ := 0
def gRB (n : ℕ) : ℕ := gS n * gBS n
def gRC (n : ℕ) : ℕ := 2 * (gS n * gBS n)
def gEB (n : ℕ) : ℕ := 4 * (gS n * gBS n)
def gESZ (n : ℕ) : ℕ := 64 * (gN2 n + 3) ^ 3 * (gK n + 1)
def gU (n : ℕ) : ℕ := gEB n + gESZ n
def slotAddr (n base r e : ℕ) : ℕ := base + r * gBS n + e * gB n
def fwAddr (n base r : ℕ) : ℕ := base + r * gBS n + 4 * gLg n
def RN : Reg := rg 1
def RN2 : Reg := rg 2
def RS : Reg := rg 3
def RLg : Reg := rg 4
def RB : Reg := rg 5
def RBS : Reg := rg 6
def RK : Reg := rg 7
def Rs : Reg := rg 8
def REB : Reg := rg 9
def RY : Reg := rg 10
def RRA : Reg := rg 11
def RRB : Reg := rg 12
def RRC : Reg := rg 13
def R4Lg : Reg := rg 14
def Globals (n : ℕ) (s : St NR) : Prop :=
  s.reg RN = n ∧ s.reg RN2 = gN2 n ∧ s.reg RS = gS n ∧ s.reg RLg = gLg n ∧ s.reg RB = gB n ∧
  s.reg RBS = gBS n ∧ s.reg RK = gK n ∧ s.reg Rs = gs n ∧ s.reg REB = gEB n ∧ s.reg RY = gY n ∧
  s.reg RRA = gRA n ∧ s.reg RRB = gRB n ∧ s.reg RRC = gRC n ∧ s.reg R4Lg = 4 * gLg n
def IsGlobalReg (q : Reg) : Prop := q.val < 64
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
open CatalyticMatching.General
def GeelenLocalOpt : Prop :=
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)) (a : Fin n → Fin n → ℚ) (Y : ℕ), n ≤ Y →
    (∀ i j : Fin n, i < j → G.Adj i j → ∀ y : ℕ, 1 ≤ y → y ≤ Y →
      ¬ Improves (tmat G a) (tmat G (upd a i j (y : ℚ)))) →
    (tmat G a).rank = 2 * matchingNumber G
def RankLeTwoNu : Prop :=
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)) (a : Fin n → Fin n → ℚ),
    (tmat G a).rank ≤ 2 * matchingNumber G
def RankJump : Prop :=
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)) (a : Fin n → Fin n → ℚ) (i j : Fin n), i < j → G.Adj i j →
    ∀ y : ℚ, (tmat G a).rank < (tmat G (upd a i j y)).rank →
    ∀ y' : ℚ, y' ≠ a i j → (tmat G (upd a i j y')).rank = (tmat G a).rank + 2
def DefiPersist : Prop :=
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)) (a : Fin n → Fin n → ℚ) (i j : Fin n), i < j → G.Adj i j →
    ∀ (y : ℚ) (u : Fin n), (tmat G (upd a i j y)).rank = (tmat G a).rank →
    u ∈ defi (tmat G (upd a i j y)) → u ∉ defi (tmat G a) →
    ∀ y' : ℚ, y' ≠ a i j → u ∈ defi (tmat G (upd a i j y'))
def ImprovesPotential : Prop :=
  ∀ {n : ℕ} (A A' : Matrix (Fin n) (Fin n) ℚ), Improves A A' →
    (n + 1) * A.rank + (defi A).card < (n + 1) * A'.rank + (defi A').card
def Phase2Dichotomy : Prop :=
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)) (a : Fin n → Fin n → ℚ) (W : Fin n → Fin n → ℕ),
    (∀ i j : Fin n, i < j → G.Adj i j → a i j ≠ 0) →
    (tmat G a).rank = n →
    (∀ i j : Fin n, i < j → G.Adj i j → ¬ thr G a W i j) →
    IsPMPairs G (fun i j => i < j ∧ inM G a W i j)
def TdegViaEval : Prop :=
  ∀ (P : Polynomial ℤ) (s : ℕ), 2 ≤ s → (∀ j, |P.coeff j| < 2 ^ (s - 1)) →
    (P.eval (2 ^ s) = 0 ↔ P = 0) ∧
    (P ≠ 0 → padicValInt 2 (P.eval (2 ^ s)) / s = P.natTrailingDegree) ∧
    |P.eval (2 ^ s)| < 2 ^ (s * (P.natDegree + 1))
def RankViaCharpolyRev : Prop :=
  ∀ {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ),
    (B.map (Int.cast : ℤ → ℚ)).rank = (B.transpose * B).charpolyRev.natDegree
def CharpolyRevBound : Prop :=
  ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (m : ℕ), (∀ i j, |M i j| ≤ m) →
    ∀ k, |M.charpolyRev.coeff k| ≤ ((n * m + 1 : ℕ) : ℤ) ^ n
def DetPolyBound : Prop :=
  ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) (Polynomial ℤ)) (m : ℕ),
    (∀ i j, ∑ k ∈ (A i j).support, |(A i j).coeff k| ≤ m) →
    ∀ k, |A.det.coeff k| ≤ ((n * m + 1 : ℕ) : ℤ) ^ n
def TwoNuLe : Prop := ∀ {n : ℕ} (G : SimpleGraph (Fin n)), 2 * matchingNumber G ≤ n
def DummyHasPM : Prop :=
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)), ∃ S, IsPMPairs (dummyG G (n - 2 * matchingNumber G)) S
def DummyRestrict : Prop :=
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)) (S : Fin (n + (n - 2 * matchingNumber G)) →
      Fin (n + (n - 2 * matchingNumber G)) → Prop),
    IsPMPairs (dummyG G (n - 2 * matchingNumber G)) S →
    ∃ M : Finset G.edgeSet, IsMatching M ∧ M.card = matchingNumber G ∧
      ∀ i j : Fin n, i < j → ((∃ e ∈ M, (e : Sym2 (Fin n)) = s(i, j)) ↔
        S ⟨i.val, by omega⟩ ⟨j.val, by omega⟩)
def SelfRedCorrect : Prop :=
  ∀ {m : ℕ} (G : SimpleGraph (Fin m)), (∃ S, IsPMPairs G S) →
    IsPMPairs G (fun p q => p < q ∧ (srRun G).Adj p q)
def TwoNuEqIffPM : Prop :=
  ∀ {m : ℕ} (H : SimpleGraph (Fin m)), 2 * matchingNumber H = m ↔ ∃ S, IsPMPairs H S
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
open CatalyticMatching.General
def RDim : Reg := rg 16  
def RDd : Reg := rg 17   
def RSb : Reg := rg 18   
def RSt : Reg := rg 19   
def RSw : Reg := rg 20   
def RSp : Reg := rg 21   
def RPe : Reg := rg 22   
def RPi : Reg := rg 23   
def RPy : Reg := rg 24   
def RZf : Reg := rg 25   
def RZu : Reg := rg 26   
def RMf : Reg := rg 27   
def RMb : Reg := rg 28   
def RMst : Reg := rg 29  
def RWb : Reg := rg 30   
def RWst : Reg := rg 31  
def RWw : Reg := rg 32   
def RMd : Reg := rg 33   
def RMi : Reg := rg 34
def RMj : Reg := rg 35
structure OPar where
  N : ℕ
  d : ℕ
  sb : ℕ
  st : ℕ
  sw : ℕ
  sp : ℕ
  pe : ℕ
  pi : ℕ
  py : ℕ
  zf : ℕ
  zu : ℕ
  mf : ℕ
  mb : ℕ
  mst : ℕ
  wb : ℕ
  wst : ℕ
  ww : ℕ
  md : ℕ
  mi : ℕ
  mj : ℕ
def opar (s : St NR) : OPar :=
  ⟨s.reg RDim, s.reg RDd, s.reg RSb, s.reg RSt, s.reg RSw, s.reg RSp, s.reg RPe, s.reg RPi,
   s.reg RPy, s.reg RZf, s.reg RZu, s.reg RMf, s.reg RMb, s.reg RMst, s.reg RWb, s.reg RWst,
   s.reg RWw, s.reg RMd, s.reg RMi, s.reg RMj⟩
def adjX (x : List Bool) (n d i j : ℕ) : Bool :=
  if i < n ∧ j < n then inBit x (n + 2 + i * n + j)
  else decide ((i < n ∧ n ≤ j ∧ j < n + d) ∨ (n ≤ i ∧ i < n + d ∧ j < n))
def srcV (cat : List Bool) (sb st sw sp e : ℕ) : ℕ := bitsVal cat (sb + e * st) sw + sp
def keepM (cat : List Bool) (n2 : ℕ) (P : OPar) (i j : ℕ) : Bool :=
  decide (P.mf = 0) || cat.getD (P.mb + (min i j * n2 + max i j) * P.mst) false
def adjM (x cat : List Bool) (n n2 : ℕ) (P : OPar) (i j : ℕ) : Bool :=
  adjX x n P.d i j && keepM cat n2 P i j
def aV (cat : List Bool) (n2 : ℕ) (P : OPar) (i j : ℕ) : ℕ :=
  if P.pe ≠ 0 ∧ i * n2 + j = P.pi then P.py else srcV cat P.sb P.st P.sw P.sp (i * n2 + j)
def tutteZ (x cat : List Bool) (n n2 : ℕ) (P : OPar) (i j : ℕ) : ℤ :=
  if P.zf ≠ 0 ∧ (i = P.zu ∨ j = P.zu) then 0
  else if adjM x cat n n2 P i j then (if i < j then (aV cat n2 P i j : ℤ) else -(aV cat n2 P j i : ℤ))
  else 0
def M1 (x cat : List Bool) (n : ℕ) (P : OPar) : Matrix (Fin P.N) (Fin P.N) ℚ :=
  (matOf P.N (tutteZ x cat n (gN2 n) P)).map (Int.cast : ℤ → ℚ)
def wV (cat : List Bool) (n2 : ℕ) (P : OPar) (i j : ℕ) : ℕ := bitsVal cat (P.wb + (i * n2 + j) * P.wst) P.ww
def wZ0 (x cat : List Bool) (n n2 σ : ℕ) (P : OPar) (i j : ℕ) : ℤ :=
  if adjM x cat n n2 P i j then
    (if i < j then (aV cat n2 P i j : ℤ) * 2 ^ (σ * wV cat n2 P i j)
     else -((aV cat n2 P j i : ℤ) * 2 ^ (σ * wV cat n2 P j i)))
  else 0
def wZ (x cat : List Bool) (n n2 σ : ℕ) (P : OPar) (i j : ℕ) : ℤ :=
  if P.md = 1 ∧ ((i = P.mi ∧ j = P.mj) ∨ (i = P.mj ∧ j = P.mi)) then 0
  else if P.md = 2 ∧ (i = P.mi ∨ i = P.mj ∨ j = P.mi ∨ j = P.mj) then (if i = j then 1 else 0)
  else wZ0 x cat n n2 σ P i j
def WideOK (n C w : ℕ) : Prop := (2 ^ gB n + C + gK n + 16) ^ 8 < 2 ^ w
def pc (n L C w k : ℕ) : ℕ := (2 ^ gB n + L + C + gK n + w + 16) ^ k
def StdPre (x : List Bool) (w n : ℕ) (s : St NR) : Prop :=
  1 ≤ n ∧ x.length = n + 1 + n * n ∧ Globals n s ∧ RegOK w s ∧ HeadsOK x s ∧
  gU n ≤ s.cat.length ∧ WideOK n s.cat.length w
def OInv (n : ℕ) (s0 s : St NR) : Prop :=
  (∀ q : Reg, q.val < 64 → s.reg q = s0.reg q) ∧ s.cat.length = s0.cat.length ∧
  ∀ i, i < gEB n → s.cat.getD i false = s0.cat.getD i false
def OParOK (n w : ℕ) (P : OPar) : Prop :=
  P.N = n + P.d ∧ P.d ≤ n ∧ P.sw < w ∧ P.sp ≤ 1 ∧ P.pe ≤ 1 ∧ P.zf ≤ 1 ∧ P.mf ≤ 1 ∧
  (∀ e, e < gS n → P.sb + e * P.st + P.sw ≤ gEB n) ∧
  (P.mf ≠ 0 → ∀ e, e < gS n → P.mb + e * P.mst < gEB n) ∧
  2 ^ P.sw ≤ 2 ^ gB n ∧ P.py ≤ 2 ^ gB n
def OPar2OK (n w : ℕ) (P : OPar) : Prop :=
  OParOK n w P ∧ P.mf = 0 ∧ P.pe = 0 ∧ P.ww ≤ gB n ∧ P.md ≤ 2 ∧
  (∀ e, e < gS n → P.wb + e * P.wst + P.ww ≤ gEB n)
def EntOKZ (x : List Bool) (w : ℕ) (ent : EntCode) (oscr : ℕ) (Pinv : St NR → Prop) (d : ℕ)
    (M : ℕ → ℕ → ℤ) (Bo : ℕ) : Prop :=
  ∀ (ei ej osg omag osh : Reg) (ob : ℕ) (s : St NR), ob + oscr ≤ NR →
    64 ≤ ob →
    (∀ s₁ s₂ : St NR, Pinv s₁ → (∀ q, ¬ Scr ob oscr q → s₂.reg q = s₁.reg q) →
      s₂.cat = s₁.cat → s₂.out = s₁.out → Pinv s₂) →
    (∀ q ∈ [ei, ej, osg, omag, osh], ¬ Scr ob oscr q) → [ei, ej, osg, omag, osh].Nodup →
    Pinv s → RegOK w s → HeadsOK x s → s.reg ei < d → s.reg ej < d →
    Terminates x w (ent ei ej osg omag osh ob) s
      (fun s' => entVal (s'.reg osg) (s'.reg omag) (s'.reg osh) = M (s.reg ei) (s.reg ej) ∧
        s'.reg osh = 0 ∧
        Frame (fun q => q = osg ∨ q = omag ∨ q = osh ∨ Scr ob oscr q) s s' ∧
        RegOK w s' ∧ HeadsOK x s' ∧ 2 * s'.reg omag < 2 ^ w)
      Bo
def entCost (L C w : ℕ) : ℕ := 1000 * (L + C + w + 10)
abbrev oScr : ℕ := 24
structure OracleOK (ent1 ent2 : EntCode) : Prop where
  ent1 : ∀ (x : List Bool) (w n : ℕ) (s0 : St NR), StdPre x w n s0 → OParOK n w (opar s0) →
    EntOKZ x w ent1 oScr (OInv n s0) (opar s0).N (tutteZ x s0.cat n (gN2 n) (opar s0))
      (entCost x.length s0.cat.length w)
  ent2 : ∀ (x : List Bool) (w n : ℕ) (s0 : St NR), StdPre x w n s0 → OPar2OK n w (opar s0) →
    EntOK x w ent2 oScr (OInv n s0) (opar s0).N (wZ x s0.cat n (gN2 n) (gs n) (opar s0))
      (entCost x.length s0.cat.length w)
def kG {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ) (keep : ℕ → ℕ → Bool) : SimpleGraph (Fin (n + d)) where
  Adj p q := dummyAdj G d p q ∧ keep (min p.val q.val) (max p.val q.val) = true
  symm := ⟨fun p q h => ⟨dummyAdj_symm G d p q h.1, by rw [min_comm, max_comm]; exact h.2⟩⟩
  loopless := ⟨fun p h => dummyAdj_irrefl G d p h.1⟩
def Bridge1 : Prop :=
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)) (x cat : List Bool) (P : OPar) (hN : P.N = n + P.d),
    x = graphBits G → P.pe ≤ 1 →
    (hN ▸ M1 x cat n P : Matrix (Fin (n + P.d)) (Fin (n + P.d)) ℚ) =
      (fun A => if h : P.zf ≠ 0 ∧ P.zu < n + P.d then zrc A ⟨P.zu, h.2⟩ else A)
        (tmat (kG G P.d (keepM cat (gN2 n) P)) (fun i j => (aV cat (gN2 n) P i.val j.val : ℚ)))
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
open CatalyticMatching.General
def PStable (Pinv : St NR → Prop) (tb tot eb sz : ℕ) (outs : List Reg) : Prop :=
  ∀ s s' : St NR, Pinv s → (∀ q, q ∉ outs → ¬ Scr tb tot q → s'.reg q = s.reg q) →
    s'.cat.length = s.cat.length → s'.out = s.out →
    (∀ i, (i < eb ∨ eb + sz ≤ i) → s'.cat.getD i false = s.cat.getD i false) → Pinv s'
abbrev rkScr : ℕ := 192
def rkCost (N K m : ℕ) : ℕ := 1000 * (N + 2) * (K + 2) * engCost N K (200 * (N + 2) * m)
noncomputable def detVal (K : ℕ) (D : ℤ) : ℕ := if D = 0 then K else padicValInt 2 D
structure RankOps where
  rank : EntCode → ℕ → Reg → ℕ → Prog NR
  vdet : EntCode → ℕ → Reg → ℕ → Prog NR
def RkPre (E : EngOps) (x : List Bool) (w : ℕ) (Pinv : St NR → Prop) (oscr tb : ℕ) (out : Reg)
    (s : St NR) : Prop :=
  64 ≤ tb ∧ tb + rkScr + oscr ≤ NR ∧ ¬ Scr tb (rkScr + oscr) out ∧ 64 ≤ out.val ∧
  PStable Pinv tb (rkScr + oscr) (s.reg REB) (E.size (s.reg RDim) (s.reg RK)) [out] ∧
  Pinv s ∧ RegOK w s ∧ HeadsOK x s ∧ 1 ≤ s.reg RK ∧
  s.reg REB + E.size (s.reg RDim) (s.reg RK) ≤ s.cat.length ∧
  s.cat.length < 2 ^ w ∧ (s.reg RDim + 2) ^ 3 < 2 ^ w
def RkPost (x : List Bool) (w tb tot : ℕ) (out : Reg) (s s' : St NR) : Prop :=
  (∀ q, q ≠ out → ¬ Scr tb tot q → s'.reg q = s.reg q) ∧ s'.cat = s.cat ∧ s'.out = s.out ∧
  RegOK w s' ∧ HeadsOK x s'
structure RankOK (E : EngOps) (R : RankOps) : Prop where
  rank : CharpolyRevBound → RankViaCharpolyRev →
    ∀ (x : List Bool) (w : ℕ) (ent : EntCode) (oscr : ℕ) (Pinv : St NR → Prop)
      (M : ℕ → ℕ → ℤ) (mB Bo : ℕ) (out : Reg) (tb : ℕ) (s : St NR),
    RkPre E x w Pinv oscr tb out s →
    EntOKZ x w ent oscr Pinv (s.reg RDim) M Bo →
    (∀ i j, i < s.reg RDim → j < s.reg RDim → |M i j| ≤ mB) →
    4 * (s.reg RDim + 1) * (mB + 1) ^ 2 < 2 ^ w →
    (s.reg RDim * (s.reg RDim * mB ^ 2) + 1) ^ s.reg RDim < 2 ^ s.reg RK →
    Terminates x w (R.rank ent oscr out tb) s
      (fun s' => s'.reg out = ((matOf (s.reg RDim) M).map (Int.cast : ℤ → ℚ)).rank ∧
        RkPost x w tb (rkScr + oscr) out s s')
      (rkCost (s.reg RDim) (s.reg RK) (s.cat.length + w + Bo + 2))
  vdet : ∀ (x : List Bool) (w : ℕ) (ent : EntCode) (oscr : ℕ) (Pinv : St NR → Prop)
      (M : ℕ → ℕ → ℤ) (Bo : ℕ) (out : Reg) (tb : ℕ) (s : St NR),
    RkPre E x w Pinv oscr tb out s →
    EntOK x w ent oscr Pinv (s.reg RDim) M Bo →
    |(matOf (s.reg RDim) M).det| < 2 ^ s.reg RK →
    Terminates x w (R.vdet ent oscr out tb) s
      (fun s' => s'.reg out = detVal (s.reg RK) (matOf (s.reg RDim) M).det ∧
        RkPost x w tb (rkScr + oscr) out s s')
      (rkCost (s.reg RDim) (s.reg RK) (s.cat.length + w + Bo + 2))
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
open CatalyticMatching.General
def OPar.pert (P : OPar) (e y : ℕ) : OPar := { P with pe := 1, pi := e, py := y }
def ValidPos (x cat : List Bool) (n : ℕ) (P : OPar) (e : ℕ) : Prop :=
  ∃ i j, i < j ∧ j < P.N ∧ e = i * gN2 n + j ∧ adjM x cat n (gN2 n) P i j = true
def NoImp (x cat : List Bool) (n : ℕ) (P : OPar) : Prop :=
  ∀ e y, ValidPos x cat n P e → 1 ≤ y → y ≤ gY n → ¬ Improves (M1 x cat n P) (M1 x cat n (P.pert e y))
def ImpOut (x cat : List Bool) (n : ℕ) (P : OPar) (f e y k u : ℕ) : Prop :=
  (f = 0 ∧ NoImp x cat n P) ∨
  (f = 1 ∧ ValidPos x cat n P e ∧ 1 ≤ y ∧ y ≤ gY n ∧
    Improves (M1 x cat n P) (M1 x cat n (P.pert e y)) ∧
    ((k = 0 ∧ (M1 x cat n P).rank < (M1 x cat n (P.pert e y)).rank) ∨
     (k = 1 ∧ (M1 x cat n P).rank = (M1 x cat n (P.pert e y)).rank ∧
       ∃ h : u < P.N, ⟨u, h⟩ ∈ defi (M1 x cat n (P.pert e y)) ∧ ⟨u, h⟩ ∉ defi (M1 x cat n P))))
abbrev impScr : ℕ := 64
structure ImpOps where
  findImp : Reg → Reg → Reg → Reg → Reg → ℕ → Prog NR
  gls : Reg → ℕ → Prog NR
abbrev impTot : ℕ := impScr + rkScr + oScr
def SrcDisjoint (n : ℕ) (P : OPar) : Prop :=
  P.sw ≤ P.st ∧
  (P.mf ≠ 0 → ∀ e e', e < gS n → e' < gS n → ¬ (P.sb + e * P.st ≤ P.mb + e' * P.mst ∧
     P.mb + e' * P.mst < P.sb + e * P.st + P.sw))
def OnlySrc (n : ℕ) (P : OPar) (c c' : List Bool) : Prop :=
  c'.length = c.length ∧ ∀ i, (∀ e, e < gS n → ¬ (P.sb + e * P.st ≤ i ∧ i < P.sb + e * P.st + P.sw)) →
    c'.getD i false = c.getD i false
structure ImpOK (E : EngOps) (I : ImpOps) : Prop where
  findImp : ∀ (x : List Bool) (w n : ℕ) (rf re ry rk ru : Reg) (tb : ℕ) (s : St NR),
    StdPre x w n s → OParOK n w (opar s) → (opar s).pe = 0 → (opar s).zf = 0 →
    64 ≤ tb → tb + impTot ≤ NR → [rf, re, ry, rk, ru].Nodup →
    (∀ q ∈ [rf, re, ry, rk, ru], 64 ≤ q.val ∧ ¬ Scr tb impTot q) →
    Terminates x w (I.findImp rf re ry rk ru tb) s
      (fun s' => ImpOut x s.cat n (opar s) (s'.reg rf) (s'.reg re) (s'.reg ry) (s'.reg rk) (s'.reg ru) ∧
        (∀ q, q ∉ [rf, re, ry, rk, ru] → ¬ Scr tb impTot q → s'.reg q = s.reg q) ∧
        s'.cat = s.cat ∧ s'.out = s.out ∧ RegOK w s' ∧ HeadsOK x s')
      (pc n x.length s.cat.length w 26)
  gls : ∀ (x : List Bool) (w n : ℕ) (G : SimpleGraph (Fin n)) (out : Reg) (tb : ℕ) (s : St NR),
    x = graphBits G → StdPre x w n s → OParOK n w (opar s) → (opar s).pe = 0 → (opar s).zf = 0 →
    (opar s).sp = 0 → gLg n ≤ (opar s).sw → SrcDisjoint n (opar s) →
    64 ≤ tb → tb + impTot ≤ NR → 64 ≤ out.val → ¬ Scr tb impTot out →
    Terminates x w (I.gls out tb) s
      (fun s' => OnlySrc n (opar s) s.cat s'.cat ∧
        (∀ i j, i < (opar s).N → j < (opar s).N →
          1 ≤ aV s'.cat (gN2 n) (opar s) i j ∧ aV s'.cat (gN2 n) (opar s) i j ≤ gY n) ∧
        NoImp x s'.cat n (opar s) ∧
        s'.reg out = 2 * matchingNumber (kG G (opar s).d (keepM s.cat (gN2 n) (opar s))) ∧
        (M1 x s'.cat n (opar s)).rank = 2 * matchingNumber (kG G (opar s).d (keepM s.cat (gN2 n) (opar s))) ∧
        (∀ q, q ≠ out → ¬ Scr tb impTot q → s'.reg q = s.reg q) ∧
        s'.out = s.out ∧ RegOK w s' ∧ HeadsOK x s')
      (pc n x.length s.cat.length w 32)
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
open CatalyticMatching.General
def P1Rank : Reg := rg 36   
def P1Sb : Reg := rg 37     
def P1St : Reg := rg 38
def P1Sw : Reg := rg 39
def P1Sp : Reg := rg 40
def P1Base : Reg := rg 41   
def ParamReg (q : Reg) : Prop := 16 ≤ q.val ∧ q.val < 36
def P1Reg (q : Reg) : Prop := 36 ≤ q.val ∧ q.val < 48
abbrev p1Scr : ℕ := 64
abbrev p1Tot : ℕ := p1Scr + impTot
def p1Size (n : ℕ) : ℕ := gS n * gBS n
def p1Src (s : St NR) (P : OPar) : OPar :=
  { P with sb := s.reg P1Sb, st := s.reg P1St, sw := s.reg P1Sw, sp := s.reg P1Sp }
def P1Post {n : ℕ} (G : SimpleGraph (Fin n)) (x : List Bool) (w d b0 tb : ℕ) (s0 s1 : St NR) : Prop :=
  let P := p1Src s1 { opar s0 with pe := 0, zf := 0, mf := 0 }
  s1.reg P1Rank = 2 * matchingNumber (dummyG G d) ∧
  (M1 x s1.cat n P).rank = 2 * matchingNumber (dummyG G d) ∧
  P.sw ≤ gB n ∧ P.sp ≤ 1 ∧
  (∀ e, e < gS n → b0 ≤ P.sb + e * P.st ∧ P.sb + e * P.st + P.sw ≤ b0 + p1Size n) ∧
  (∀ i j, i < n + d → j < n + d → 1 ≤ aV s1.cat (gN2 n) P i j ∧ aV s1.cat (gN2 n) P i j ≤ 2 ^ gB n) ∧
  s1.cat.length = s0.cat.length ∧
  (∀ i, (i < b0 ∨ b0 + p1Size n ≤ i) → s1.cat.getD i false = s0.cat.getD i false) ∧
  (∀ q, ¬ ParamReg q → ¬ P1Reg q → ¬ Scr tb p1Tot q → s1.reg q = s0.reg q) ∧
  s1.reg P1Base = b0 ∧ s1.out = s0.out ∧ RegOK w s1 ∧ HeadsOK x s1
def P1RestPost (x : List Bool) (w b0 tb : ℕ) (n : ℕ) (s0 s2 s3 : St NR) : Prop :=
  s3.cat.length = s2.cat.length ∧
  (∀ i, s3.cat.getD i false =
    if b0 ≤ i ∧ i < b0 + p1Size n then s0.cat.getD i false else s2.cat.getD i false) ∧
  (∀ q, ¬ ParamReg q → ¬ P1Reg q → ¬ Scr tb p1Tot q → s3.reg q = s2.reg q) ∧
  s3.out = s2.out ∧ RegOK w s3 ∧ HeadsOK x s3
structure P1Ops where
  fwd : ℕ → Prog NR
  restore : ℕ → Prog NR
structure P1OK (P1 : P1Ops) : Prop where
  ok : ∀ (x : List Bool) (w n : ℕ) (G : SimpleGraph (Fin n)) (d b0 tb : ℕ) (s0 : St NR),
    x = graphBits G → StdPre x w n s0 → s0.reg RDd = d → s0.reg RDim = n + d → d ≤ n →
    s0.reg P1Base = b0 → b0 + p1Size n ≤ gEB n → 64 ≤ tb → tb + p1Tot ≤ NR →
    Terminates x w (P1.fwd tb) s0
      (fun s1 => P1Post G x w d b0 tb s0 s1 ∧
        ∀ s2 : St NR, StdPre x w n s2 → (∀ q, P1Reg q → s2.reg q = s1.reg q) →
          s2.cat.length = s1.cat.length →
          (∀ i, b0 ≤ i → i < b0 + p1Size n → s2.cat.getD i false = s1.cat.getD i false) →
          Terminates x w (P1.restore tb) s2 (P1RestPost x w b0 tb n s0 s2)
            (pc n x.length s0.cat.length w 40))
      (pc n x.length s0.cat.length w 40)
abbrev p2Scr : ℕ := 64
abbrev p2Tot : ℕ := p2Scr + impTot
noncomputable def p2Bits (n d : ℕ) (S : Fin (n + d) → Fin (n + d) → Prop) : List Bool := by
  classical
  exact (vertexPairs n).map (fun ij =>
    decide (S (ij.1.castLE (Nat.le_add_right n d)) (ij.2.castLE (Nat.le_add_right n d)) ∨
      S (ij.2.castLE (Nat.le_add_right n d)) (ij.1.castLE (Nat.le_add_right n d))))
structure P2Ops where
  run : ℕ → Prog NR
structure P2OK (P2 : P2Ops) : Prop where
  ok : ∀ (x : List Bool) (w n : ℕ) (G : SimpleGraph (Fin n)) (d tb : ℕ) (s : St NR),
    x = graphBits G → StdPre x w n s → d = n - 2 * matchingNumber G →
    s.reg RDd = d → s.reg RDim = n + d →
    (opar s).pe = 0 → (opar s).zf = 0 → (opar s).mf = 0 →
    (opar s).sw ≤ gB n → (opar s).sp ≤ 1 →
    (∀ e, e < gS n → (opar s).sb + e * (opar s).st + (opar s).sw ≤ gRC n) →
    (∀ i j, i < n + d → j < n + d →
      1 ≤ aV s.cat (gN2 n) (opar s) i j ∧ aV s.cat (gN2 n) (opar s) i j ≤ 2 ^ gB n) →
    (M1 x s.cat n (opar s)).rank = n + d →
    64 ≤ tb → tb + p2Tot ≤ NR →
    Terminates x w (P2.run tb) s
      (fun s' => (∃ S, IsPMPairs (dummyG G d) S ∧ s'.out = s.out ++ p2Bits n d S) ∧
        s'.cat = s.cat ∧ (∀ q, ¬ ParamReg q → ¬ Scr tb p2Tot q → s'.reg q = s.reg q) ∧
        RegOK w s' ∧ HeadsOK x s')
      (pc n x.length s.cat.length w 50)
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
open CatalyticMatching.General
def CompileCorrect : Prop :=
  ∀ (R c : ℕ), 1 ≤ R → 1 ≤ c → ∀ (P : Prog R),
  ∃ (M : Machine) (A B : ℕ), ∀ (x τ : List Bool) (s' : St R) (t : ℕ),
    Exec x (c * logBudget x.length) P (initSt x τ) s' t →
    ∃ t', t' ≤ A * (logBudget x.length + 1) * (t + x.length + 2) ∧
      (∃ cfg, M.run x τ t' = some cfg ∧ cfg.state = none ∧
        cfg.catalyst = s'.cat ∧ cfg.output = s'.out) ∧
      M.workBound x τ t' (B * logBudget x.length)
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
open CatalyticMatching.General
def AlgorithmExists : Prop :=
  ∃ (P : Prog 512) (c Ct k : ℕ) (p : Polynomial ℕ), 1 ≤ c ∧
    ∀ x, graphDomain x → ∀ τ : List Bool, τ.length = p.eval x.length →
      ∃ (s' : St 512) (t : ℕ), Exec x (c * logBudget x.length) P (initSt x τ) s' t ∧
        s'.cat = τ ∧ maximumMatchingRelation x s'.out ∧ t ≤ Ct * (x.length + 2) ^ k
theorem main_of (hC : CompileCorrect) (hA : AlgorithmExists) :
    InCLP graphDomain maximumMatchingRelation := by
  obtain ⟨P, c, Ct, k, p, hc, hP⟩ := hA
  obtain ⟨M, A, B, hM⟩ := hC 512 c (by norm_num) hc P
  refine ⟨M, 2 * A * (Ct + 1) + B + 1, k + 2, p, by omega, ?_⟩
  intro x hx τ hτ
  obtain ⟨s', t, hE, hcat, hR, ht⟩ := hP x hx τ hτ
  obtain ⟨t', ht', ⟨cfg, hrun, hst, hcc, hco⟩, hwb⟩ := hM x τ s' t hE
  have hlog : logBudget x.length + 1 ≤ 2 * (x.length + 2) := by
    unfold logBudget
    have h3 : Nat.log 2 (x.length + 2) < x.length + 2 := Nat.log_lt_self 2 (by omega)
    omega
  refine ⟨t', ?_, cfg, hrun, hst, hcc ▸ hcat ▸ rfl, hco ▸ hR, ?_⟩
  · set y := x.length + 2 with hy
    have hy1 : 1 ≤ y := by omega
    have hyk : 1 ≤ y ^ k := Nat.one_le_pow _ _ hy1
    have h1 : t + x.length + 2 ≤ (Ct + y) * y ^ k := by
      have : y ≤ y * y ^ k := Nat.le_mul_of_pos_right _ hyk
      nlinarith
    have h2 : A * (logBudget x.length + 1) * (t + x.length + 2) ≤ A * (2 * y) * ((Ct + y) * y ^ k) := by
      apply Nat.mul_le_mul (Nat.mul_le_mul_left _ hlog) h1
    have h3 : A * (2 * y) * ((Ct + y) * y ^ k) ≤ 2 * A * (Ct + 1) * y ^ (k + 2) := by
      have : (Ct + y) ≤ (Ct + 1) * y := by nlinarith
      calc A * (2 * y) * ((Ct + y) * y ^ k) = 2 * A * (Ct + y) * (y * y ^ k) := by ring
        _ ≤ 2 * A * ((Ct + 1) * y) * (y * y ^ k) := by gcongr
        _ = 2 * A * (Ct + 1) * y ^ (k + 2) := by ring
    have h4 : 2 * A * (Ct + 1) * y ^ (k + 2) ≤ (2 * A * (Ct + 1) + B + 1) * y ^ (k + 2) := by
      gcongr; omega
    omega
  · intro s hs c' hc'
    have := hwb s hs c' hc'
    calc c'.workHead < B * logBudget x.length := this
      _ ≤ (2 * A * (Ct + 1) + B + 1) * logBudget x.length := by gcongr; omega
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
theorem bitsVal_zero (cat : List Bool) (a : ℕ) : bitsVal cat a 0 = 0 := by simp [bitsVal]
theorem bitsVal_succ (cat : List Bool) (a n : ℕ) :
    bitsVal cat a (n + 1) = (if cat.getD a false then 1 else 0) + 2 * bitsVal cat (a + 1) n := by
  unfold bitsVal
  rw [Finset.sum_range_succ', Finset.mul_sum, add_comm]
  congr 1
  all_goals try simp
  apply Finset.sum_congr rfl
  intro i _
  rw [show a + (i + 1) = a + 1 + i by ring, pow_succ]
  split_ifs <;> ring
theorem bitsVal_lt (cat : List Bool) : ∀ (n a : ℕ), bitsVal cat a n < 2 ^ n := by
  intro n
  induction n with
  | zero => intro a; simp [bitsVal]
  | succ n ih =>
    intro a
    rw [bitsVal_succ, pow_succ]
    have := ih (a + 1)
    split_ifs <;> omega
theorem bitsSet_length (cat : List Bool) (a len v : ℕ) : (bitsSet cat a len v).length = cat.length := by
  simp [bitsSet]
theorem bitsSet_zero (cat : List Bool) (a v : ℕ) : bitsSet cat a 0 v = cat := by
  apply List.ext_getElem (bitsSet_length _ _ _ _)
  intro j h1 h2
  simp [bitsSet]
theorem bitsSet_succ (cat : List Bool) (a i v : ℕ) :
    (bitsSet cat a i v).set (a + i) (v.testBit i) = bitsSet cat a (i + 1) v := by
  apply List.ext_getElem (by simp [bitsSet_length])
  intro j h1 h2
  simp only [List.getElem_set, bitsSet, List.getElem_mapIdx]
  by_cases hj : a + i = j
  · subst hj; simp
  · rw [if_neg hj]
    by_cases hr : a ≤ j ∧ j < a + i
    · rw [if_pos hr, if_pos (by omega)]
    · rw [if_neg hr, if_neg (by omega)]
theorem testBit_eq_odd (v i : ℕ) : v.testBit i = decide (v / 2 ^ i % 2 = 1) :=
  Nat.testBit_eq_decide_div_mod_eq
theorem getD_eq_true_iff (l : List Bool) (j : ℕ) :
    l.getD j false = true ↔ l[j]? = some true := by
  rw [List.getD_eq_getElem?_getD]
  cases l[j]? with
  | none => simp
  | some b => simp
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
def pfaff {R : Type*} [CommRing R] : (n : ℕ) → Matrix (Fin n) (Fin n) R → R
  | 0, _ => 1
  | 1, _ => 0
  | n + 2, A => ∑ j : Fin (n + 1), (-1 : R) ^ (j : ℕ) * A 0 j.succ *
      pfaff n (A.submatrix (fun k => (j.succAbove k).succ) (fun k => (j.succAbove k).succ))
def pfS {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (X : Finset (Fin n)) : R :=
  pfaff X.card (A.submatrix (fun k => X.orderEmbOfFin rfl k) (fun k => X.orderEmbOfFin rfl k))
def IsAlt {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) : Prop :=
  (∀ i, A i i = 0) ∧ ∀ i j, A j i = -A i j
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
structure PfFacts : Prop where
  det_eq_sq : ∀ {R : Type} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R), IsAlt A →
    A.det = pfaff n A ^ 2
  map : ∀ {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {n : ℕ} (A : Matrix (Fin n) (Fin n) R),
    pfaff n (A.map f) = f (pfaff n A)
  expand : ∀ {n : ℕ} (X : Finset (Fin n)) (x : Fin n), x ∈ X →
    ∃ ε : Fin n → ℤ, (∀ y, ε y = 1 ∨ ε y = -1) ∧
      ∀ {R : Type} [CommRing R] (A : Matrix (Fin n) (Fin n) R), IsAlt A →
        pfS A X = ∑ y ∈ X.erase x, (ε y : R) * A x y * pfS A ((X.erase x).erase y)
  empty : ∀ {R : Type} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R), pfS A ∅ = 1
  univ : ∀ {R : Type} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R),
    pfS A Finset.univ = pfaff n A
end CatalyticMatching.Impl
end


