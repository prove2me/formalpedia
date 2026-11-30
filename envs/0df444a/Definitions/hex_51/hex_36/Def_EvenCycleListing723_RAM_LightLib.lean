-- Prove2me | Definitions.hex_51.hex_36.Def_EvenCycleListing723_RAM_LightLib
-- name    : EvenCycleListing723_RAM_LightLib
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T07:20:38.025629+00:00
-- url     : https://prove2.me/theorems/5136da69-7acb-4075-b98c-1016efce0194
-- title:
--   Hoare-style rules and safe expressions for the light language
-- statement:
--   Rules for the predicate $\mathrm{Ends}$ (a statement terminates within a step bound in a state satisfying a postcondition): skip, assignment, store, sequencing, branching, loops and calls; and a syntactic criterion (degree and coefficient of an expression) guaranteeing that every intermediate value of an expression fits in a word.
--
--   **Formalization Note** Supporting module of the formal proof of `EvenCycleListing723.Main.ram_listing`.
-- source:
--   Neha Pant and Virginia Vassilevska Williams, Listing Even Cycles Even Faster, STOC 2027 submission #723, pp.4-8 (Section 3, Lemma 3.1, proof of Theorem 1.1), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/723.pdf; color coding: Alon-Yuster-Zwick JACM 1995

import Definitions.hex_d2.hex_9b.Def_Submission_ThreeSumApsp_Lang_Logic

set_option autoImplicit false

namespace ECL
open Light

section rules
variable {lim : Limits} {P : Program} {d : ℕ}

theorem Ends.mono' {s : Stmt} {σ : State} {T T' : ℕ} {Q Q' : State → Prop}
    (h : Ends lim P d s σ T Q) (hT : T ≤ T') (hQ : ∀ σ', Q σ' → Q' σ') : Ends lim P d s σ T' Q' := by
  obtain ⟨σ', c, he, hc, hq⟩ := h
  exact ⟨σ', c, he, le_trans hc hT, hQ σ' hq⟩

theorem Ends.skip' {σ : State} {T : ℕ} {Q : State → Prop} (hQ : Q σ) : Ends lim P d .skip σ T Q :=
  ⟨σ, 0, .skip, Nat.zero_le _, hQ⟩

theorem Ends.set' {σ : State} {T x : ℕ} {e : Expr} {Q : State → Prop} (hs : e.Safe lim σ)
    (hT : e.cost + 1 ≤ T) (hQ : Q { σ with loc := Function.update σ.loc x (e.val σ) }) :
    Ends lim P d (.set x e) σ T Q :=
  ⟨_, _, .set hs, hT, hQ⟩

theorem Ends.store' {σ : State} {T : ℕ} {a e : Expr} {Q : State → Prop} (ha : a.Safe lim σ)
    (he : e.Safe lim σ) (hA : lim.Addr (a.val σ)) (hT : a.cost + e.cost + 1 ≤ T)
    (hQ : Q { σ with mem := Function.update σ.mem (a.val σ).toNat (e.val σ) }) :
    Ends lim P d (.store a e) σ T Q :=
  ⟨_, _, .store ha he hA, hT, hQ⟩

theorem Ends.seq' {σ : State} {T : ℕ} {s₁ s₂ : Stmt} {Q : State → Prop} (T₁ T₂ : ℕ)
    (h : Ends lim P d s₁ σ T₁ fun σ' => Ends lim P d s₂ σ' T₂ Q) (hT : T₁ + T₂ ≤ T) :
    Ends lim P d (.seq s₁ s₂) σ T Q := Ends.seq T₁ T₂ h hT

theorem Ends.ite' {σ : State} {T : ℕ} {c : Cond} {s₁ s₂ : Stmt} {Q : State → Prop} (T' : ℕ)
    (hs : c.Safe lim σ) (h₁ : c.Holds σ → Ends lim P d s₁ σ T' Q)
    (h₂ : ¬ c.Holds σ → Ends lim P d s₂ σ T' Q) (hT : c.cost + 1 + T' ≤ T) :
    Ends lim P d (.ite c s₁ s₂) σ T Q := Ends.ite T' hs h₁ h₂ hT

theorem Ends.call' {σ : State} {T p : ℕ} {args : List Expr} {x : ℕ} {body : Stmt} {Q : State → Prop}
    (T' : ℕ) (ha : ∀ e ∈ args, e.Safe lim σ) (hp : P[p]? = some body) (hd : d < lim.depth)
    (h : Ends lim P (d + 1) body ⟨frame (args.map (·.val σ)), σ.mem⟩ T'
      fun σ' => Q ⟨Function.update σ.loc x (σ'.loc 0), σ'.mem⟩)
    (hT : (args.map Expr.cost).sum + 2 + T' ≤ T) : Ends lim P d (.call p args x) σ T Q := by
  obtain ⟨σ', c, he, hc, hq⟩ := h
  exact ⟨_, _, .call ha hp hd he, by omega, hq⟩

/-- While loop with a variant that decreases by one each round, and per-round costs. -/
theorem Ends.while' {σ : State} {c : Cond} {s : Stmt} {Q : State → Prop} {T : ℕ}
    (I : ℕ → State → Prop) (n : ℕ) (b : ℕ → ℕ) (hI : I 0 σ)
    (hs : ∀ i σ, i < n → I i σ → c.Safe lim σ ∧ c.Holds σ ∧ Ends lim P d s σ (b i) (I (i + 1)))
    (hn : ∀ σ, I n σ → c.Safe lim σ ∧ ¬ c.Holds σ ∧ Q σ)
    (hT : ∑ i ∈ Finset.range n, (c.cost + 1 + b i) + (c.cost + 1) ≤ T) :
    Ends lim P d (.while c s) σ T Q :=
  Ends.mono' (Ends.while I n b hI hs hn) hT (fun _ h => h)

end rules

/-! ## Bounded states and safe expressions -/

def Bnd (B : ℤ) (σ : State) : Prop := (∀ x, |σ.loc x| ≤ B) ∧ ∀ a, |σ.mem a| ≤ B

def _root_.Light.Expr.eclDg : Expr → ℕ
  | .const _ => 1
  | .var _ => 1
  | .load _ => 1
  | .op .mul a b => a.eclDg + b.eclDg
  | .op .add a b => max a.eclDg b.eclDg
  | .op .sub a b => max a.eclDg b.eclDg

def _root_.Light.Expr.eclCf : Expr → ℕ
  | .const _ => 1
  | .var _ => 1
  | .load _ => 1
  | .op .mul a b => a.eclCf * b.eclCf
  | .op .add a b => a.eclCf + b.eclCf
  | .op .sub a b => a.eclCf + b.eclCf

def _root_.Light.Expr.eclCLe (B : ℤ) : Expr → Prop
  | .const n => (n : ℤ) ≤ B
  | .var _ => True
  | .load a => a.eclCLe B
  | .op _ a b => a.eclCLe B ∧ b.eclCLe B

def _root_.Light.Expr.eclLOK (lim : Limits) (σ : State) : Expr → Prop
  | .const _ => True
  | .var _ => True
  | .load a => a.eclLOK lim σ ∧ lim.Addr (a.val σ)
  | .op _ a b => a.eclLOK lim σ ∧ b.eclLOK lim σ

theorem _root_.Light.Expr.eclCf_pos : ∀ e : Expr, 1 ≤ e.eclCf
  | .const _ => le_rfl
  | .var _ => le_rfl
  | .load _ => le_rfl
  | .op .mul a b => Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by have := a.eclCf_pos; omega) (by have := b.eclCf_pos; omega))
  | .op .add a b => by have := a.eclCf_pos; simp only [Expr.eclCf]; omega
  | .op .sub a b => by have := a.eclCf_pos; simp only [Expr.eclCf]; omega

theorem _root_.Light.Expr.eclDg_pos : ∀ e : Expr, 1 ≤ e.eclDg
  | .const _ => le_rfl
  | .var _ => le_rfl
  | .load _ => le_rfl
  | .op .mul a b => by have := a.eclDg_pos; simp only [Expr.eclDg]; omega
  | .op .add a b => by have := a.eclDg_pos; simp only [Expr.eclDg]; omega
  | .op .sub a b => by have := a.eclDg_pos; simp only [Expr.eclDg]; omega

theorem pow_mono_B {B : ℤ} (hB : 1 ≤ B) {m n : ℕ} (h : m ≤ n) : B ^ m ≤ B ^ n :=
  pow_le_pow_right₀ hB h

theorem _root_.Light.Expr.eclAbs {B : ℤ} {σ : State} (hBnd : Bnd B σ) (h1 : 1 ≤ B) :
    ∀ e : Expr, e.eclCLe B → |e.val σ| ≤ e.eclCf * B ^ e.eclDg
  | .const n, hc => by
      simp only [Expr.val, Expr.eclCf, Expr.eclDg, Nat.cast_one, one_mul, pow_one]
      simp only [Expr.eclCLe] at hc
      rw [abs_of_nonneg (by positivity)]; exact hc
  | .var x, _ => by simpa [Expr.val, Expr.eclCf, Expr.eclDg] using hBnd.1 x
  | .load a, _ => by simpa [Expr.val, Expr.eclCf, Expr.eclDg] using hBnd.2 _
  | .op .add a b, hc => by
      have ha := a.eclAbs hBnd h1 hc.1
      have hb := b.eclAbs hBnd h1 hc.2
      simp only [Expr.val, Op.eval, Expr.eclCf, Expr.eclDg, Nat.cast_add]
      have e1 : B ^ a.eclDg ≤ B ^ max a.eclDg b.eclDg := pow_mono_B h1 (le_max_left _ _)
      have e2 : B ^ b.eclDg ≤ B ^ max a.eclDg b.eclDg := pow_mono_B h1 (le_max_right _ _)
      have ca : (0:ℤ) ≤ a.eclCf := by positivity
      have cb : (0:ℤ) ≤ b.eclCf := by positivity
      calc |a.val σ + b.val σ| ≤ |a.val σ| + |b.val σ| := abs_add_le _ _
        _ ≤ a.eclCf * B ^ a.eclDg + b.eclCf * B ^ b.eclDg := add_le_add ha hb
        _ ≤ a.eclCf * B ^ max a.eclDg b.eclDg + b.eclCf * B ^ max a.eclDg b.eclDg := by gcongr
        _ = _ := by ring
  | .op .sub a b, hc => by
      have ha := a.eclAbs hBnd h1 hc.1
      have hb := b.eclAbs hBnd h1 hc.2
      simp only [Expr.val, Op.eval, Expr.eclCf, Expr.eclDg, Nat.cast_add]
      have e1 : B ^ a.eclDg ≤ B ^ max a.eclDg b.eclDg := pow_mono_B h1 (le_max_left _ _)
      have e2 : B ^ b.eclDg ≤ B ^ max a.eclDg b.eclDg := pow_mono_B h1 (le_max_right _ _)
      have ca : (0:ℤ) ≤ a.eclCf := by positivity
      have cb : (0:ℤ) ≤ b.eclCf := by positivity
      calc |a.val σ - b.val σ| ≤ |a.val σ| + |b.val σ| := abs_sub _ _
        _ ≤ a.eclCf * B ^ a.eclDg + b.eclCf * B ^ b.eclDg := add_le_add ha hb
        _ ≤ a.eclCf * B ^ max a.eclDg b.eclDg + b.eclCf * B ^ max a.eclDg b.eclDg := by gcongr
        _ = _ := by ring
  | .op .mul a b, hc => by
      have ha := a.eclAbs hBnd h1 hc.1
      have hb := b.eclAbs hBnd h1 hc.2
      simp only [Expr.val, Op.eval, Expr.eclCf, Expr.eclDg, Nat.cast_mul]
      rw [abs_mul, pow_add]
      calc |a.val σ| * |b.val σ| ≤ (a.eclCf * B ^ a.eclDg) * (b.eclCf * B ^ b.eclDg) :=
            mul_le_mul ha hb (abs_nonneg _) (by positivity)
        _ = _ := by ring

/-- No subtraction. -/
def _root_.Light.Expr.eclNoSub : Expr → Bool
  | .const _ => true
  | .var _ => true
  | .load a => a.eclNoSub
  | .op .sub _ _ => false
  | .op .add a b => a.eclNoSub && b.eclNoSub
  | .op .mul a b => a.eclNoSub && b.eclNoSub

/-- Every load address has no subtraction and is of small shape. -/
def _root_.Light.Expr.eclAddrOK : Expr → Bool
  | .const _ => true
  | .var _ => true
  | .load a => a.eclAddrOK && a.eclNoSub && decide (a.eclDg ≤ 3) && decide (a.eclCf ≤ 4096)
  | .op _ a b => a.eclAddrOK && b.eclAddrOK

theorem _root_.Light.Expr.eclSafe {lim : Limits} {B : ℤ} {σ : State} (hBnd : Bnd B σ) (h1 : 1 ≤ B)
    (hw4 : (4096 : ℤ) * B ^ 4 ≤ lim.word) :
    ∀ e : Expr, e.eclCLe B → e.eclLOK lim σ → e.eclAddrOK = true →
      (e.eclCf : ℤ) * B ^ e.eclDg ≤ lim.word → e.Safe lim σ
  | .const n, hc, _, _, hw => by
      simp only [Expr.Safe]
      simp only [Expr.eclCLe] at hc
      simp only [Expr.eclCf, Expr.eclDg, Nat.cast_one, one_mul, pow_one] at hw
      omega
  | .var _, _, _, _, _ => trivial
  | .load a, hc, hl, ha, hw => by
      simp only [Expr.eclAddrOK, Bool.and_eq_true, decide_eq_true_eq] at ha
      obtain ⟨⟨⟨ha1, ha2⟩, ha3⟩, ha4⟩ := ha
      refine ⟨a.eclSafe hBnd h1 hw4 hc hl.1 ha1 ?_, hl.2⟩
      have e1 : B ^ a.eclDg ≤ B ^ 4 := pow_mono_B h1 (by omega)
      have e2 : (a.eclCf : ℤ) ≤ 4096 := by exact_mod_cast ha4
      have e3 : (0 : ℤ) ≤ B ^ a.eclDg := by positivity
      calc (a.eclCf : ℤ) * B ^ a.eclDg ≤ 4096 * B ^ a.eclDg := by gcongr
        _ ≤ 4096 * B ^ 4 := by gcongr
        _ ≤ lim.word := hw4
  | .op .add a b, hc, hl, ha, hw => by
      simp only [Expr.eclAddrOK, Bool.and_eq_true] at ha
      simp only [Expr.eclCf, Expr.eclDg, Nat.cast_add] at hw
      have e1 : B ^ a.eclDg ≤ B ^ max a.eclDg b.eclDg := pow_mono_B h1 (le_max_left _ _)
      have e2 : B ^ b.eclDg ≤ B ^ max a.eclDg b.eclDg := pow_mono_B h1 (le_max_right _ _)
      have ca : (0:ℤ) ≤ a.eclCf := by positivity
      have cb : (0:ℤ) ≤ b.eclCf := by positivity
      have pa : (0:ℤ) ≤ B ^ a.eclDg := by positivity
      have pb : (0:ℤ) ≤ B ^ b.eclDg := by positivity
      have pm : (0:ℤ) ≤ B ^ max a.eclDg b.eclDg := by positivity
      have hA : (a.eclCf : ℤ) * B ^ a.eclDg ≤ lim.word := by nlinarith
      have hB' : (b.eclCf : ℤ) * B ^ b.eclDg ≤ lim.word := by nlinarith
      refine ⟨a.eclSafe hBnd h1 hw4 hc.1 hl.1 ha.1 hA, b.eclSafe hBnd h1 hw4 hc.2 hl.2 ha.2 hB', ?_⟩
      have := (Expr.op .add a b).eclAbs hBnd h1 hc
      simp only [Expr.val, Expr.eclCf, Expr.eclDg, Nat.cast_add] at this
      exact le_trans this hw
  | .op .sub a b, hc, hl, ha, hw => by
      simp only [Expr.eclAddrOK, Bool.and_eq_true] at ha
      simp only [Expr.eclCf, Expr.eclDg, Nat.cast_add] at hw
      have e1 : B ^ a.eclDg ≤ B ^ max a.eclDg b.eclDg := pow_mono_B h1 (le_max_left _ _)
      have e2 : B ^ b.eclDg ≤ B ^ max a.eclDg b.eclDg := pow_mono_B h1 (le_max_right _ _)
      have ca : (0:ℤ) ≤ a.eclCf := by positivity
      have cb : (0:ℤ) ≤ b.eclCf := by positivity
      have pa : (0:ℤ) ≤ B ^ a.eclDg := by positivity
      have pb : (0:ℤ) ≤ B ^ b.eclDg := by positivity
      have pm : (0:ℤ) ≤ B ^ max a.eclDg b.eclDg := by positivity
      have hA : (a.eclCf : ℤ) * B ^ a.eclDg ≤ lim.word := by nlinarith
      have hB' : (b.eclCf : ℤ) * B ^ b.eclDg ≤ lim.word := by nlinarith
      refine ⟨a.eclSafe hBnd h1 hw4 hc.1 hl.1 ha.1 hA, b.eclSafe hBnd h1 hw4 hc.2 hl.2 ha.2 hB', ?_⟩
      have := (Expr.op .sub a b).eclAbs hBnd h1 hc
      simp only [Expr.val, Expr.eclCf, Expr.eclDg, Nat.cast_add] at this
      exact le_trans this hw
  | .op .mul a b, hc, hl, ha, hw => by
      simp only [Expr.eclAddrOK, Bool.and_eq_true] at ha
      simp only [Expr.eclCf, Expr.eclDg, Nat.cast_mul, pow_add] at hw
      have ca : (1:ℤ) ≤ a.eclCf := by exact_mod_cast a.eclCf_pos
      have cb : (1:ℤ) ≤ b.eclCf := by exact_mod_cast b.eclCf_pos
      have pa : (1:ℤ) ≤ B ^ a.eclDg := one_le_pow₀ h1
      have pb : (1:ℤ) ≤ B ^ b.eclDg := one_le_pow₀ h1
      have hA : (a.eclCf : ℤ) * B ^ a.eclDg ≤ lim.word := by
        have : (a.eclCf : ℤ) * B ^ a.eclDg ≤ a.eclCf * b.eclCf * (B ^ a.eclDg * B ^ b.eclDg) := by
          have h2 : (1:ℤ) ≤ b.eclCf * B ^ b.eclDg := by nlinarith
          have hx : (0:ℤ) ≤ a.eclCf * B ^ a.eclDg := by positivity
          calc (a.eclCf : ℤ) * B ^ a.eclDg = (a.eclCf * B ^ a.eclDg) * 1 := by ring
            _ ≤ (a.eclCf * B ^ a.eclDg) * (b.eclCf * B ^ b.eclDg) := by gcongr
            _ = _ := by ring
        linarith
      have hB' : (b.eclCf : ℤ) * B ^ b.eclDg ≤ lim.word := by
        have : (b.eclCf : ℤ) * B ^ b.eclDg ≤ a.eclCf * b.eclCf * (B ^ a.eclDg * B ^ b.eclDg) := by
          have h2 : (1:ℤ) ≤ a.eclCf * B ^ a.eclDg := by nlinarith
          have hx : (0:ℤ) ≤ b.eclCf * B ^ b.eclDg := by positivity
          calc (b.eclCf : ℤ) * B ^ b.eclDg = 1 * (b.eclCf * B ^ b.eclDg) := by ring
            _ ≤ (a.eclCf * B ^ a.eclDg) * (b.eclCf * B ^ b.eclDg) := by gcongr
            _ = _ := by ring
        linarith
      refine ⟨a.eclSafe hBnd h1 hw4 hc.1 hl.1 ha.1 hA, b.eclSafe hBnd h1 hw4 hc.2 hl.2 ha.2 hB', ?_⟩
      have := (Expr.op .mul a b).eclAbs hBnd h1 hc
      simp only [Expr.val, Expr.eclCf, Expr.eclDg, Nat.cast_mul, pow_add] at this
      exact le_trans this hw

end ECL


