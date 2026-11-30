-- Prove2me | Definitions.hex_72.hex_ac.Def_IMCEPTAS_Core
-- name    : IMCEPTAS_Core
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T01:32:09.401032+00:00
-- url     : https://prove2.me/theorems/72ace5a6-1d54-47f0-a54d-7528f827644f
-- title:
--   EPTAS for interval Max-Cut: Light proof rules, model and procedure specifications
-- statement:
--   Infrastructure for verifying the costed `Light` programs of Theorem 1.1 (the EPTAS for Max-Cut and Max-Bisection on interval graphs).
--
--   It contains three parts.
--
--   1. **Proof rules** for the big-step relation $\mathrm{Ends}$ of the `Light` language: sequencing, assignment, store, branching, calls, while and for loops, each in a *budget* form where every statement consumes part of a time budget $T$.
--   2. **The abstract objects computed by the program**: rank positions of the endpoints, the parameter $b$ (least $b$ with $448q \le p\,2^b$), the least good shift $\theta$, $\gamma = (p/q)/16$, the mixed-radix table index of a boundary vector, the total table size, the consistency predicate of the reconstruction, and the output sets (the chosen set, the first $z$ rejected vertices, the bisection adjustment).
--   3. **The memory layout and the specification of every procedure** (rank, degrees, per-vertex lengths, shift search, rounding, cells, anchors, groups, $W(C)$, dynamic program, argmax, reconstruction, outputs), each stated as $\mathrm{Ends}$ with an explicit cost budget, together with the helper specifications used by the dynamic program.
--
--   This is a building block of the formal proof of Theorem 1.1; it states no new mathematics by itself.
-- source:
--   Ahmadzadeh, Alimi: An EPTAS for Max-Cut on Interval Graphs (STOC 2027 submission #636), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/636.pdf, Sections 4-5 and Theorem 1.1

import Definitions.hex_0f.hex_0f.Def_APSPSource_ThreeSumApsp_Lang_Logic
import Mathlib
import Definitions.hex_21.hex_43.Def_IntervalMaxCutEPTAS_Scheme_Machine

section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Light

variable {lim : Limits} {P : Program} {d : ℕ}

theorem Ends.mono {s : Stmt} {σ : State} {T T' : ℕ} {Q Q' : State → Prop}
    (h : Ends lim P d s σ T Q) (hT : T ≤ T') (hQ : ∀ σ, Q σ → Q' σ) :
    Ends lim P d s σ T' Q' := by
  obtain ⟨σ', c, he, hc, hq⟩ := h
  exact ⟨σ', c, he, le_trans hc hT, hQ _ hq⟩

theorem Ends.skip' {σ : State} {T : ℕ} {Q : State → Prop} (h : Q σ) :
    Ends lim P d .skip σ T Q := ⟨σ, 0, .skip, Nat.zero_le _, h⟩

def State.setv (σ : State) (x : ℕ) (a : ℤ) : State := { σ with loc := Function.update σ.loc x a }

def State.setm (σ : State) (a : ℕ) (e : ℤ) : State := { σ with mem := Function.update σ.mem a e }

@[simp] theorem State.setv_loc (σ : State) (x : ℕ) (a : ℤ) :
    (σ.setv x a).loc = Function.update σ.loc x a := rfl
@[simp] theorem State.setv_mem (σ : State) (x : ℕ) (a : ℤ) : (σ.setv x a).mem = σ.mem := rfl
@[simp] theorem State.setm_loc (σ : State) (a : ℕ) (e : ℤ) : (σ.setm a e).loc = σ.loc := rfl
@[simp] theorem State.setm_mem (σ : State) (a : ℕ) (e : ℤ) :
    (σ.setm a e).mem = Function.update σ.mem a e := rfl

theorem Ends.set' {σ : State} {T : ℕ} {Q : State → Prop} {x : ℕ} {e : Expr}
    (hs : e.Safe lim σ) (hT : e.cost + 1 ≤ T) (h : Q (σ.setv x (e.val σ))) :
    Ends lim P d (.set x e) σ T Q := ⟨_, _, .set hs, hT, h⟩

theorem Ends.store' {σ : State} {T : ℕ} {Q : State → Prop} {a e : Expr}
    (ha : a.Safe lim σ) (he : e.Safe lim σ) (hA : lim.Addr (a.val σ))
    (hT : a.cost + e.cost + 1 ≤ T) (h : Q (σ.setm (a.val σ).toNat (e.val σ))) :
    Ends lim P d (.store a e) σ T Q := ⟨_, _, .store ha he hA, hT, h⟩

theorem Ends.seq' {σ : State} {T₁ T₂ : ℕ} {Q : State → Prop} {s₁ s₂ : Stmt}
    (h : Ends lim P d s₁ σ T₁ fun σ' => Ends lim P d s₂ σ' T₂ Q) :
    Ends lim P d (.seq s₁ s₂) σ (T₁ + T₂) Q := by
  obtain ⟨σ', c₁, he₁, hc₁, σ'', c₂, he₂, hc₂, hq⟩ := h
  exact ⟨σ'', _, .seq he₁ he₂, by omega, hq⟩

theorem Ends.setK {σ : State} {T : ℕ} {Q : State → Prop} {x : ℕ} {e : Expr} {s : Stmt}
    (hs : e.Safe lim σ) (h : Ends lim P d s (σ.setv x (e.val σ)) T Q) :
    Ends lim P d (.seq (.set x e) s) σ (e.cost + 1 + T) Q := by
  obtain ⟨σ', c, he, hc, hq⟩ := h
  exact ⟨σ', _, .seq (.set hs) he, by omega, hq⟩

theorem Ends.storeK {σ : State} {T : ℕ} {Q : State → Prop} {a e : Expr} {s : Stmt}
    (ha : a.Safe lim σ) (he : e.Safe lim σ) (hA : lim.Addr (a.val σ))
    (h : Ends lim P d s (σ.setm (a.val σ).toNat (e.val σ)) T Q) :
    Ends lim P d (.seq (.store a e) s) σ (a.cost + e.cost + 1 + T) Q := by
  obtain ⟨σ', c, hx, hc, hq⟩ := h
  exact ⟨σ', _, .seq (.store ha he hA) hx, by omega, hq⟩

theorem Ends.ite' {σ : State} {T : ℕ} {Q : State → Prop} {c : Cond} {s₁ s₂ : Stmt}
    (hs : c.Safe lim σ)
    (h₁ : c.Holds σ → Ends lim P d s₁ σ T Q) (h₂ : ¬ c.Holds σ → Ends lim P d s₂ σ T Q) :
    Ends lim P d (.ite c s₁ s₂) σ (c.cost + 1 + T) Q := by
  by_cases hv : c.Holds σ
  · obtain ⟨σ', k, he, hk, hq⟩ := h₁ hv
    exact ⟨σ', _, .iteTrue hs hv he, by omega, hq⟩
  · obtain ⟨σ', k, he, hk, hq⟩ := h₂ hv
    exact ⟨σ', _, .iteFalse hs hv he, by omega, hq⟩

theorem Ends.iteK {σ : State} {T T' : ℕ} {Q : State → Prop} {c : Cond} {s₁ s₂ s : Stmt}
    (hs : c.Safe lim σ)
    (h₁ : c.Holds σ → Ends lim P d s₁ σ T fun σ' => Ends lim P d s σ' T' Q)
    (h₂ : ¬ c.Holds σ → Ends lim P d s₂ σ T fun σ' => Ends lim P d s σ' T' Q) :
    Ends lim P d (.seq (.ite c s₁ s₂) s) σ (c.cost + 1 + T + T') Q :=
  Ends.seq' (Ends.ite' hs h₁ h₂)

theorem Ends.call' {σ : State} {T : ℕ} {Q : State → Prop} {p : ℕ} {args : List Expr} {x : ℕ}
    {body : Stmt} (hargs : ∀ e ∈ args, e.Safe lim σ) (hp : P[p]? = some body)
    (hd : d < lim.depth)
    (h : Ends lim P (d + 1) body ⟨frame (args.map (·.val σ)), σ.mem⟩ T
      fun σ' => Q ⟨Function.update σ.loc x (σ'.loc 0), σ'.mem⟩) :
    Ends lim P d (.call p args x) σ ((args.map Expr.cost).sum + 2 + T) Q := by
  obtain ⟨σ', c, he, hc, hq⟩ := h
  exact ⟨_, _, .call hargs hp hd he, by omega, hq⟩

theorem Ends.callK {σ : State} {T T' : ℕ} {Q : State → Prop} {p : ℕ} {args : List Expr} {x : ℕ}
    {body s : Stmt} (hargs : ∀ e ∈ args, e.Safe lim σ) (hp : P[p]? = some body)
    (hd : d < lim.depth)
    (h : Ends lim P (d + 1) body ⟨frame (args.map (·.val σ)), σ.mem⟩ T
      fun σ' => Ends lim P d s ⟨Function.update σ.loc x (σ'.loc 0), σ'.mem⟩ T' Q) :
    Ends lim P d (.seq (.call p args x) s) σ ((args.map Expr.cost).sum + 2 + T + T') Q :=
  Ends.seq' (Ends.call' hargs hp hd h)

theorem Ends.whileU {σ : State} {Q : State → Prop} {c : Cond} {s : Stmt}
    (I : ℕ → State → Prop) (n B : ℕ) (hI : I 0 σ)
    (hs : ∀ i σ, i < n → I i σ → c.Safe lim σ ∧ c.Holds σ ∧ Ends lim P d s σ B (I (i + 1)))
    (hn : ∀ σ, I n σ → c.Safe lim σ ∧ ¬ c.Holds σ ∧ Q σ) :
    Ends lim P d (.while c s) σ (n * (c.cost + 1 + B) + (c.cost + 1)) Q := by
  have aux : ∀ j i σ, i + j = n → I i σ →
      Ends lim P d (.while c s) σ (j * (c.cost + 1 + B) + (c.cost + 1)) Q := by
    intro j
    induction j with
    | zero =>
      intro i σ hij hi
      obtain rfl : i = n := by omega
      obtain ⟨h1, h2, h3⟩ := hn σ hi
      exact ⟨σ, _, .whileFalse h1 h2, by simp, h3⟩
    | succ j ih =>
      intro i σ hij hi
      obtain ⟨h1, h2, σ', k₁, he₁, hk₁, hi'⟩ := hs i σ (by omega) hi
      obtain ⟨σ'', k₂, he₂, hk₂, hq⟩ := ih (i + 1) σ' (by omega) hi'
      refine ⟨σ'', _, .whileTrue h1 h2 he₁ he₂, ?_, hq⟩
      rw [Nat.succ_mul]
      omega
  exact aux n 0 σ (by omega) hI

theorem Ends.whileS {σ : State} {Q : State → Prop} {c : Cond} {s : Stmt}
    (I : ℕ → State → Prop) (n : ℕ) (b : ℕ → ℕ) (hI : I 0 σ)
    (hs : ∀ i σ, i < n → I i σ → c.Safe lim σ ∧ c.Holds σ ∧ Ends lim P d s σ (b i) (I (i + 1)))
    (hn : ∀ σ, I n σ → c.Safe lim σ ∧ ¬ c.Holds σ ∧ Q σ) :
    Ends lim P d (.while c s) σ (∑ i ∈ Finset.range n, (c.cost + 1 + b i) + (c.cost + 1)) Q := by
  have aux : ∀ j i σ, i + j = n → I i σ →
      Ends lim P d (.while c s) σ
        (∑ k ∈ Finset.range j, (c.cost + 1 + b (i + k)) + (c.cost + 1)) Q := by
    intro j
    induction j with
    | zero =>
      intro i σ hij hi
      obtain rfl : i = n := by omega
      obtain ⟨h1, h2, h3⟩ := hn σ hi
      exact ⟨σ, _, .whileFalse h1 h2, by simp, h3⟩
    | succ j ih =>
      intro i σ hij hi
      obtain ⟨h1, h2, σ', k₁, he₁, hk₁, hi'⟩ := hs i σ (by omega) hi
      obtain ⟨σ'', k₂, he₂, hk₂, hq⟩ := ih (i + 1) σ' (by omega) hi'
      refine ⟨σ'', _, .whileTrue h1 h2 he₁ he₂, ?_, hq⟩
      rw [Finset.sum_range_succ']
      have : ∀ k, i + 1 + k = i + (k + 1) := fun k => by omega
      simp only [this] at hk₂
      simp only [Nat.add_zero]
      omega
  simpa using aux n 0 σ (by omega) hI

theorem Ends.whileUK {σ : State} {Q : State → Prop} {c : Cond} {s s' : Stmt}
    (I : ℕ → State → Prop) (n B T' : ℕ) (hI : I 0 σ)
    (hs : ∀ i σ, i < n → I i σ → c.Safe lim σ ∧ c.Holds σ ∧ Ends lim P d s σ B (I (i + 1)))
    (hn : ∀ σ, I n σ → c.Safe lim σ ∧ ¬ c.Holds σ ∧ Ends lim P d s' σ T' Q) :
    Ends lim P d (.seq (.while c s) s') σ (n * (c.cost + 1 + B) + (c.cost + 1) + T') Q :=
  Ends.seq' (Ends.whileU I n B hI hs hn)

theorem Ends.seq_inv {σ σ'' : State} {c : ℕ} {s₁ s₂ : Stmt}
    (h : Exec lim P d (.seq s₁ s₂) σ σ'' c) :
    ∃ σ' c₁ c₂, Exec lim P d s₁ σ σ' c₁ ∧ Exec lim P d s₂ σ' σ'' c₂ ∧ c = c₁ + c₂ := by
  cases h with
  | seq h1 h2 => exact ⟨_, _, _, h1, h2, rfl⟩

theorem Ends.setB {σ : State} {T : ℕ} {Q : State → Prop} {x : ℕ} {e : Expr} {s : Stmt}
    (hs : e.Safe lim σ) (hT : e.cost + 1 ≤ T)
    (h : Ends lim P d s (σ.setv x (e.val σ)) (T - (e.cost + 1)) Q) :
    Ends lim P d (.seq (.set x e) s) σ T Q := by
  obtain ⟨σ', c, he, hc, hq⟩ := h
  exact ⟨σ', _, .seq (.set hs) he, by omega, hq⟩

theorem Ends.storeB {σ : State} {T : ℕ} {Q : State → Prop} {a e : Expr} {s : Stmt}
    (ha : a.Safe lim σ) (he : e.Safe lim σ) (hA : lim.Addr (a.val σ)) (hT : a.cost + e.cost + 1 ≤ T)
    (h : Ends lim P d s (σ.setm (a.val σ).toNat (e.val σ)) (T - (a.cost + e.cost + 1)) Q) :
    Ends lim P d (.seq (.store a e) s) σ T Q := by
  obtain ⟨σ', c, hx, hc, hq⟩ := h
  exact ⟨σ', _, .seq (.store ha he hA) hx, by omega, hq⟩

theorem Ends.setL {σ : State} {T : ℕ} {Q : State → Prop} {x : ℕ} {e : Expr}
    (hs : e.Safe lim σ) (hT : e.cost + 1 ≤ T) (h : Q (σ.setv x (e.val σ))) :
    Ends lim P d (.set x e) σ T Q := ⟨_, _, .set hs, hT, h⟩

theorem Ends.storeL {σ : State} {T : ℕ} {Q : State → Prop} {a e : Expr}
    (ha : a.Safe lim σ) (he : e.Safe lim σ) (hA : lim.Addr (a.val σ))
    (hT : a.cost + e.cost + 1 ≤ T) (h : Q (σ.setm (a.val σ).toNat (e.val σ))) :
    Ends lim P d (.store a e) σ T Q := ⟨_, _, .store ha he hA, hT, h⟩

theorem Ends.iteB {σ : State} {T : ℕ} {Q : State → Prop} {c : Cond} {s₁ s₂ s : Stmt}
    (hs : c.Safe lim σ) (hT : c.cost + 1 ≤ T)
    (h₁ : c.Holds σ → Ends lim P d (.seq s₁ s) σ (T - (c.cost + 1)) Q)
    (h₂ : ¬ c.Holds σ → Ends lim P d (.seq s₂ s) σ (T - (c.cost + 1)) Q) :
    Ends lim P d (.seq (.ite c s₁ s₂) s) σ T Q := by
  by_cases hv : c.Holds σ
  · obtain ⟨σ'', k, he, hk, hq⟩ := h₁ hv
    obtain ⟨σ', c₁, c₂, e1, e2, rfl⟩ := Ends.seq_inv he
    exact ⟨σ'', _, .seq (.iteTrue hs hv e1) e2, by omega, hq⟩
  · obtain ⟨σ'', k, he, hk, hq⟩ := h₂ hv
    obtain ⟨σ', c₁, c₂, e1, e2, rfl⟩ := Ends.seq_inv he
    exact ⟨σ'', _, .seq (.iteFalse hs hv e1) e2, by omega, hq⟩

theorem Ends.iteL {σ : State} {T : ℕ} {Q : State → Prop} {c : Cond} {s₁ s₂ : Stmt}
    (hs : c.Safe lim σ) (hT : c.cost + 1 ≤ T)
    (h₁ : c.Holds σ → Ends lim P d s₁ σ (T - (c.cost + 1)) Q)
    (h₂ : ¬ c.Holds σ → Ends lim P d s₂ σ (T - (c.cost + 1)) Q) :
    Ends lim P d (.ite c s₁ s₂) σ T Q :=
  Ends.mono (Ends.ite' hs h₁ h₂) (by omega) (fun _ h => h)

theorem Ends.skipB {σ : State} {T : ℕ} {Q : State → Prop} {s : Stmt}
    (h : Ends lim P d s σ T Q) : Ends lim P d (.seq .skip s) σ T Q := by
  obtain ⟨σ', c, he, hc, hq⟩ := h
  exact ⟨σ', _, .seq .skip he, by omega, hq⟩

theorem Ends.seqB {σ : State} {T T₁ : ℕ} {Q : State → Prop} {s₁ s₂ : Stmt} (hT : T₁ ≤ T)
    (h : Ends lim P d s₁ σ T₁ fun σ' => Ends lim P d s₂ σ' (T - T₁) Q) :
    Ends lim P d (.seq s₁ s₂) σ T Q :=
  Ends.mono (Ends.seq' h) (by omega) (fun _ h => h)

theorem Ends.callB {σ : State} {T T₁ : ℕ} {Q : State → Prop} {p : ℕ} {args : List Expr} {x : ℕ}
    {body s : Stmt} (hargs : ∀ e ∈ args, e.Safe lim σ) (hp : P[p]? = some body)
    (hd : d < lim.depth) (hT : (args.map Expr.cost).sum + 2 + T₁ ≤ T)
    (h : Ends lim P (d + 1) body ⟨frame (args.map (·.val σ)), σ.mem⟩ T₁
      fun σ' => Ends lim P d s ⟨Function.update σ.loc x (σ'.loc 0), σ'.mem⟩
        (T - ((args.map Expr.cost).sum + 2 + T₁)) Q) :
    Ends lim P d (.seq (.call p args x) s) σ T Q :=
  Ends.seqB hT (Ends.call' hargs hp hd h)

theorem Ends.whileB {σ : State} {T : ℕ} {Q : State → Prop} {c : Cond} {s s' : Stmt}
    (I : ℕ → State → Prop) (n B : ℕ) (hI : I 0 σ)
    (hT : n * (c.cost + 1 + B) + (c.cost + 1) ≤ T)
    (hs : ∀ i σ, i < n → I i σ → c.Safe lim σ ∧ c.Holds σ ∧ Ends lim P d s σ B (I (i + 1)))
    (hn : ∀ σ, I n σ → c.Safe lim σ ∧ ¬ c.Holds σ ∧
      Ends lim P d s' σ (T - (n * (c.cost + 1 + B) + (c.cost + 1))) Q) :
    Ends lim P d (.seq (.while c s) s') σ T Q :=
  Ends.mono (Ends.whileUK I n B _ hI hs hn) (by omega) (fun _ h => h)

theorem Ends.whileL {σ : State} {T : ℕ} {Q : State → Prop} {c : Cond} {s : Stmt}
    (I : ℕ → State → Prop) (n B : ℕ) (hI : I 0 σ)
    (hT : n * (c.cost + 1 + B) + (c.cost + 1) ≤ T)
    (hs : ∀ i σ, i < n → I i σ → c.Safe lim σ ∧ c.Holds σ ∧ Ends lim P d s σ B (I (i + 1)))
    (hn : ∀ σ, I n σ → c.Safe lim σ ∧ ¬ c.Holds σ ∧ Q σ) :
    Ends lim P d (.while c s) σ T Q :=
  Ends.mono (Ends.whileU I n B hI hs hn) hT (fun _ h => h)

theorem Ends.whileSB {σ : State} {T : ℕ} {Q : State → Prop} {c : Cond} {s s' : Stmt}
    (I : ℕ → State → Prop) (n : ℕ) (b : ℕ → ℕ) (hI : I 0 σ)
    (hT : ∑ i ∈ Finset.range n, (c.cost + 1 + b i) + (c.cost + 1) ≤ T)
    (hs : ∀ i σ, i < n → I i σ → c.Safe lim σ ∧ c.Holds σ ∧ Ends lim P d s σ (b i) (I (i + 1)))
    (hn : ∀ σ, I n σ → c.Safe lim σ ∧ ¬ c.Holds σ ∧
      Ends lim P d s' σ (T - (∑ i ∈ Finset.range n, (c.cost + 1 + b i) + (c.cost + 1))) Q) :
    Ends lim P d (.seq (.while c s) s') σ T Q :=
  Ends.seqB hT (Ends.whileS I n b hI hs hn)

def forL (x : ℕ) (lo hi : Expr) (body : Stmt) : Stmt :=
  .seq (.set x lo) (.while (.lt (.var x) hi) (.seq body (.set x (.op .add (.var x) (.const 1)))))

def forOv (hi : Expr) : ℕ := hi.cost + 7

theorem Ends.forB {σ : State} {T : ℕ} {Q : State → Prop} {x : ℕ} {lo hi : Expr} {body s : Stmt}
    (a N B : ℕ) (I : ℕ → State → Prop)
    (hlo : lo.Safe lim σ) (hloV : lo.val σ = a) (haN : a ≤ N) (hNw : (N : ℤ) + 1 ≤ lim.word)
    (h0 : I a (σ.setv x a))
    (hinv : ∀ j σ, a ≤ j → j ≤ N → I j σ → σ.loc x = j ∧ hi.Safe lim σ ∧ hi.val σ = N)
    (hbody : ∀ j σ, a ≤ j → j < N → I j σ →
      Ends lim P d body σ B (fun σ' => σ'.loc x = j ∧ I (j + 1) (σ'.setv x (j + 1))))
    (hT : lo.cost + 1 + ((N - a) * (forOv hi + B) + (hi.cost + 3)) ≤ T)
    (hrest : ∀ σ, I N σ → Ends lim P d s σ (T - (lo.cost + 1 + ((N - a) * (forOv hi + B) +
      (hi.cost + 3)))) Q) :
    Ends lim P d (.seq (forL x lo hi body) s) σ T Q := by
  unfold forL
  refine Ends.seqB (T₁ := lo.cost + 1 + ((N - a) * (forOv hi + B) + (hi.cost + 3))) hT ?_
  refine Ends.setB hlo (by omega) ?_
  rw [hloV]
  have key := Ends.whileU (lim := lim) (P := P) (d := d)
    (c := .lt (.var x) hi) (s := .seq body (.set x (.op .add (.var x) (.const 1))))
    (Q := fun σ' => Ends lim P d s σ' (T - (lo.cost + 1 + ((N - a) * (forOv hi + B) +
      (hi.cost + 3)))) Q)
    (fun i σ => I (a + i) σ) (N - a) (B + 4) (by simpa using h0) ?_ ?_
  · refine Ends.mono key ?_ (fun _ h => h)
    simp [forOv]
    have : (N - a) * (1 + hi.cost + 1 + 1 + (B + 4)) = (N - a) * (hi.cost + 7 + B) := by ring_nf
    omega
  · intro i σ' hi' hI
    obtain ⟨hx, hs, hv⟩ := hinv (a + i) σ' (by omega) (by omega) hI
    refine ⟨⟨trivial, hs⟩, ?_, ?_⟩
    · simp [hx, hv]; omega
    · refine Ends.seq' (T₁ := B) (T₂ := 4) ?_
      refine Ends.mono (hbody (a + i) σ' (by omega) (by omega) hI) le_rfl ?_
      rintro σ'' ⟨hx', hI'⟩
      refine Ends.setL ?_ (by simp) ?_
      · simp [hx', abs_le]
        constructor <;> omega
      · simp [hx']
        have : a + (i + 1) = a + i + 1 := by omega
        rw [this]; exact hI'
  · intro σ' hI
    obtain ⟨hx, hs, hv⟩ := hinv (a + (N - a)) σ' (by omega) (by omega) hI
    refine ⟨⟨trivial, hs⟩, ?_, ?_⟩
    · simp [hx, hv]; omega
    · have : a + (N - a) = N := by omega
      rw [this] at hI
      exact hrest σ' hI

theorem Ends.forL' {σ : State} {T : ℕ} {Q : State → Prop} {x : ℕ} {lo hi : Expr} {body : Stmt}
    (a N B : ℕ) (I : ℕ → State → Prop)
    (hlo : lo.Safe lim σ) (hloV : lo.val σ = a) (haN : a ≤ N) (hNw : (N : ℤ) + 1 ≤ lim.word)
    (h0 : I a (σ.setv x a))
    (hinv : ∀ j σ, a ≤ j → j ≤ N → I j σ → σ.loc x = j ∧ hi.Safe lim σ ∧ hi.val σ = N)
    (hbody : ∀ j σ, a ≤ j → j < N → I j σ →
      Ends lim P d body σ B (fun σ' => σ'.loc x = j ∧ I (j + 1) (σ'.setv x (j + 1))))
    (hT : lo.cost + 1 + ((N - a) * (forOv hi + B) + (hi.cost + 3)) ≤ T)
    (hQ : ∀ σ, I N σ → Q σ) :
    Ends lim P d (forL x lo hi body) σ T Q := by
  have h := Ends.forB (s := .skip) (Q := Q) a N B I hlo hloV haN hNw h0 hinv hbody hT
    (fun σ' h => Ends.skip' (hQ σ' h))
  obtain ⟨σ', c, he, hc, hq⟩ := h
  obtain ⟨σ1, c₁, c₂, e1, e2, rfl⟩ := Ends.seq_inv he
  cases e2
  exact ⟨_, _, e1, by omega, hq⟩

end Light
end

section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IntervalMaxCutEPTAS.Impl

open IntervalMaxCutEPTAS.Scheme Classical

variable {n : ℕ}

noncomputable def rkL (J : Rep ℤ n) (v : Fin n) : ℕ :=
  1 + (Finset.univ.filter (fun u : Fin n => J.l u < J.l v ∨ (J.l u = J.l v ∧ u < v))).card +
    (Finset.univ.filter (fun u : Fin n => J.r u < J.l v)).card

noncomputable def rkR (J : Rep ℤ n) (v : Fin n) : ℕ :=
  1 + (Finset.univ.filter (fun u : Fin n => J.l u ≤ J.r v)).card +
    (Finset.univ.filter (fun u : Fin n => J.r u < J.r v ∨ (J.r u = J.r v ∧ u < v))).card

noncomputable def bOf (p q : ℕ) : ℕ :=
  if h : ∃ b, 448 * q ≤ p * 2 ^ b then Nat.find h else 0

noncomputable def thetaOf (ρ : RankRep n) (b : ℕ) : ℕ :=
  if h : ∃ θ, θ < 2 * bigM n ∧ GoodShift ⟨ρ, b, θ⟩ then Nat.find h else 0

noncomputable def gam (p q : ℕ) : ℝ := ((p : ℝ) / q) / 16

def enc (z : WithBot ℤ) : ℤ := z.unbotD (-1)

noncomputable def dval (P : Setup n) (γ : ℝ) (g : Fin n) (d : ℕ) : ℕ :=
  min (d * delta P γ g) (gsize P g)

noncomputable def ddig (P : Setup n) (γ : ℝ) (g : Fin n) (x : ℕ) : ℕ :=
  if x = gsize P g then (Dset P γ g).card - 1 else x / delta P γ g

noncomputable def recList (P : Setup n) (C : ℕ) : List (Fin n) := (recent P C).sort (· ≤ ·)

noncomputable def ownList (P : Setup n) (C : ℕ) : List (Fin n) := (own P C).sort (· ≤ ·)

noncomputable def idxOf (P : Setup n) (γ : ℝ) : List (Fin n) → (Fin n → ℕ) → ℕ
  | [], _ => 0
  | g :: gs, x => ddig P γ g (x g) + (Dset P γ g).card * idxOf P γ gs x

noncomputable def tidx (P : Setup n) (γ : ℝ) (C : ℕ) (x : Fin n → ℕ) : ℕ :=
  idxOf P γ (recList P C) x

noncomputable def nRows (P : Setup n) (γ : ℝ) (C : ℕ) : ℕ :=
  ((recList P C).map (fun g => (Dset P γ g).card)).prod

noncomputable def tableTotal (P : Setup n) (γ : ℝ) : ℕ :=
  ∑ C ∈ Finset.Ico 1 (8 * bigM n), nRows P γ C * (W P C + 1)

def Consist (P : Setup n) (γ : ℝ) (y : Fin n → ℕ) (ts : ℕ → ℕ) : Prop :=
  (∀ g ∈ groups P, y g ∈ Dset P γ g) ∧
  ∀ C, IsCell n C → F P γ C y (ts C) ≠ ⊥ ∧ ts C ≤ W P C ∧
    (if IsLeaf n C then
      F P γ C y (ts C) = ((Loc P C y y : ℤ) : WithBot ℤ) ∧ ysize P C y = ts C
     else
      F P γ C y (ts C) = ((Loc P C y y : ℤ) : WithBot ℤ) + childTerm P γ C (2 * C) y y (ts (2 * C)) +
        childTerm P γ C (2 * C + 1) y y (ts (2 * C + 1)) ∧
      ysize P C y + ts (2 * C) + ts (2 * C + 1) = ts C)

noncomputable def chosenSet (P : Setup n) (y : Fin n → ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun v => ¬ Rejected P v ∧
    ((groupOf P v).filter (fun u => u < v)).card < y (rep P v))

noncomputable def firstRej (P : Setup n) (z : ℕ) : Finset (Fin n) :=
  (Z P).filter (fun v => ((Z P).filter (fun u => u < v)).card < z)

def Adjusted (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S X : Finset (Fin n)) : Prop :=
  X.card = n / 2 ∧
  (n / 2 ≤ S.card → X ⊆ S ∧ ∀ u ∈ S \ X, ∀ w ∈ X, G.degree u ≤ G.degree w) ∧
  (S.card ≤ n / 2 → S ⊆ X ∧ ∀ u ∈ X \ S, ∀ w ∈ Finset.univ \ X, G.degree u ≤ G.degree w)

def Eligible (P : Setup n) (p q t : ℕ) : Prop :=
  ∃ z ≤ (Z P).card, 16 * q * Int.natAbs ((t : ℤ) + z - (n / 2 : ℕ)) ≤ p * n

noncomputable def zStar (P : Setup n) (t : ℕ) : ℕ := min (n / 2 - t) (Z P).card

end IntervalMaxCutEPTAS.Impl
end

section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IntervalMaxCutEPTAS.Impl

open IntervalMaxCutEPTAS.Scheme Light Classical

variable {n : ℕ}

def vb (n j : ℕ) : ℕ := 3 + 2 * n + j * n
def cb (n K j : ℕ) : ℕ := 3 + 29 * n + j * K
def upB (n K : ℕ) : ℕ := 3 + 29 * n + 8 * K
def tbl0 (n K b : ℕ) : ℕ := upB n K + 2 * b + 8

def ArrF (m : ℕ → ℤ) (base : ℕ) (f : Fin n → ℤ) : Prop := ∀ v : Fin n, m (base + v) = f v

def ArrP (m : ℕ → ℤ) (base : ℕ) (p : Fin n → Prop) (f : Fin n → ℤ) : Prop :=
  ∀ v : Fin n, p v → m (base + v) = f v

def ArrC (m : ℕ → ℤ) (base K : ℕ) (f : ℕ → ℤ) : Prop :=
  ∀ C, 1 ≤ C → C < K → m (base + C) = f C

def Frame (m m' : ℕ → ℤ) (W : List (ℕ × ℕ)) : Prop :=
  ∀ a, (∀ w ∈ W, a < w.1 ∨ w.1 + w.2 ≤ a) → m' a = m a

structure Ok (lim : Limits) (n K b p q d : ℕ) : Prop where
  hK : K = 8 * bigM n
  hword : ((2 ^ 20 * (n + q + 2) ^ 4 + 4 * lim.space : ℕ) : ℤ) ≤ lim.word
  hspace : tbl0 n K b ≤ lim.space
  hdepth : d + 4 * n + 64 ≤ lim.depth
  hb : 4 ≤ b
  hbq : 2 ^ b ≤ 2048 * q
  hp : 0 < p
  hpq : p < q

def stdArgs (n K b p q : ℕ) : List ℤ := [n, K, b, p, q]

def InputAt (m : ℕ → ℤ) (J : Rep ℤ n) (p q : ℕ) : Prop :=
  m 0 = n ∧ m 1 = p ∧ m 2 = q ∧ (∀ v : Fin n, m (3 + v) = J.l v) ∧
    ∀ v : Fin n, m (3 + n + v) = J.r v

def iB : ℕ := 1
def iPow : ℕ := 2
def iM : ℕ := 3
def iRank : ℕ := 4
def iDeg : ℕ := 5
def iVert : ℕ := 6
def iShift : ℕ := 7
def iRound : ℕ := 8
def iCells : ℕ := 9
def iAnchor : ℕ := 10
def iGroups : ℕ := 11
def iW : ℕ := 12

def iDP : ℕ := 13
def iArgmax : ℕ := 30

def iRecon : ℕ := 31
def iOutCut : ℕ := 40
def iArgBis : ℕ := 41
def iBisOut : ℕ := 42

def SpecB (P : Program) : Prop := ∃ body, P[iB]? = some body ∧
  ∀ (lim : Limits) (d p q : ℕ) (mem : ℕ → ℤ), 0 < p → p < q →
    ((1000 * q : ℕ) : ℤ) ≤ lim.word →
    Ends lim P d body ⟨frame [p, q], mem⟩ (bOf p q * 20 + 30)
      (fun σ' => σ'.loc 0 = bOf p q ∧ σ'.mem = mem)

def SpecM (P : Program) : Prop := ∃ body, P[iM]? = some body ∧
  ∀ (lim : Limits) (d n : ℕ) (mem : ℕ → ℤ), ((8 * n + 8 : ℕ) : ℤ) ≤ lim.word →
    Ends lim P d body ⟨frame [n], mem⟩ (20 * n + 30)
      (fun σ' => σ'.loc 0 = bigM n ∧ σ'.mem = mem)

def SpecRank (P : Program) : Prop := ∃ body, P[iRank]? = some body ∧
  ∀ (lim : Limits) (d n K b p q : ℕ) (J : Rep ℤ n) (mem : ℕ → ℤ), Ok lim n K b p q d →
    (∀ v : Fin n, mem (3 + v) = J.l v) → (∀ v : Fin n, mem (3 + n + v) = J.r v) →
    Ends lim P d body ⟨frame (stdArgs n K b p q), mem⟩ (300 * (n + 1) ^ 2)
      (fun σ' => ArrF σ'.mem (vb n 0) (fun v => (rkL J v : ℤ)) ∧
        ArrF σ'.mem (vb n 1) (fun v => (rkR J v : ℤ)) ∧ Frame mem σ'.mem [(vb n 0, 2 * n)])

def SpecDeg (P : Program) : Prop := ∃ body, P[iDeg]? = some body ∧
  ∀ (lim : Limits) (d n K b p q : ℕ) (ρ : RankRep n) (mem : ℕ → ℤ), Ok lim n K b p q d →
    ArrF mem (vb n 0) (fun v => (ρ.l v : ℤ)) → ArrF mem (vb n 1) (fun v => (ρ.r v : ℤ)) →
    Ends lim P d body ⟨frame (stdArgs n K b p q), mem⟩ (300 * (n + 1) ^ 2)
      (fun σ' => σ'.loc 0 = ((∑ v, ρ.graph.degree v : ℕ) : ℤ) ∧
        ArrF σ'.mem (vb n 2) (fun v => (ρ.graph.degree v : ℤ)) ∧ Frame mem σ'.mem [(vb n 2, n)])

def SpecVert (P : Program) : Prop := ∃ body, P[iVert]? = some body ∧
  ∀ (lim : Limits) (d n K b p q : ℕ) (ρ : RankRep n) (mem : ℕ → ℤ), Ok lim n K b p q d →
    ArrF mem (vb n 0) (fun v => (ρ.l v : ℤ)) → ArrF mem (vb n 1) (fun v => (ρ.r v : ℤ)) →
    Ends lim P d body ⟨frame (stdArgs n K b p q), mem⟩ (300 * (n + 1) ^ 2)
      (fun σ' => ArrF σ'.mem (vb n 3) (fun v => (rankLen ⟨ρ, b, 0⟩ v : ℤ)) ∧
        ArrF σ'.mem (vb n 4) (fun v => (scale ⟨ρ, b, 0⟩ v : ℤ)) ∧
        ArrF σ'.mem (vb n 5) (fun v => (homeLen ⟨ρ, b, 0⟩ v : ℤ)) ∧
        ArrF σ'.mem (vb n 6) (fun v => (roundUnit ⟨ρ, b, 0⟩ v : ℤ)) ∧
        Frame mem σ'.mem [(vb n 3, 4 * n)])

def SpecShift (P : Program) : Prop := ∃ body, P[iShift]? = some body ∧
  ∀ (lim : Limits) (d n K b p q : ℕ) (ρ : RankRep n) (mem : ℕ → ℤ), Ok lim n K b p q d →
    ArrF mem (vb n 0) (fun v => (ρ.l v : ℤ)) → ArrF mem (vb n 1) (fun v => (ρ.r v : ℤ)) →
    ArrF mem (vb n 2) (fun v => (ρ.graph.degree v : ℤ)) →
    ArrF mem (vb n 3) (fun v => (rankLen ⟨ρ, b, 0⟩ v : ℤ)) →
    ArrF mem (vb n 4) (fun v => (scale ⟨ρ, b, 0⟩ v : ℤ)) →
    ArrF mem (vb n 5) (fun v => (homeLen ⟨ρ, b, 0⟩ v : ℤ)) →
    ArrF mem (vb n 6) (fun v => (roundUnit ⟨ρ, b, 0⟩ v : ℤ)) →
    Ends lim P d body ⟨frame (stdArgs n K b p q ++ [((∑ v, ρ.graph.degree v : ℕ) : ℤ)]), mem⟩
      (3000 * (n + 1) ^ 2)
      (fun σ' => σ'.loc 0 = thetaOf ρ b ∧
        ArrF σ'.mem (vb n 7) (fun v => ((ρ.l v : ℤ) - thetaOf ρ b + 2 * bigM n) %
          (homeLen ⟨ρ, b, 0⟩ v : ℤ)) ∧
        Frame mem σ'.mem [(vb n 7, n)])

def SpecRound (P : Program) : Prop := ∃ body, P[iRound]? = some body ∧
  ∀ (lim : Limits) (d n K b p q : ℕ) (S : Setup n) (mem : ℕ → ℤ), Ok lim n K b p q d →
    S.b = b → S.θ < 2 * bigM n →
    ArrF mem (vb n 0) (fun v => (S.ρ.l v : ℤ)) → ArrF mem (vb n 1) (fun v => (S.ρ.r v : ℤ)) →
    ArrF mem (vb n 3) (fun v => (rankLen S v : ℤ)) →
    ArrF mem (vb n 4) (fun v => (scale S v : ℤ)) →
    ArrF mem (vb n 5) (fun v => (homeLen S v : ℤ)) →
    ArrF mem (vb n 6) (fun v => (roundUnit S v : ℤ)) →
    ArrF mem (vb n 7) (fun v => ((S.ρ.l v : ℤ) - S.θ + 2 * bigM n) % (homeLen S v : ℤ)) →
    Ends lim P d body ⟨frame (stdArgs n K b p q ++ [(S.θ : ℤ)]), mem⟩ (1000 * (n + 1) ^ 2)
      (fun σ' => ArrF σ'.mem (vb n 8) (fun v => bit (Rejected S v)) ∧
        ArrF σ'.mem (vb n 9) (fun v => A S v) ∧ ArrF σ'.mem (vb n 10) (fun v => B S v) ∧
        Frame mem σ'.mem [(vb n 8, 3 * n)])

def SpecCells (P : Program) : Prop := ∃ body, P[iCells]? = some body ∧
  ∀ (lim : Limits) (d n K b p q : ℕ) (mem : ℕ → ℤ), Ok lim n K b p q d →
    Ends lim P d body ⟨frame (stdArgs n K b p q), mem⟩ (1000 * (n + 1) ^ 2)
      (fun σ' => ArrC σ'.mem (cb n K 0) K (fun C => cellLo n C) ∧
        ArrC σ'.mem (cb n K 1) K (fun C => (cellLen n C : ℤ)) ∧
        ArrC σ'.mem (cb n K 2) K (fun C => (cellDepth C : ℤ)) ∧
        ArrC σ'.mem (cb n K 3) K (fun C => ((C / 2 : ℕ) : ℤ)) ∧
        Frame mem σ'.mem [(cb n K 0, 4 * K)])

def SpecAnchor (P : Program) : Prop := ∃ body, P[iAnchor]? = some body ∧
  ∀ (lim : Limits) (d n K b p q : ℕ) (S : Setup n) (mem : ℕ → ℤ), Ok lim n K b p q d →
    S.b = b → S.θ < 2 * bigM n →
    ArrF mem (vb n 0) (fun v => (S.ρ.l v : ℤ)) → ArrF mem (vb n 1) (fun v => (S.ρ.r v : ℤ)) →
    ArrF mem (vb n 3) (fun v => (rankLen S v : ℤ)) →
    ArrF mem (vb n 4) (fun v => (scale S v : ℤ)) →
    ArrF mem (vb n 5) (fun v => (homeLen S v : ℤ)) →
    ArrF mem (vb n 6) (fun v => (roundUnit S v : ℤ)) →
    ArrF mem (vb n 8) (fun v => bit (Rejected S v)) →
    ArrF mem (vb n 9) (fun v => A S v) → ArrF mem (vb n 10) (fun v => B S v) →
    ArrC mem (cb n K 0) K (fun C => cellLo n C) →
    ArrC mem (cb n K 1) K (fun C => (cellLen n C : ℤ)) →
    ArrC mem (cb n K 2) K (fun C => (cellDepth C : ℤ)) →
    ArrC mem (cb n K 3) K (fun C => ((C / 2 : ℕ) : ℤ)) →
    Ends lim P d body ⟨frame (stdArgs n K b p q ++ [(S.θ : ℤ)]), mem⟩ (1000 * (n + 1) ^ 2)
      (fun σ' => ArrF σ'.mem (vb n 11) (fun v => if Rejected S v then 0 else (anchor S v : ℤ)) ∧
        Frame mem σ'.mem [(vb n 11, n)])

def SpecGroups (P : Program) : Prop := ∃ body, P[iGroups]? = some body ∧
  ∀ (lim : Limits) (d n K b p q : ℕ) (S : Setup n) (mem : ℕ → ℤ), Ok lim n K b p q d →
    S.b = b → S.θ < 2 * bigM n →
    ArrF mem (vb n 4) (fun v => (scale S v : ℤ)) →
    ArrF mem (vb n 8) (fun v => bit (Rejected S v)) →
    ArrF mem (vb n 9) (fun v => A S v) → ArrF mem (vb n 10) (fun v => B S v) →
    ArrF mem (vb n 11) (fun v => if Rejected S v then 0 else (anchor S v : ℤ)) →
    Ends lim P d body ⟨frame (stdArgs n K b p q), mem⟩ (1000 * (n + 1) ^ 2)
      (fun σ' => ArrP σ'.mem (vb n 12) (fun v => ¬ Rejected S v) (fun v => ((rep S v : ℕ) : ℤ)) ∧
        ArrP σ'.mem (vb n 13) (fun v => ¬ Rejected S v) (fun v => (gsize S v : ℤ)) ∧
        ArrP σ'.mem (vb n 14) (fun g => g ∈ groups S) (fun g => (delta S (gam p q) g : ℤ)) ∧
        ArrP σ'.mem (vb n 15) (fun g => g ∈ groups S) (fun g => ((Dset S (gam p q) g).card : ℤ)) ∧
        Frame mem σ'.mem [(vb n 12, 4 * n)])

def SpecW (P : Program) : Prop := ∃ body, P[iW]? = some body ∧
  ∀ (lim : Limits) (d n K b p q : ℕ) (S : Setup n) (mem : ℕ → ℤ), Ok lim n K b p q d →
    S.b = b → S.θ < 2 * bigM n →
    ArrF mem (vb n 8) (fun v => bit (Rejected S v)) →
    ArrF mem (vb n 11) (fun v => if Rejected S v then 0 else (anchor S v : ℤ)) →
    Ends lim P d body ⟨frame (stdArgs n K b p q), mem⟩ (1000 * (n + 1) ^ 2)
      (fun σ' => ArrC σ'.mem (cb n K 5) K (fun C => (W S C : ℤ)) ∧
        Frame mem σ'.mem [(cb n K 4, 2 * K)])

structure StructMem (m : ℕ → ℤ) (n K : ℕ) (S : Setup n) (p q : ℕ) : Prop where
  rl : ArrF m (vb n 0) (fun v => (S.ρ.l v : ℤ))
  rr : ArrF m (vb n 1) (fun v => (S.ρ.r v : ℤ))
  deg : ArrF m (vb n 2) (fun v => (S.ρ.graph.degree v : ℤ))
  len : ArrF m (vb n 3) (fun v => (rankLen S v : ℤ))
  sc : ArrF m (vb n 4) (fun v => (scale S v : ℤ))
  hd : ArrF m (vb n 5) (fun v => (homeLen S v : ℤ))
  hu : ArrF m (vb n 6) (fun v => (roundUnit S v : ℤ))
  rej : ArrF m (vb n 8) (fun v => bit (Rejected S v))
  aa : ArrF m (vb n 9) (fun v => A S v)
  bb : ArrF m (vb n 10) (fun v => B S v)
  anc : ArrF m (vb n 11) (fun v => if Rejected S v then 0 else (anchor S v : ℤ))
  rep : ArrP m (vb n 12) (fun v => ¬ Rejected S v) (fun v => ((rep S v : ℕ) : ℤ))
  gsz : ArrP m (vb n 13) (fun v => ¬ Rejected S v) (fun v => (gsize S v : ℤ))
  dlt : ArrP m (vb n 14) (fun g => g ∈ groups S) (fun g => (delta S (gam p q) g : ℤ))
  crd : ArrP m (vb n 15) (fun g => g ∈ groups S) (fun g => ((Dset S (gam p q) g).card : ℤ))
  clo : ArrC m (cb n K 0) K (fun C => cellLo n C)
  clen : ArrC m (cb n K 1) K (fun C => (cellLen n C : ℤ))
  cdep : ArrC m (cb n K 2) K (fun C => (cellDepth C : ℤ))
  cpar : ArrC m (cb n K 3) K (fun C => ((C / 2 : ℕ) : ℤ))
  wc : ArrC m (cb n K 5) K (fun C => (W S C : ℤ))

def TablesMem (m : ℕ → ℤ) (n K b : ℕ) (S : Setup n) (γ : ℝ) : Prop :=
  ∀ C, 1 ≤ C → C < K →
    tbl0 n K b ≤ (m (cb n K 6 + C)).toNat ∧ 0 ≤ m (cb n K 6 + C) ∧
    (m (cb n K 6 + C)).toNat + nRows S γ C * (W S C + 1) ≤ tbl0 n K b + tableTotal S γ ∧
    ∀ x : Fin n → ℕ, IsBoundary S γ C x → ∀ t ≤ W S C,
      m ((m (cb n K 6 + C)).toNat + tidx S γ C x * (W S C + 1) + t) = enc (F S γ C x t)

structure DPFacts (S : Setup n) (γ : ℝ) : Prop where
  hlam : ∀ C, IsCell n C → (own S C).card + (recent S C).card ≤ bigLam S.b
  hom : ∀ g ∈ groups S, (Dset S γ g).card ≤ omegaOf γ
  hww : ∑ C ∈ Finset.Ico 1 (4 * bigM n), W S (2 * C) * W S (2 * C + 1) ≤ n ^ 2

noncomputable def costDP (n b : ℕ) (γ : ℝ) : ℕ :=
  10 ^ 7 * omegaOf γ ^ bigLam b * (bigLam b + 1) ^ 2 * (n + 1) ^ 2 + 10 ^ 4 * (n + b + 1) ^ 2

def SpecDP (P : Program) : Prop := ∃ body, P[iDP]? = some body ∧
  ∀ (lim : Limits) (d n K b p q : ℕ) (S : Setup n) (mem : ℕ → ℤ), Ok lim n K b p q d →
    S.b = b → S.θ < 2 * bigM n → DPFacts S (gam p q) →
    tbl0 n K b + tableTotal S (gam p q) ≤ lim.space →
    StructMem mem n K S p q →
    Ends lim P d body ⟨frame (stdArgs n K b p q), mem⟩ (costDP n b (gam p q))
      (fun σ' => TablesMem σ'.mem n K b S (gam p q) ∧
        Frame mem σ'.mem [(vb n 16, 8 * n), (upB n K, 2 * b + 8), (cb n K 6, K),
          (tbl0 n K b, tableTotal S (gam p q))])

def SpecArgmax (P : Program) : Prop := ∃ body, P[iArgmax]? = some body ∧
  ∀ (lim : Limits) (d n K b p q : ℕ) (S : Setup n) (mem : ℕ → ℤ), Ok lim n K b p q d →
    S.b = b → S.θ < 2 * bigM n → tbl0 n K b + tableTotal S (gam p q) ≤ lim.space →
    StructMem mem n K S p q → TablesMem mem n K b S (gam p q) →
    Ends lim P d body ⟨frame (stdArgs n K b p q), mem⟩ (100 * (n + 1) ^ 2)
      (fun σ' => ∃ t : ℕ, σ'.loc 0 = t ∧ t ≤ W S 1 ∧ F S (gam p q) 1 (fun _ => 0) t ≠ ⊥ ∧
        (∀ t' ≤ W S 1, F S (gam p q) 1 (fun _ => 0) t' ≤ F S (gam p q) 1 (fun _ => 0) t) ∧
        σ'.mem = mem)

def SpecRecon (P : Program) : Prop := ∃ body, P[iRecon]? = some body ∧
  ∀ (lim : Limits) (d n K b p q : ℕ) (S : Setup n) (mem : ℕ → ℤ) (t : ℕ), Ok lim n K b p q d →
    S.b = b → S.θ < 2 * bigM n → DPFacts S (gam p q) →
    tbl0 n K b + tableTotal S (gam p q) ≤ lim.space →
    StructMem mem n K S p q → TablesMem mem n K b S (gam p q) →
    t ≤ W S 1 → F S (gam p q) 1 (fun _ => 0) t ≠ ⊥ →
    Ends lim P d body ⟨frame (stdArgs n K b p q ++ [(t : ℤ)]), mem⟩ (costDP n b (gam p q))
      (fun σ' => ∃ (y : Fin n → ℕ) (ts : ℕ → ℕ), ts 1 = t ∧ Consist S (gam p q) y ts ∧
        ArrP σ'.mem (vb n 16) (fun g => g ∈ groups S) (fun g => (y g : ℤ)) ∧
        Frame mem σ'.mem [(vb n 16, 8 * n), (upB n K, 2 * b + 8), (cb n K 7, K)])

def SpecOutCut (P : Program) : Prop := ∃ body, P[iOutCut]? = some body ∧
  ∀ (lim : Limits) (d n K b p q : ℕ) (S : Setup n) (mem : ℕ → ℤ) (y : Fin n → ℕ),
    Ok lim n K b p q d → S.b = b → S.θ < 2 * bigM n →
    StructMem mem n K S p q →
    ArrP mem (vb n 16) (fun g => g ∈ groups S) (fun g => (y g : ℤ)) →
    Ends lim P d body ⟨frame (stdArgs n K b p q), mem⟩ (100 * (n + 1) ^ 2)
      (fun σ' => σ'.loc 0 = (vb n 25 : ℤ) ∧
        ArrF σ'.mem (vb n 25) (fun v => bit (v ∈ chosenSet S y)) ∧
        Frame mem σ'.mem [(vb n 24, 2 * n)])

def SpecArgBis (P : Program) : Prop := ∃ body, P[iArgBis]? = some body ∧
  ∀ (lim : Limits) (d n K b p q : ℕ) (S : Setup n) (mem : ℕ → ℤ), Ok lim n K b p q d →
    S.b = b → S.θ < 2 * bigM n → tbl0 n K b + tableTotal S (gam p q) ≤ lim.space →
    StructMem mem n K S p q → TablesMem mem n K b S (gam p q) →
    (∃ t ≤ W S 1, Eligible S p q t ∧ F S (gam p q) 1 (fun _ => 0) t ≠ ⊥) →
    Ends lim P d body ⟨frame (stdArgs n K b p q), mem⟩ (100 * (n + 1) ^ 2)
      (fun σ' => ∃ t : ℕ, σ'.loc 0 = t ∧ t ≤ W S 1 ∧ Eligible S p q t ∧
        F S (gam p q) 1 (fun _ => 0) t ≠ ⊥ ∧
        (∀ t' ≤ W S 1, Eligible S p q t' →
          F S (gam p q) 1 (fun _ => 0) t' ≤ F S (gam p q) 1 (fun _ => 0) t) ∧
        σ'.mem = mem)

def SpecBisOut (P : Program) : Prop := ∃ body, P[iBisOut]? = some body ∧
  ∀ (lim : Limits) (d n K b p q : ℕ) (S : Setup n) (mem : ℕ → ℤ) (y : Fin n → ℕ) (t : ℕ),
    Ok lim n K b p q d → S.b = b → S.θ < 2 * bigM n →
    StructMem mem n K S p q →
    ArrP mem (vb n 16) (fun g => g ∈ groups S) (fun g => (y g : ℤ)) →
    (chosenSet S y).card = t →
    Ends lim P d body ⟨frame (stdArgs n K b p q ++ [(t : ℤ)]), mem⟩ (1000 * (n + 1) ^ 2)
      (fun σ' => σ'.loc 0 = (vb n 25 : ℤ) ∧
        ∃ X : Finset (Fin n), ArrF σ'.mem (vb n 25) (fun v => bit (v ∈ X)) ∧
          Adjusted S.ρ.graph (chosenSet S y ∪ firstRej S (zStar S t)) X ∧
          Frame mem σ'.mem [(vb n 24, 3 * n)])

end IntervalMaxCutEPTAS.Impl
end

section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IntervalMaxCutEPTAS.Impl

open IntervalMaxCutEPTAS.Scheme Light Classical

variable {n : ℕ}

def iLists : ℕ := 14
def iLoc : ℕ := 15
def iHorner : ℕ := 16

def lensB (n K b : ℕ) : ℕ := upB n K + 2 * b + 2

def ArrL (m : ℕ → ℤ) (base : ℕ) (L : List (Fin n)) : Prop :=
  ∀ i (h : i < L.length), m (base + i) = ((L[i] : Fin n) : ℕ)

noncomputable def onList (S : Setup n) (C C' : ℕ) : List (Fin n) :=
  (old S C' \ old S C).sort (· ≤ ·)

def SpecLists (P : Program) : Prop := ∃ body, P[iLists]? = some body ∧
  ∀ (lim : Limits) (d n K b p q : ℕ) (S : Setup n) (mem : ℕ → ℤ) (C : ℕ), Ok lim n K b p q d →
    S.b = b → S.θ < 2 * bigM n → StructMem mem n K S p q → 1 ≤ C → C < K →
    Ends lim P d body ⟨frame (stdArgs n K b p q ++ [(C : ℤ)]), mem⟩ (500 * (n + b + 1))
      (fun σ' => ArrL σ'.mem (vb n 18) (ownList S C) ∧ ArrL σ'.mem (vb n 19) (recList S C) ∧
        σ'.mem (lensB n K b) = (ownList S C).length ∧
        σ'.mem (lensB n K b + 1) = (recList S C).length ∧
        (¬ IsLeaf n C →
          ArrL σ'.mem (vb n 20) (recList S (2 * C)) ∧ ArrL σ'.mem (vb n 21) (recList S (2 * C + 1)) ∧
          ArrL σ'.mem (vb n 22) (onList S C (2 * C)) ∧
          ArrL σ'.mem (vb n 23) (onList S C (2 * C + 1)) ∧
          σ'.mem (lensB n K b + 2) = (recList S (2 * C)).length ∧
          σ'.mem (lensB n K b + 3) = (recList S (2 * C + 1)).length ∧
          σ'.mem (lensB n K b + 4) = (onList S C (2 * C)).length ∧
          σ'.mem (lensB n K b + 5) = (onList S C (2 * C + 1)).length) ∧
        Frame mem σ'.mem [(vb n 18, 6 * n), (upB n K, 2 * b + 8)])

def SpecLoc (P : Program) : Prop := ∃ body, P[iLoc]? = some body ∧
  ∀ (lim : Limits) (d n K b p q : ℕ) (S : Setup n) (mem : ℕ → ℤ) (C : ℕ) (w : Fin n → ℕ),
    Ok lim n K b p q d → S.b = b → S.θ < 2 * bigM n → StructMem mem n K S p q →
    1 ≤ C → C < K →
    ArrL mem (vb n 18) (ownList S C) → ArrL mem (vb n 19) (recList S C) →
    mem (lensB n K b) = (ownList S C).length → mem (lensB n K b + 1) = (recList S C).length →
    (∀ g ∈ own S C ∪ recent S C, mem (vb n 16 + g) = w g ∧ w g ≤ gsize S g) →
    Ends lim P d body ⟨frame (stdArgs n K b p q ++ [(C : ℤ)]), mem⟩
      (100 * ((own S C).card + (recent S C).card + 1) ^ 2)
      (fun σ' => σ'.loc 0 = Loc S C w w ∧ σ'.mem = mem)

def SpecHorner (P : Program) : Prop := ∃ body, P[iHorner]? = some body ∧
  ∀ (lim : Limits) (d n K b p q : ℕ) (S : Setup n) (mem : ℕ → ℤ) (base : ℕ) (L : List (Fin n))
    (x : Fin n → ℕ),
    Ok lim n K b p q d → S.b = b → S.θ < 2 * bigM n → StructMem mem n K S p q →
    ArrL mem base L → base + L.length ≤ lim.space →
    (∀ g ∈ L, g ∈ groups S ∧ mem (vb n 17 + g) = ddig S (gam p q) g (x g) ∧
      x g ∈ Dset S (gam p q) g) →
    (L.map (fun g => (Dset S (gam p q) g).card)).prod ≤ lim.space →
    Ends lim P d body ⟨frame (stdArgs n K b p q ++ [(base : ℤ), (L.length : ℤ)]), mem⟩
      (50 * (L.length + 1))
      (fun σ' => σ'.loc 0 = idxOf S (gam p q) L x ∧ σ'.mem = mem)

end IntervalMaxCutEPTAS.Impl
end

section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IntervalMaxCutEPTAS.Impl

open IntervalMaxCutEPTAS.Scheme Light Classical

variable {n : ℕ}

def SpecListsG (P : Program) : Prop := ∃ body, P[iLists]? = some body ∧
  ∀ (lim : Limits) (d d0 n K b p q : ℕ) (S : Setup n) (mem : ℕ → ℤ) (C : ℕ), Ok lim n K b p q d0 →
    S.b = b → S.θ < 2 * bigM n → StructMem mem n K S p q → 1 ≤ C → C < K →
    Ends lim P d body ⟨frame (stdArgs n K b p q ++ [(C : ℤ)]), mem⟩ (500 * (n + b + 1))
      (fun σ' => ArrL σ'.mem (vb n 18) (ownList S C) ∧ ArrL σ'.mem (vb n 19) (recList S C) ∧
        σ'.mem (lensB n K b) = (ownList S C).length ∧
        σ'.mem (lensB n K b + 1) = (recList S C).length ∧
        (¬ IsLeaf n C →
          ArrL σ'.mem (vb n 20) (recList S (2 * C)) ∧ ArrL σ'.mem (vb n 21) (recList S (2 * C + 1)) ∧
          ArrL σ'.mem (vb n 22) (onList S C (2 * C)) ∧
          ArrL σ'.mem (vb n 23) (onList S C (2 * C + 1)) ∧
          σ'.mem (lensB n K b + 2) = (recList S (2 * C)).length ∧
          σ'.mem (lensB n K b + 3) = (recList S (2 * C + 1)).length ∧
          σ'.mem (lensB n K b + 4) = (onList S C (2 * C)).length ∧
          σ'.mem (lensB n K b + 5) = (onList S C (2 * C + 1)).length) ∧
        Frame mem σ'.mem [(vb n 18, 6 * n), (upB n K, 2 * b + 8)])

def SpecLocG (P : Program) : Prop := ∃ body, P[iLoc]? = some body ∧
  ∀ (lim : Limits) (d d0 n K b p q : ℕ) (S : Setup n) (mem : ℕ → ℤ) (C : ℕ) (w : Fin n → ℕ),
    Ok lim n K b p q d0 → S.b = b → S.θ < 2 * bigM n → StructMem mem n K S p q →
    1 ≤ C → C < K →
    ArrL mem (vb n 18) (ownList S C) → ArrL mem (vb n 19) (recList S C) →
    mem (lensB n K b) = (ownList S C).length → mem (lensB n K b + 1) = (recList S C).length →
    (∀ g ∈ own S C ∪ recent S C, mem (vb n 16 + g) = w g ∧ w g ≤ gsize S g) →
    Ends lim P d body ⟨frame (stdArgs n K b p q ++ [(C : ℤ)]), mem⟩
      (100 * ((own S C).card + (recent S C).card + 1) ^ 2)
      (fun σ' => σ'.loc 0 = Loc S C w w ∧ σ'.mem = mem)

def SpecHornerG (P : Program) : Prop := ∃ body, P[iHorner]? = some body ∧
  ∀ (lim : Limits) (d d0 n K b p q : ℕ) (S : Setup n) (mem : ℕ → ℤ) (base : ℕ) (L : List (Fin n))
    (x : Fin n → ℕ),
    Ok lim n K b p q d0 → S.b = b → S.θ < 2 * bigM n → StructMem mem n K S p q →
    ArrL mem base L → base + L.length ≤ lim.space →
    (∀ g ∈ L, g ∈ groups S ∧ mem (vb n 17 + g) = ddig S (gam p q) g (x g) ∧
      x g ∈ Dset S (gam p q) g) →
    (L.map (fun g => (Dset S (gam p q) g).card)).prod ≤ lim.space →
    Ends lim P d body ⟨frame (stdArgs n K b p q ++ [(base : ℤ), (L.length : ℤ)]), mem⟩
      (50 * (L.length + 1))
      (fun σ' => σ'.loc 0 = idxOf S (gam p q) L x ∧ σ'.mem = mem)

theorem SpecListsG.spec {P : Program} (h : SpecListsG P) : SpecLists P := by
  obtain ⟨body, hb, H⟩ := h
  exact ⟨body, hb, fun lim d n K b p q S mem C hok => H lim d d n K b p q S mem C hok⟩

theorem SpecLocG.spec {P : Program} (h : SpecLocG P) : SpecLoc P := by
  obtain ⟨body, hb, H⟩ := h
  exact ⟨body, hb, fun lim d n K b p q S mem C w hok => H lim d d n K b p q S mem C w hok⟩

theorem SpecHornerG.spec {P : Program} (h : SpecHornerG P) : SpecHorner P := by
  obtain ⟨body, hb, H⟩ := h
  exact ⟨body, hb, fun lim d n K b p q S mem base L x hok => H lim d d n K b p q S mem base L x hok⟩

end IntervalMaxCutEPTAS.Impl
end


