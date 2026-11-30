-- Prove2me | Definitions.hex_bb.hex_cc.Def_WSR_Base
-- name    : WSR_Base
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T22:25:03.115755+00:00
-- url     : https://prove2.me/theorems/bbcc3c56-8880-554a-b53b-b3f2c718ddcd
-- title:
--   Two-master roommates: kernel, batch and self-reduction library
-- statement:
--   Library unit for the formalization of Theorem 1.1 (weakly stable roommates with two master lists and personal caps).
--
--   It contains:
--
--   1. proof rules (Hoare-style, with explicit step budgets) for the costed `Light` language;
--   2. the integer-tier kernel program specification $\mathrm{KMandOK}$, $\mathrm{KOptOK}$ and its correctness: for a kernel $K$ whose ranks lie in $[0,R)$,
--   $$\mathrm{KOptOK}(K,R) \iff \exists M,\ \mathrm{KSolution}(K,M);$$
--   3. an explicit, program-facing restatement $\mathrm{ABatchE}$ of the batch arc of Appendix B, proved equivalent to the captain's `BatchArc` on dense instances;
--   4. the memory layout and procedure specifications of the decision/construction program;
--   5. the self-reduction facts: an embedded residual instance (removed identities at the bottom rank with bottom cap) is solvable iff the original instance has a solution extending the fixed pairs.
--
--   This unit is a reusable support library; it states no new open problem.
-- source:
--   STOC 2027 #225, Appendix A (kernel, pp. 9-12) and Appendix B (batch graph, pp. 12-18)

import Definitions.hex_0f.hex_0f.Def_APSPSource_ThreeSumApsp_Lang_Logic
import Mathlib
import Definitions.hex_0a.hex_41.Def_TwoMasterRoommates_Capped_Batch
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
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR
open TwoMasterRoommates.Capped
section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
structure KSt (ι : Type) where
  t : ℤ
  e : Option ι
  k : ℕ
noncomputable def nA (K : Kernel ι ℤ) : ℕ := (Finset.univ.filter fun x => K.kind x = .active).card
noncomputable def nT (K : Kernel ι ℤ) : ℕ := (Finset.univ.filter fun x => K.kind x = .token).card
noncomputable def nO (K : Kernel ι ℤ) : ℕ := (Finset.univ.filter fun x => K.kind x = .optional).card
noncomputable def KK (K : Kernel ι ℤ) : ℕ := (nA K - nT K) / 2
def dz (K : Kernel ι ℤ) (w : ι) : WithTop ℤ := min (K.c w) (K.r w)
noncomputable def S0 (K : Kernel ι ℤ) (τ : ℤ) : ℤ :=
  ((Finset.univ.filter fun x => K.kind x = .token ∧ K.r x ≤ τ).card : ℤ) -
  ((Finset.univ.filter fun w => K.kind w = .active ∧ dz K w ≤ (τ : WithTop ℤ)).card : ℤ)
noncomputable def Delta (K : Kernel ι ℤ) (t : ℤ) (v : ι) (τ : ℤ) : ℤ :=
  1 + (if K.kind v = .active ∧ dz K v ≤ (τ : WithTop ℤ) then 1 else 0) -
  ((Finset.univ.filter fun w => K.kind w = .active ∧ t < K.r w ∧ K.r w < K.r v ∧
      min (K.c w) (t : WithTop ℤ) ≤ (τ : WithTop ℤ) ∧ (τ : WithTop ℤ) < dz K w).card : ℤ)
noncomputable def rest (K : Kernel ι ℤ) (t : ℤ) (e u : Option ι) : Finset ι :=
  Finset.univ.filter fun w => K.kind w = .active ∧ K.r w = t ∧ e ≠ some w ∧ u ≠ some w
def TierOK (K : Kernel ι ℤ) (t : ℤ) (e u : Option ι) (jj : ℕ) : Prop :=
  (∀ w ∈ rest K t e u, K.c w < (t : WithTop ℤ) → K.marked w = true) ∧
  ((rest K t e u).filter fun w => K.marked w = false ∧ (t : WithTop ℤ) ≤ K.c w).card ≤ 2 * jj ∧
  2 * jj ≤ ((rest K t e u).filter fun w => (t : WithTop ℤ) ≤ K.c w).card
def JumpOK (K : Kernel ι ℤ) (t : ℤ) (e : Option ι) (k0 : ℕ) (u v : ι) : Prop :=
  v ≠ u ∧ e ≠ some v ∧ K.kind v ≠ .optional ∧ t < K.r v ∧
  (K.kind v = .token → K.marked u = true) ∧
  (K.r v : WithTop ℤ) ≤ K.c u ∧
  (K.kind v = .active → (t : WithTop ℤ) ≤ K.c v) ∧
  (∀ w, K.kind w = .active → t < K.r w → K.r w < K.r v → K.marked w = true) ∧
  k0 + (if K.kind v = .active then 1 else 0) ≤ KK K ∧
  ∀ τ : ℤ, t ≤ τ → τ < K.r v → 0 ≤ S0 K τ + 2 * (k0 : ℤ) + Delta K t v τ
inductive KReach (K : Kernel ι ℤ) (R : ℤ) : KSt ι → Prop
  | init : 0 ≤ S0 K (-1) → KReach K R ⟨0, none, 0⟩
  | next {t : ℤ} {e : Option ι} {k jj : ℕ} : KReach K R ⟨t, e, k⟩ → TierOK K t e none jj →
      k + jj ≤ KK K → 0 ≤ S0 K t + 2 * ((k + jj : ℕ) : ℤ) → t + 1 < R →
      KReach K R ⟨t + 1, none, k + jj⟩
  | jump {t : ℤ} {e : Option ι} {k jj : ℕ} {u v : ι} : KReach K R ⟨t, e, k⟩ →
      K.kind u = .active → K.r u = t → e ≠ some u → TierOK K t e (some u) jj →
      JumpOK K t e (k + jj) u v →
      KReach K R ⟨K.r v, some v, k + jj + (if K.kind v = .active then 1 else 0)⟩
def KAccept (K : Kernel ι ℤ) (R : ℤ) : Prop :=
  ∃ (e : Option ι) (k jj : ℕ), KReach K R ⟨R - 1, e, k⟩ ∧ TierOK K (R - 1) e none jj ∧
    k + jj = KK K ∧ 0 ≤ S0 K (R - 1) + 2 * ((k + jj : ℕ) : ℤ)
def KMandOK (K : Kernel ι ℤ) (R : ℤ) : Prop :=
  (nA K = 0 ∧ nT K = 0) ∨ (nT K ≤ nA K ∧ Even (nA K - nT K) ∧ KAccept K R)
def KSolM (K : Kernel ι ℤ) (M : ι → ι) : Prop :=
  (∀ x, K.kind x = .optional → M x = x) ∧
  (∀ x, K.kind x ≠ .optional → M (M x) = x ∧ M x ≠ x ∧ K.kind (M x) ≠ .optional) ∧
  (∀ v, K.kind v ≠ .optional → KPermitted K v (M v)) ∧
  (∀ w, K.kind w = .active → (K.r (M w) : WithTop ℤ) ≤ K.c w) ∧
  ∀ u v, u ≠ v → K.kind u = .active → K.kind v = .active →
    ¬ (K.r v < K.r (M u) ∧ K.r u < K.r (M v))
end
section
variable {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
noncomputable def pos (K : Kernel ι ℤ) (y : ι) : ℕ :=
  (Finset.univ.filter fun y' => K.kind y' = .optional ∧ (K.r y' < K.r y ∨ (K.r y' = K.r y ∧ y' < y))).card
noncomputable def prefK (K : Kernel ι ℤ) (ℓ : ℕ) : Kernel ι ℤ :=
  { K with kind := fun y => if K.kind y = .optional ∧ pos K y < ℓ then .token else K.kind y }
def KOptOK (K : Kernel ι ℤ) (R : ℤ) : Prop :=
  ∃ ℓ ≤ nO K, Even (nO K - ℓ) ∧ KMandOK (prefK K ℓ) R
end
end WSR
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR
open TwoMasterRoommates.Capped
variable {n : ℕ}
def onO (x : Fin n) : Option (ActualEdge n) → Bool
  | none => false
  | some e => decide (x = e.1 ∨ x = e.2)
def inVB (L : List (Option (ActualEdge n))) (x : Fin n) : Bool := L.any (onO x)
def mateL : List (Option (ActualEdge n)) → Fin n → Fin n
  | [], x => x
  | (none :: L), x => mateL L x
  | (some e :: L), x => if x = e.1 then e.2 else if x = e.2 then e.1 else mateL L x
def slots (s : BatchState n) (teb tz hl ht : Option (ActualEdge n)) : List (Option (ActualEdge n)) :=
  [s.ea, s.eb, s.z, teb, tz, hl, ht]
def inSlots (s : BatchState n) : List (Option (ActualEdge n)) := [s.ea, s.eb, s.z]
def outSlots (s : BatchState n) (teb tz : Option (ActualEdge n)) : List (Option (ActualEdge n)) :=
  [teb, s.eb, tz]
def freeB (F : Instance ℤ n) (s : BatchState n) (x : Fin n) : Bool :=
  decide (((F.b x = s.j ∧ s.i < F.a x) ∨ (s.i < F.a x ∧ s.j < F.b x)) ∧ x ∉ s.h) &&
    !inVB (inSlots s) x
def shapeO (o : Option (ActualEdge n)) (p : Fin n → Fin n → Prop) : Prop :=
  ∀ e, o = some e → (p e.1 e.2 ∨ p e.2 e.1)
def inLA (F : Instance ℤ n) (I j : ℤ) (x : Fin n) : Prop := F.isA x = true ∧ F.a x = I ∧ j < F.b x
def inW (F : Instance ℤ n) (s : BatchState n) (I : ℤ) (L : List (Option (ActualEdge n))) (x : Fin n) : Prop :=
  F.isA x = true ∧ ((F.b x = s.j ∧ s.i < F.a x) ∨ (s.i < F.a x ∧ F.a x < I ∧ s.j < F.b x)) ∧ inVB L x = false
def inJ (F : Instance ℤ n) (s : BatchState n) (L : List (Option (ActualEdge n))) (x : Fin n) : Prop :=
  F.isA x = false ∧ F.b x = s.j ∧ s.i < F.a x ∧ x ∉ s.h ∧ inVB L x = false
def inD (F : Instance ℤ n) (s : BatchState n) (I : ℤ) (L : List (Option (ActualEdge n))) (x : Fin n) : Prop :=
  F.isA x = false ∧ s.i < F.a x ∧ F.a x < I ∧ s.j < F.b x ∧ inVB L x = false
instance (F : Instance ℤ n) (I j : ℤ) (x : Fin n) : Decidable (inLA F I j x) := by
  unfold inLA; infer_instance
instance (F : Instance ℤ n) (s : BatchState n) (I : ℤ) (L : List (Option (ActualEdge n))) (x : Fin n) :
    Decidable (inW F s I L x) := by unfold inW; infer_instance
instance (F : Instance ℤ n) (s : BatchState n) (L : List (Option (ActualEdge n))) (x : Fin n) :
    Decidable (inJ F s L x) := by unfold inJ; infer_instance
instance (F : Instance ℤ n) (s : BatchState n) (I : ℤ) (L : List (Option (ActualEdge n))) (x : Fin n) :
    Decidable (inD F s I L x) := by unfold inD; infer_instance
def QL (F : Instance ℤ n) (L : List (Option (ActualEdge n))) (x : Fin n) : ℤ := F.r x (mateL L x)
def kcap (F : Instance ℤ n) (I : ℤ) (L : List (Option (ActualEdge n))) (w : Fin n) : ℤ :=
  (List.finRange n).foldl
    (fun c f => if inVB L f = true ∧ F.r f w < QL F L f then min c (F.a f) else c)
    (min I ((F.κ w).untopD I))
def actList (F : Instance ℤ n) (s : BatchState n) (I : ℤ) (L : List (Option (ActualEdge n))) :
    List (Fin n) :=
  (List.finRange n).filter fun x => decide (inW F s I L x ∨ inJ F s L x ∨ inD F s I L x)
def bkSize (F : Instance ℤ n) (s : BatchState n) (I : ℤ) (L : List (Option (ActualEdge n))) (q2 : ℕ) : ℕ :=
  (actList F s I L).length + s.q + q2
def bkArr (F : Instance ℤ n) (s : BatchState n) (I : ℤ) (L : List (Option (ActualEdge n))) (q2 : ℕ) :
    Kernel (Fin (bkSize F s I L q2)) ℤ :=
  let A := actList F s I L
  { kind := fun p => if h : p.val < A.length then
        (if inW F s I L (A.get ⟨p.val, h⟩) then .active
         else if inJ F s L (A.get ⟨p.val, h⟩) then .optional else .token)
      else .token
    marked := fun p => if h : p.val < A.length then
        decide (inW F s I L (A.get ⟨p.val, h⟩) ∧ F.b (A.get ⟨p.val, h⟩) = s.j) else false
    r := fun p => if h : p.val < A.length then F.a (A.get ⟨p.val, h⟩) + 1
      else if p.val < A.length + s.q then s.i + 1 else I + 1
    c := fun p => if h : p.val < A.length then
        (if inW F s I L (A.get ⟨p.val, h⟩) then ((kcap F I L (A.get ⟨p.val, h⟩) + 1 : ℤ) : WithTop ℤ) else ⊤)
      else ⊤ }
noncomputable def thE (F : Instance ℤ n) (s : BatchState n) (I : ℤ) (teb tz hl ht : Option (ActualEdge n)) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun x => inLA F I s.j x ∧ inVB (slots s teb tz hl ht) x = true ∧
    inVB (outSlots s teb tz) x = false
noncomputable def succE (s : BatchState n) (F : Instance ℤ n) (I : ℤ) (teb tz hl ht : Option (ActualEdge n))
    (q2 : ℕ) : BatchState n :=
  ⟨!s.orientA, s.j, I, q2, s.eb, teb, tz, thE F s I teb tz hl ht⟩
def ABatchP (F : Instance ℤ n) (s : BatchState n) (I : ℤ) (teb tz hl ht : Option (ActualEdge n))
    (q2 : ℕ) : Prop :=
  let L := slots s teb tz hl ht
  let Lin := inSlots s
  let Lout := outSlots s teb tz
  let Q := QL F L
  StateBounds F s ∧ s.i < I ∧ I ≤ maxRank F.a ∧ q2 ≤ n ∧
  (∀ e, some e ∈ L → e.1 < e.2) ∧
  (∀ e e', some e ∈ L → some e' ∈ L → e ≠ e' →
      e.1 ≠ e'.1 ∧ e.1 ≠ e'.2 ∧ e.2 ≠ e'.1 ∧ e.2 ≠ e'.2) ∧
  (∀ e, some e ∈ L → some e ∈ Lin ∨ (freeB F s e.1 = true ∧ freeB F s e.2 = true)) ∧
  (∀ e, hl = some e → some e ∉ Lin) ∧ (∀ e, ht = some e → some e ∉ Lin) ∧
  shapeO teb (fun u v => F.isA u = true ∧ F.a u ≤ I ∧ I < F.a v) ∧
  shapeO tz (fun u v => F.isA u = true ∧ F.isA v = false ∧ F.a u < I ∧ F.a v = I ∧ s.j < F.b v) ∧
  shapeO hl (fun u v => freeB F s u = true ∧ F.isA u = true ∧ F.a u < I ∧ inLA F I s.j v) ∧
  shapeO ht (fun u v => freeB F s u = true ∧ F.isA u = true ∧ F.a u = I ∧ F.b u = s.j ∧ inLA F I s.j v) ∧
  (∀ x, inVB L x = true → ((Q x : ℤ) : WithTop ℤ) ≤ F.κ x) ∧
  (∀ x, inVB L x = true → freeB F s x = true → F.isA x = false → F.b x = s.j → Q x = s.j) ∧
  (∀ x, inVB L x = true → F.isA x = true → F.a x ≤ I → I < Q x → onO x teb = true) ∧
  (∀ x, inVB L x = true → F.isA x = false → F.b x ≤ s.j → s.j < Q x → onO x s.eb = true) ∧
  (∀ x, inVB L x = true → F.isA x = true → I < F.a x → F.b x ≤ s.j → Q x ≤ I) ∧
  (∀ x, inVB L x = true → F.isA x = false → s.j < F.b x → F.a x ≤ I → s.j < Q x →
      F.a x = I ∧ onO x tz = true) ∧
  (∀ x, inVB L x = true → I < F.a x → s.j < F.b x → (onO x teb || onO x s.eb) = true) ∧
  (∀ x, inVB L x = true → F.isA x = false → F.a x = I → s.j < F.b x → inVB Lout x = true) ∧
  (thE F s I teb tz hl ht).card ≤ 2 ∧
  (∀ x, inVB L x = true → inVB Lout x = false → Q x ≤ (if F.isA x then I else s.j)) ∧
  (∀ y, (inJ F s L y ∨ inD F s I L y) → ((s.j : ℤ) : WithTop ℤ) ≤ F.κ y) ∧
  (∀ y, inLA F I s.j y → inVB L y = false → ((I : ℤ) : WithTop ℤ) ≤ F.κ y) ∧
  q2 ≤ ((Finset.univ.filter fun y => F.isA y = false ∧ F.a y = I ∧ s.j < F.b y ∧
      inVB L y = false).card) ∧
  (∀ x y, inVB L x = true → inVB L y = true → x ≠ y → ¬ (F.r x y < Q x ∧ F.r y x < Q y)) ∧
  (∀ y f, (inJ F s L y ∨ inD F s I L y) → inVB L f = true → ¬ (F.r y f < s.j ∧ F.r f y < Q f)) ∧
  (∀ y f, inLA F I s.j y → inVB L y = false → inVB L f = true → ¬ (F.r y f < I ∧ F.r f y < Q f)) ∧
  (0 < q2 → ∀ f, inVB L f = true → F.isA f = true → ¬ (I < Q f ∧ F.b f < s.j))
def ABatchE (F : Instance ℤ n) (s : BatchState n) (I : ℤ) (teb tz hl ht : Option (ActualEdge n))
    (q2 : ℕ) : Prop :=
  ABatchP F s I teb tz hl ht q2 ∧
    KOptOK (bkArr F s I (slots s teb tz hl ht) q2) (maxRank F.a + 2)
end WSR
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR
open Light TwoMasterRoommates.Capped
def KM (N : ℕ) : ℕ := 3 * N + 3
def TOPV (N : ℕ) : ℤ := 4 * N + 16
def BASE (N : ℕ) : ℕ := 5 * N + 8
def AL (N : ℕ) : ℕ := BASE N           
def MO (N : ℕ) : ℕ := BASE N + N       
def CF (N : ℕ) : ℕ := BASE N + 2 * N   
def CV (N : ℕ) : ℕ := BASE N + 3 * N   
def TAL (N : ℕ) : ℕ := BASE N + 4 * N  
def TCF (N : ℕ) : ℕ := BASE N + 5 * N
def TCV (N : ℕ) : ℕ := BASE N + 6 * N
def DIS (N : ℕ) : ℕ := BASE N + 7 * N  
def DA (N : ℕ) : ℕ := BASE N + 8 * N
def DB (N : ℕ) : ℕ := BASE N + 9 * N
def DK (N : ℕ) : ℕ := BASE N + 10 * N  
def DSCR (N : ℕ) : ℕ := BASE N + 11 * N   
def CSCR (N : ℕ) : ℕ := BASE N + 15 * N   
def CHOUT (N : ℕ) : ℕ := CSCR N
def KB (N : ℕ) : ℕ := BASE N + 23 * N + 8
def KKIND (N : ℕ) : ℕ := KB N
def KMARK (N : ℕ) : ℕ := KB N + KM N
def KR (N : ℕ) : ℕ := KB N + 2 * KM N
def KC (N : ℕ) : ℕ := KB N + 3 * KM N
def KKIND2 (N : ℕ) : ℕ := KB N + 4 * KM N  
def KOS (N : ℕ) : ℕ := KB N + 5 * KM N     
def KMS (N : ℕ) : ℕ := KB N + 8 * KM N     
def KMSZ (N : ℕ) : ℕ := 8 * (N + 4) * (KM N + 2) ^ 2
def GT (N : ℕ) : ℕ := KMS N + KMSZ N       
def EC (N : ℕ) : ℕ := N * N + 1
def HC (N : ℕ) : ℕ := (N + 1) * (N + 1)
def GSZ (N : ℕ) : ℕ := 2 * (N + 2) * (N + 2) * (N + 1) * EC N ^ 3 * HC N
def SPACE (N : ℕ) : ℕ := GT N + GSZ N + 8
def RKM (N : ℕ) : ℕ × ℕ := (KMS N, KMSZ N)                       
def RKO (N : ℕ) : ℕ × ℕ := (KKIND2 N, 4 * KM N + KMSZ N)         
def RKA (N : ℕ) : ℕ × ℕ := (KB N, 8 * KM N + KMSZ N)             
def RC (N : ℕ) : ℕ × ℕ := (CSCR N, 8 * N + 8)                     
def RG (N : ℕ) : ℕ × ℕ := (GT N, GSZ N)                            
def RD (N : ℕ) : ℕ × ℕ := (DIS N, 8 * N)                           
def RT (N : ℕ) : ℕ × ℕ := (TAL N, 3 * N)                           
def Frame (m m' : ℕ → ℤ) (W : List (ℕ × ℕ)) : Prop :=
  ∀ a, (∀ w ∈ W, a < w.1 ∨ w.1 + w.2 ≤ a) → m' a = m a
structure OkL (lim : Limits) (N d h : ℕ) : Prop where
  word : (2 ^ 20 * ((SPACE N : ℤ) + 1)) ≤ lim.word
  space : SPACE N ≤ lim.space
  depth : d + h ≤ lim.depth
def kindCode : Kind → ℤ
  | .active => 0
  | .token => 1
  | .optional => 2
def capCode (N : ℕ) (k : WithTop ℤ) : ℤ := k.untopD (TOPV N)
def KArrIs (mem : ℕ → ℤ) (N kb : ℕ) {m : ℕ} (K : Kernel (Fin m) ℤ) : Prop :=
  ∀ x : Fin m, mem (kb + x) = kindCode (K.kind x) ∧
    mem (KMARK N + x) = (if K.marked x then 1 else 0) ∧
    mem (KR N + x) = K.r x ∧ mem (KC N + x) = capCode N (K.c x)
def KWf (N : ℕ) {m : ℕ} (K : Kernel (Fin m) ℤ) (R : ℕ) : Prop :=
  m ≤ KM N ∧ R ≤ N + 3 ∧ (∀ x, 0 ≤ K.r x ∧ K.r x < R) ∧
    ∀ x (c : ℤ), K.c x = (c : WithTop ℤ) → -1 ≤ c ∧ c ≤ N + 3
def DenseArr (mem : ℕ → ℤ) (N : ℕ) (D : Instance ℤ N) : Prop :=
  ∀ v : Fin N, mem (DIS N + v) = (if D.isA v then 1 else 0) ∧ mem (DA N + v) = D.a v ∧
    mem (DB N + v) = D.b v ∧ mem (DK N + v) = capCode N (D.κ v)
def DenseWF (N : ℕ) (D : Instance ℤ N) : Prop :=
  Dense D ∧ (∀ v, 0 ≤ D.a v ∧ D.a v < N) ∧ (∀ v, 0 ≤ D.b v ∧ D.b v < N) ∧
    ∀ v (c : ℤ), D.κ v = (c : WithTop ℤ) → -1 ≤ c ∧ c ≤ N
def InpIs (mem : ℕ → ℤ) (N : ℕ) (J : Instance ℤ N) : Prop :=
  mem 0 = N ∧ ∀ v : Fin N, mem (1 + v) = (if J.isA v then 1 else 0) ∧
    mem (1 + N + v) = J.a v ∧ mem (1 + 2 * N + v) = J.b v
def capOfFV (f v : ℤ) : WithTop ℤ := if f = 0 then ⊤ else (v : WithTop ℤ)
def SArr (mem : ℕ → ℤ) (ba bf bv : ℕ) {N : ℕ} (al : Fin N → Bool) (cap : Fin N → WithTop ℤ) : Prop :=
  ∀ v : Fin N, mem (ba + v) = (if al v then 1 else 0) ∧ (mem (bf + v) = 0 ∨ mem (bf + v) = 1) ∧
    cap v = capOfFV (mem (bf + v)) (mem (bv + v))
def Emb {N : ℕ} (J : Instance ℤ N) (al : Fin N → Bool) (cap : Fin N → WithTop ℤ) :
    Instance (WithBot ℤ) N :=
  ⟨J.isA, fun v => if al v then ((J.a v : ℤ) : WithBot ℤ) else ⊥,
    fun v => if al v then ((J.b v : ℤ) : WithBot ℤ) else ⊥,
    fun v => if al v then (cap v).map (fun c => ((c : ℤ) : WithBot ℤ))
      else (((⊥ : WithBot ℤ)) : WithTop (WithBot ℤ))⟩
def eU (N : ℕ) : Option (ActualEdge N) → ℤ
  | none => N
  | some e => (e.1 : ℕ)
def eV (N : ℕ) : Option (ActualEdge N) → ℤ
  | none => N
  | some e => (e.2 : ℕ)
noncomputable def hc1 (N : ℕ) (h : Finset (Fin N)) : ℤ :=
  if hh : h.Nonempty then ((h.min' hh : Fin N) : ℕ) else N
noncomputable def hc2 (N : ℕ) (h : Finset (Fin N)) : ℤ :=
  if hh : h.Nonempty ∧ 2 ≤ h.card then ((h.max' hh.1 : Fin N) : ℕ) else N
noncomputable def chkArgs (N : ℕ) (s : BatchState N) (I : ℤ) (teb tz hl ht : Option (ActualEdge N))
    (q2 : ℕ) : List ℤ :=
  [N, (if s.orientA then 1 else 0), s.i, s.j, s.q, eU N s.ea, eV N s.ea, eU N s.eb, eV N s.eb,
    eU N s.z, eV N s.z, hc1 N s.h, hc2 N s.h, I, eU N teb, eV N teb, eU N tz, eV N tz,
    eU N hl, eV N hl, eU N ht, eV N ht, q2]
noncomputable def stArgs (N : ℕ) (s : BatchState N) : List ℤ :=
  [N, (if s.orientA then 1 else 0), s.i, s.j, s.q, eU N s.ea, eV N s.ea, eU N s.eb, eV N s.eb,
    eU N s.z, eV N s.z, hc1 N s.h, hc2 N s.h]
def ecode (N : ℕ) : Option (ActualEdge N) → ℕ
  | none => 0
  | some e => 1 + (e.1 : ℕ) * N + e.2
noncomputable def hcode (N : ℕ) (h : Finset (Fin N)) : ℕ := (hc1 N h).toNat * (N + 1) + (hc2 N h).toNat
noncomputable def gidx (N : ℕ) (s : BatchState N) : ℕ :=
  (((((((if s.orientA then 1 else 0) * (N + 2) + (s.i + 1).toNat) * (N + 2) + (s.j + 1).toNat) *
    (N + 1) + s.q) * EC N + ecode N s.ea) * EC N + ecode N s.eb) * EC N + ecode N s.z) * HC N +
    hcode N s.h
def Valid (N : ℕ) (s : BatchState N) : Prop :=
  -1 ≤ s.i ∧ s.i ≤ N ∧ -1 ≤ s.j ∧ s.j ≤ N ∧ s.q ≤ N ∧ s.h.card ≤ 2
def TKM (N : ℕ) : ℕ := 2 ^ 40 * (N + 1) ^ 6
def TKO (N : ℕ) : ℕ := 2 ^ 44 * (N + 1) ^ 7
def TPRE (N : ℕ) : ℕ := 2 ^ 40 * (N + 1) ^ 4
def TKB (N : ℕ) : ℕ := 2 ^ 36 * (N + 1) ^ 3
def TCHK (N : ℕ) : ℕ := 2 ^ 46 * (N + 1) ^ 7
def TPUSH (N : ℕ) : ℕ := 2 ^ 52 * (N + 1) ^ 17
def TGLOB (N : ℕ) : ℕ := 2 ^ 60 * (N + 1) ^ 28
def TDEN (N : ℕ) : ℕ := 2 ^ 30 * (N + 1) ^ 3
def TDEC (N : ℕ) : ℕ := 2 ^ 61 * (N + 1) ^ 28
def TMAIN (N : ℕ) : ℕ := 2 ^ 64 * (N + 1) ^ 30
def iMain : ℕ := 0
def iDecide : ℕ := 1
def iDense : ℕ := 2
def iGlob : ℕ := 3
def iChk : ℕ := 4
def iKopt : ℕ := 5
def iKmand : ℕ := 6
def iPush : ℕ := 20
def iKbuild : ℕ := 30
def iPre : ℕ := 31
def SpecKmand (P : Program) : Prop :=
  ∃ body, P[iKmand]? = some body ∧
  ∀ (lim : Limits) (d N m R : ℕ) (K : Kernel (Fin m) ℤ) (mem : ℕ → ℤ),
    OkL lim N d 1 → KWf N K R → KArrIs mem N (KKIND2 N) K →
    Ends lim P d body ⟨frame [(N : ℤ), m, R], mem⟩ (TKM N) fun σ =>
      (σ.loc 0 = 0 ∨ σ.loc 0 = 1) ∧ (σ.loc 0 = 1 ↔ KMandOK K R) ∧ Frame mem σ.mem [RKM N]
def SpecKopt (P : Program) : Prop :=
  ∃ body, P[iKopt]? = some body ∧
  ∀ (lim : Limits) (d N m R : ℕ) (K : Kernel (Fin m) ℤ) (mem : ℕ → ℤ),
    OkL lim N d 2 → KWf N K R → KArrIs mem N (KKIND N) K →
    Ends lim P d body ⟨frame [(N : ℤ), m, R], mem⟩ (TKO N) fun σ =>
      (σ.loc 0 = 0 ∨ σ.loc 0 = 1) ∧ (σ.loc 0 = 1 ↔ KOptOK K R) ∧ Frame mem σ.mem [RKO N]
def ChkPre (N : ℕ) (s : BatchState N) (I : ℤ) (q2 : ℕ) : Prop :=
  Valid N s ∧ -1 ≤ I ∧ I ≤ N ∧ q2 ≤ N
def SpecPre (P : Program) : Prop :=
  ∃ body, P[iPre]? = some body ∧
  ∀ (lim : Limits) (d N : ℕ) (D : Instance ℤ N) (mem : ℕ → ℤ) (s : BatchState N) (I : ℤ)
    (teb tz hl ht : Option (ActualEdge N)) (q2 : ℕ),
    OkL lim N d 1 → DenseArr mem N D → DenseWF N D → ChkPre N s I q2 →
    Ends lim P d body ⟨frame (chkArgs N s I teb tz hl ht q2), mem⟩ (TPRE N) fun σ =>
      (σ.loc 0 = 0 ∨ σ.loc 0 = 1) ∧
      (σ.loc 0 = 1 ↔ ABatchP (localInstance D s) s I teb tz hl ht q2) ∧
      (σ.loc 0 = 1 → σ.mem (CHOUT N) = hc1 N (thE (localInstance D s) s I teb tz hl ht) ∧
        σ.mem (CHOUT N + 1) = hc2 N (thE (localInstance D s) s I teb tz hl ht)) ∧
      Frame mem σ.mem [RC N]
def SpecKbuild (P : Program) : Prop :=
  ∃ body, P[iKbuild]? = some body ∧
  ∀ (lim : Limits) (d N : ℕ) (D : Instance ℤ N) (mem : ℕ → ℤ) (s : BatchState N) (I : ℤ)
    (teb tz hl ht : Option (ActualEdge N)) (q2 : ℕ),
    OkL lim N d 1 → DenseArr mem N D → DenseWF N D → ChkPre N s I q2 →
    ABatchP (localInstance D s) s I teb tz hl ht q2 →
    Ends lim P d body ⟨frame (chkArgs N s I teb tz hl ht q2), mem⟩ (TKB N) fun σ =>
      σ.loc 0 = (bkSize (localInstance D s) s I (slots s teb tz hl ht) q2 : ℤ) ∧
      KArrIs σ.mem N (KKIND N) (bkArr (localInstance D s) s I (slots s teb tz hl ht) q2) ∧
      Frame mem σ.mem [(KB N, 4 * KM N)]
def SpecChk (P : Program) : Prop :=
  ∃ body, P[iChk]? = some body ∧
  ∀ (lim : Limits) (d N : ℕ) (D : Instance ℤ N) (mem : ℕ → ℤ) (s : BatchState N) (I : ℤ)
    (teb tz hl ht : Option (ActualEdge N)) (q2 : ℕ),
    OkL lim N d 3 → DenseArr mem N D → DenseWF N D → ChkPre N s I q2 →
    Ends lim P d body ⟨frame (chkArgs N s I teb tz hl ht q2), mem⟩ (TCHK N) fun σ =>
      (σ.loc 0 = 0 ∨ σ.loc 0 = 1) ∧
      (σ.loc 0 = 1 ↔ ABatchE (localInstance D s) s I teb tz hl ht q2) ∧
      (σ.loc 0 = 1 → σ.mem (CHOUT N) = hc1 N (thE (localInstance D s) s I teb tz hl ht) ∧
        σ.mem (CHOUT N + 1) = hc2 N (thE (localInstance D s) s I teb tz hl ht)) ∧
      Frame mem σ.mem [RC N, RKA N]
def GTab (mem : ℕ → ℤ) (N : ℕ) (S : BatchState N → Prop) : Prop :=
  ∀ s, Valid N s → (mem (GT N + gidx N s) = 0 ∨ mem (GT N + gidx N s) = 1) ∧
    (mem (GT N + gidx N s) = 1 ↔ S s)
def SpecPush (P : Program) : Prop :=
  ∃ body, P[iPush]? = some body ∧
  ∀ (lim : Limits) (d N : ℕ) (D : Instance ℤ N) (mem : ℕ → ℤ) (s : BatchState N)
    (S : BatchState N → Prop),
    OkL lim N d 4 → DenseArr mem N D → DenseWF N D → Valid N s → GTab mem N S →
    Ends lim P d body ⟨frame (stArgs N s), mem⟩ (TPUSH N) fun σ =>
      GTab σ.mem N (fun t => S t ∨ ∃ I teb tz hl ht q2,
        t = succE s (localInstance D s) I teb tz hl ht q2 ∧
        ABatchE (localInstance D s) s I teb tz hl ht q2) ∧
      Frame mem σ.mem [RG N, RC N, RKA N]
def SpecGlob (P : Program) : Prop :=
  ∃ body, P[iGlob]? = some body ∧
  ∀ (lim : Limits) (d N : ℕ) (D : Instance ℤ N) (mem : ℕ → ℤ),
    OkL lim N d 5 → DenseArr mem N D → DenseWF N D → 0 < N →
    Ends lim P d body ⟨frame [(N : ℤ)], mem⟩ (TGLOB N) fun σ =>
      (σ.loc 0 = 0 ∨ σ.loc 0 = 1) ∧
      (σ.loc 0 = 1 ↔ ∃ s, Accepting D s ∧ Relation.ReflTransGen (BatchArc D) (init D) s) ∧
      Frame mem σ.mem [RG N, RC N, RKA N]
def SpecDense (P : Program) : Prop :=
  ∃ body, P[iDense]? = some body ∧
  ∀ (lim : Limits) (d N : ℕ) (J : Instance ℤ N) (al : Fin N → Bool) (cap : Fin N → WithTop ℤ)
    (mem : ℕ → ℤ),
    OkL lim N d 1 → InpIs mem N J → SArr mem (TAL N) (TCF N) (TCV N) al cap →
    Ends lim P d body ⟨frame [(N : ℤ)], mem⟩ (TDEN N) fun σ =>
      (∃ D, DenseArr σ.mem N D ∧ DenseWF N D ∧ SameComparisons (Emb J al cap) D) ∧
      Frame mem σ.mem [RD N]
def SpecDecide (P : Program) : Prop :=
  ∃ body, P[iDecide]? = some body ∧
  ∀ (lim : Limits) (d N : ℕ) (J : Instance ℤ N) (al : Fin N → Bool) (cap : Fin N → WithTop ℤ)
    (mem : ℕ → ℤ),
    OkL lim N d 6 → InpIs mem N J → SArr mem (TAL N) (TCF N) (TCV N) al cap →
    Ends lim P d body ⟨frame [(N : ℤ)], mem⟩ (TDEC N) fun σ =>
      (σ.loc 0 = 0 ∨ σ.loc 0 = 1) ∧ (σ.loc 0 = 1 ↔ ∃ M, IsSolution (Emb J al cap) M) ∧
      Frame mem σ.mem [RD N, RG N, RC N, RKA N]
def SpecMain (P : Program) : Prop :=
  ∃ body, P[iMain]? = some body ∧
  ∀ (lim : Limits) (N : ℕ) (J : Instance ℤ N),
    OkL lim N 1 7 →
    Ends lim P 1 body ⟨frame [], memOf (encode J)⟩ (TMAIN N) fun σ => Reports J (SPACE N) σ
end WSR
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR
open Light TwoMasterRoommates.Capped
section SR
variable {N : ℕ}
noncomputable def capFrom (J : Instance ℤ N) (al : Fin N → Bool) (mo : Fin N → Fin N) (w : Fin N) :
    WithTop ℤ := by
  classical
  exact J.κ w ⊓ (Finset.univ.filter fun f => al f = false ∧ J.r f w < J.r f (mo f)).inf
    (fun f => ((J.r w f : ℤ) : WithTop ℤ))
def SRInv (J : Instance ℤ N) (al : Fin N → Bool) (mo : Fin N → Fin N) (cap : Fin N → WithTop ℤ) :
    Prop :=
  (∀ v, al v = false → al (mo v) = false ∧ mo (mo v) = v ∧ mo v ≠ v) ∧
  (∀ v, al v = false → ((J.r v (mo v) : ℤ) : WithTop ℤ) ≤ J.κ v) ∧
  (∀ u v, al u = false → al v = false → u ≠ v →
    ¬ (J.r u v < J.r u (mo u) ∧ J.r v u < J.r v (mo v))) ∧
  (∀ w, al w = true → cap w = capFrom J al mo w)
def alStep (al : Fin N → Bool) (x y : Fin N) : Fin N → Bool :=
  fun v => if v = x ∨ v = y then false else al v
def moStep (mo : Fin N → Fin N) (x y : Fin N) : Fin N → Fin N :=
  fun v => if v = x then y else if v = y then x else mo v
noncomputable def capStep (J : Instance ℤ N) (cap : Fin N → WithTop ℤ) (x y : Fin N) :
    Fin N → WithTop ℤ :=
  fun w => cap w ⊓ (if J.r x w < J.r x y then ((J.r w x : ℤ) : WithTop ℤ) else ⊤) ⊓
    (if J.r y w < J.r y x then ((J.r w y : ℤ) : WithTop ℤ) else ⊤)
def PairOK (J : Instance ℤ N) (cap : Fin N → WithTop ℤ) (x y : Fin N) : Prop :=
  ((J.r x y : ℤ) : WithTop ℤ) ≤ cap x ∧ ((J.r y x : ℤ) : WithTop ℤ) ≤ cap y
end SR
end WSR
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR
open TwoMasterRoommates.Capped
namespace SRp
theorem r_lt_iff {R : Type} [LinearOrder R] {N : ℕ} (I : Instance R N) (J : Instance ℤ N)
    (h : SameComparisons I J) (u x y : Fin N) :
    I.r u x < I.r u y ↔ J.r u x < J.r u y := by
  obtain ⟨hA, ha, hb, -⟩ := h
  unfold Instance.r
  rw [hA]
  split_ifs
  · exact ha x y
  · exact hb x y
theorem even_of_pm {N : ℕ} (M : Fin N → Fin N) (hinv : Function.Involutive M)
    (hfix : ∀ v, M v ≠ v) : Even N := by
  classical
  let A := Finset.univ.filter (fun v : Fin N => v < M v)
  have hcompl : Finset.univ.filter (fun v : Fin N => ¬ v < M v) = A.image M := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, A]
    constructor
    · intro hv
      refine ⟨M v, ?_, hinv v⟩
      rw [hinv v]
      exact lt_of_le_of_ne (not_lt.mp hv) (hfix v)
    · rintro ⟨w, hw, rfl⟩
      rw [hinv w]
      exact not_lt.mpr hw.le
  have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
    (fun v : Fin N => v < M v)
  rw [hcompl, Finset.card_image_of_injective _ hinv.injective, Finset.card_univ,
    Fintype.card_fin] at hc
  change A.card + A.card = N at hc
  exact ⟨A.card, by omega⟩
variable {N : ℕ}
theorem emb_r (J : Instance ℤ N) (al : Fin N → Bool) (cap : Fin N → WithTop ℤ) (v x : Fin N) :
    (Emb J al cap).r v x = if al x = true then ((J.r v x : ℤ) : WithBot ℤ) else ⊥ := by
  by_cases h1 : J.isA v <;> by_cases h2 : al x <;> simp [Emb, Instance.r, h1, h2]
theorem emb_κ_alive (J : Instance ℤ N) (al : Fin N → Bool) (cap : Fin N → WithTop ℤ) (v : Fin N)
    (hv : al v = true) :
    (Emb J al cap).κ v = (cap v).map (fun c => ((c : ℤ) : WithBot ℤ)) := by
  simp [Emb, hv]
theorem emb_κ_dead (J : Instance ℤ N) (al : Fin N → Bool) (cap : Fin N → WithTop ℤ) (v : Fin N)
    (hv : al v = false) :
    (Emb J al cap).κ v = (((⊥ : WithBot ℤ)) : WithTop (WithBot ℤ)) := by
  simp [Emb, hv]
theorem map_le_iff (z : ℤ) (k : WithTop ℤ) :
    ((((z : ℤ) : WithBot ℤ)) : WithTop (WithBot ℤ)) ≤ k.map (fun c => ((c : ℤ) : WithBot ℤ)) ↔
      (z : WithTop ℤ) ≤ k := by
  induction k using WithTop.recTopCoe <;> simp
theorem le_capFrom_iff (J : Instance ℤ N) (al : Fin N → Bool) (mo : Fin N → Fin N) (w : Fin N)
    (z : WithTop ℤ) :
    z ≤ capFrom J al mo w ↔ z ≤ J.κ w ∧
      ∀ f, al f = false → J.r f w < J.r f (mo f) → z ≤ ((J.r w f : ℤ) : WithTop ℤ) := by
  unfold capFrom
  rw [le_inf_iff, Finset.le_inf_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_imp]
theorem capFrom_le_κ (J : Instance ℤ N) (al : Fin N → Bool) (mo : Fin N → Fin N) (w : Fin N) :
    capFrom J al mo w ≤ J.κ w :=
  ((le_capFrom_iff J al mo w _).1 le_rfl).1
theorem capFrom_le_f (J : Instance ℤ N) (al : Fin N → Bool) (mo : Fin N → Fin N) (w f : Fin N)
    (hf : al f = false) (hlt : J.r f w < J.r f (mo f)) :
    capFrom J al mo w ≤ ((J.r w f : ℤ) : WithTop ℤ) :=
  ((le_capFrom_iff J al mo w _).1 le_rfl).2 f hf hlt
theorem q_le_capFrom {J : Instance ℤ N} {al : Fin N → Bool} {mo M : Fin N → Fin N}
    (hs : IsSolution J M) (hM : ∀ v, al v = false → M v = mo v) {w : Fin N} (hw : al w = true) :
    ((J.r w (M w) : ℤ) : WithTop ℤ) ≤ capFrom J al mo w := by
  rw [le_capFrom_iff]
  refine ⟨hs.2.1 w, fun f hf hlt => ?_⟩
  by_contra hc
  rw [not_le, WithTop.coe_lt_coe] at hc
  apply hs.2.2 w f
  refine ⟨?_, hc, ?_⟩
  · intro hwf
    subst hwf
    exact absurd (hw.symm.trans hf) (by decide)
  · show J.r f w < J.r f (M f)
    rw [hM f hf]
    exact hlt
theorem fwd {J : Instance ℤ N} {al : Fin N → Bool} {mo : Fin N → Fin N} {cap : Fin N → WithTop ℤ}
    (h : SRInv J al mo cap) {ME : Fin N → Fin N} (hE : IsSolution (Emb J al cap) ME) :
    ∃ M, IsSolution J M ∧ ∀ v, al v = false → M v = mo v := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨⟨hinv, hfix⟩, hcap, hbl⟩ := hE
  have halive : ∀ v, al v = true → al (ME v) = true := by
    intro v hv
    by_contra hc
    rw [Bool.not_eq_true] at hc
    have := hcap (ME v)
    rw [emb_κ_dead J al cap _ hc] at this
    unfold Q at this
    rw [hinv v, emb_r, if_pos hv] at this
    exact absurd (WithTop.coe_le_coe.mp this) (by simp)
  have hcapA : ∀ u, al u = true → ((J.r u (ME u) : ℤ) : WithTop ℤ) ≤ cap u := by
    intro u hu
    have := hcap u
    rw [emb_κ_alive J al cap _ hu] at this
    unfold Q at this
    rw [emb_r, if_pos (halive u hu)] at this
    exact (map_le_iff _ _).1 this
  have hmixed : ∀ u v, al u = true → al v = false → J.r u v < J.r u (ME u) →
      J.r v u < J.r v (mo v) → False := by
    intro u v hu hv h1' h2'
    have e1 := hcapA u hu
    rw [h4 u hu] at e1
    have e2 : ((J.r u (ME u) : ℤ) : WithTop ℤ) ≤ ((J.r u v : ℤ) : WithTop ℤ) :=
      le_trans e1 (capFrom_le_f J al mo u v hv h2')
    rw [WithTop.coe_le_coe] at e2
    exact absurd h1' (not_lt.mpr e2)
  let M : Fin N → Fin N := fun v => if al v = true then ME v else mo v
  have hMa : ∀ v, al v = true → M v = ME v := fun v hv => by simp only [M, hv, if_true]
  have hMd : ∀ v, al v = false → M v = mo v := fun v hv => by simp [M, hv]
  refine ⟨M, ⟨⟨fun v => ?_, fun v => ?_⟩, fun v => ?_, ?_⟩, hMd⟩
  · cases hv : al v
    · rw [hMd v hv, hMd _ (h1 v hv).1, (h1 v hv).2.1]
    · rw [hMa v hv, hMa _ (halive v hv), hinv v]
  · cases hv : al v
    · rw [hMd v hv]; exact (h1 v hv).2.2
    · rw [hMa v hv]; exact hfix v
  · cases hv : al v
    · show ((J.r v (M v) : ℤ) : WithTop ℤ) ≤ J.κ v
      rw [hMd v hv]; exact h2 v hv
    · show ((J.r v (M v) : ℤ) : WithTop ℤ) ≤ J.κ v
      rw [hMa v hv]
      have hc' : cap v ≤ J.κ v := by rw [h4 v hv]; exact capFrom_le_κ J al mo v
      exact le_trans (hcapA v hv) hc'
  · rintro u v ⟨huv, hu, hv⟩
    change J.r u v < J.r u (M u) at hu
    change J.r v u < J.r v (M v) at hv
    cases hau : al u <;> cases hav : al v
    · rw [hMd u hau] at hu; rw [hMd v hav] at hv
      exact h3 u v hau hav huv ⟨hu, hv⟩
    · rw [hMd u hau] at hu; rw [hMa v hav] at hv
      exact hmixed v u hav hau hv hu
    · rw [hMa u hau] at hu; rw [hMd v hav] at hv
      exact hmixed u v hau hav hu hv
    · rw [hMa u hau] at hu; rw [hMa v hav] at hv
      apply hbl u v
      refine ⟨huv, ?_, ?_⟩
      · show (Emb J al cap).r u v < (Emb J al cap).r u (ME u)
        rw [emb_r, emb_r, if_pos hav, if_pos (halive u hau)]
        exact WithBot.coe_lt_coe.mpr hu
      · show (Emb J al cap).r v u < (Emb J al cap).r v (ME v)
        rw [emb_r, emb_r, if_pos hau, if_pos (halive v hav)]
        exact WithBot.coe_lt_coe.mpr hv
theorem bwd {J : Instance ℤ N} {al : Fin N → Bool} {mo : Fin N → Fin N} {cap : Fin N → WithTop ℤ}
    (h : SRInv J al mo cap) {M : Fin N → Fin N} (hs : IsSolution J M)
    (hM : ∀ v, al v = false → M v = mo v) : IsSolution (Emb J al cap) M := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have halive : ∀ v, al v = true → al (M v) = true := by
    intro v hv
    by_contra hc
    rw [Bool.not_eq_true] at hc
    have e1 := hM _ hc
    rw [hs.1.1 v] at e1
    have := (h1 (M v) hc).1
    rw [← e1, hv] at this
    exact absurd this (by decide)
  refine ⟨hs.1, fun v => ?_, ?_⟩
  · cases hv : al v
    · unfold Q
      rw [emb_κ_dead J al cap v hv, emb_r, hM v hv, if_neg (by rw [(h1 v hv).1]; decide)]
    · unfold Q
      rw [emb_κ_alive J al cap v hv, emb_r, if_pos (halive v hv), map_le_iff, h4 v hv]
      exact q_le_capFrom hs hM hv
  · rintro u v ⟨huv, hu, hv⟩
    change (Emb J al cap).r u v < (Emb J al cap).r u (M u) at hu
    change (Emb J al cap).r v u < (Emb J al cap).r v (M v) at hv
    cases hav : al v
    · rw [emb_r (x := M v), hM v hav, if_neg (by rw [(h1 v hav).1]; decide)] at hv
      exact absurd hv (not_lt_bot)
    · cases hau : al u
      · rw [emb_r (x := M u), hM u hau, if_neg (by rw [(h1 u hau).1]; decide)] at hu
        exact absurd hu (not_lt_bot)
      · rw [emb_r, emb_r, if_pos hav, if_pos (halive u hau)] at hu
        rw [emb_r, emb_r, if_pos hau, if_pos (halive v hav)] at hv
        exact hs.2.2 u v ⟨huv, WithBot.coe_lt_coe.mp hu, WithBot.coe_lt_coe.mp hv⟩
theorem sr_iff {J : Instance ℤ N} {al : Fin N → Bool} {mo : Fin N → Fin N}
    {cap : Fin N → WithTop ℤ} (h : SRInv J al mo cap) :
    (∃ M, IsSolution (Emb J al cap) M) ↔ ∃ M, IsSolution J M ∧ ∀ v, al v = false → M v = mo v := by
  constructor
  · rintro ⟨ME, hE⟩; exact fwd h hE
  · rintro ⟨M, hs, hM⟩; exact ⟨M, bwd h hs hM⟩
theorem alStep_x (al : Fin N → Bool) (x y : Fin N) : alStep al x y x = false := by simp [alStep]
theorem alStep_y (al : Fin N → Bool) (x y : Fin N) : alStep al x y y = false := by simp [alStep]
theorem alStep_o (al : Fin N → Bool) (x y v : Fin N) (hx : v ≠ x) (hy : v ≠ y) :
    alStep al x y v = al v := by simp [alStep, hx, hy]
theorem moStep_x (mo : Fin N → Fin N) (x y : Fin N) : moStep mo x y x = y := by simp [moStep]
theorem moStep_y (mo : Fin N → Fin N) (x y : Fin N) (hxy : x ≠ y) : moStep mo x y y = x := by
  simp [moStep, Ne.symm hxy]
theorem moStep_o (mo : Fin N → Fin N) (x y v : Fin N) (hx : v ≠ x) (hy : v ≠ y) :
    moStep mo x y v = mo v := by simp [moStep, hx, hy]
theorem old_ne {al : Fin N → Bool} {v x : Fin N} (hv : al v = false) (hx : al x = true) : v ≠ x := by
  rintro rfl; exact absurd (hx.symm.trans hv) (by decide)
end SRp
open SRp
variable {N : ℕ}
theorem same_cmp_sol_pf {R : Type} [LinearOrder R] {N : ℕ}
    (I : Instance R N) (J : Instance ℤ N) (h : SameComparisons I J) (M : Fin N → Fin N) :
    IsSolution I M ↔ IsSolution J M := by
  constructor
  · rintro ⟨hp, hc, hb⟩
    refine ⟨hp, fun v => (h.2.2.2 v (M v)).1 (hc v), fun u v ⟨huv, h1, h2⟩ => hb u v
      ⟨huv, (r_lt_iff I J h u v (M u)).2 h1, (r_lt_iff I J h v u (M v)).2 h2⟩⟩
  · rintro ⟨hp, hc, hb⟩
    refine ⟨hp, fun v => (h.2.2.2 v (M v)).2 (hc v), fun u v ⟨huv, h1, h2⟩ => hb u v
      ⟨huv, (r_lt_iff I J h u v (M u)).1 h1, (r_lt_iff I J h v u (M v)).1 h2⟩⟩
theorem odd_no_sol_pf {R : Type} [LinearOrder R] {N : ℕ} (I : Instance R N) (h : ¬ Even N) :
    ¬ ∃ M, IsSolution I M := by
  rintro ⟨M, hM, -⟩
  exact h (even_of_pm M hM.1 hM.2)
theorem zero_sol_pf {R : Type} [LinearOrder R] (I : Instance R 0) : ∃ M, IsSolution I M :=
  ⟨id, ⟨fun x => rfl, fun x => x.elim0⟩, fun v => v.elim0, fun u => u.elim0⟩
theorem sr_init_pf (J : Instance ℤ N) (mo : Fin N → Fin N) : SRInv J (fun _ => true) mo J.κ := by
  refine ⟨fun v hv => absurd hv (by simp), fun v hv => absurd hv (by simp),
    fun u _ hu => absurd hu (by simp), fun w _ => ?_⟩
  apply eq_of_forall_le_iff
  intro z
  rw [le_capFrom_iff]
  simp
theorem sr_init_emb_pf (J : Instance ℤ N) :
    (∃ M, IsSolution (Emb J (fun _ => true) J.κ) M) ↔ ∃ M, IsSolution J M := by
  rw [sr_iff (sr_init_pf J id)]
  simp
theorem sr_step_pf {J : Instance ℤ N} {al : Fin N → Bool} {mo : Fin N → Fin N}
    {cap : Fin N → WithTop ℤ} (h : SRInv J al mo cap) {x y : Fin N} (hx : al x = true)
    (hy : al y = true) (hxy : x ≠ y) (hp : PairOK J cap x y) :
    SRInv J (alStep al x y) (moStep mo x y) (capStep J cap x y) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hb : ∀ z z' f, al z = true → ((J.r z z' : ℤ) : WithTop ℤ) ≤ cap z → al f = false →
      J.r f z < J.r f (mo f) → J.r z f < J.r z z' → False := by
    intro z z' f hz hzz hf hlt hlt2
    have e2 : cap z ≤ ((J.r z f : ℤ) : WithTop ℤ) := by
      rw [h4 z hz]; exact capFrom_le_f J al mo z f hf hlt
    have e := le_trans hzz e2
    rw [WithTop.coe_le_coe] at e
    exact absurd hlt2 (not_lt.mpr e)
  have hcx : cap x ≤ J.κ x := by rw [h4 x hx]; exact capFrom_le_κ J al mo x
  have hcy : cap y ≤ J.κ y := by rw [h4 y hy]; exact capFrom_le_κ J al mo y
  have hcapx : ((J.r x y : ℤ) : WithTop ℤ) ≤ J.κ x := le_trans hp.1 hcx
  have hcapy : ((J.r y x : ℤ) : WithTop ℤ) ≤ J.κ y := le_trans hp.2 hcy
  have hcl : ∀ v, alStep al x y v = false → v = x ∨ v = y ∨ (al v = false ∧ v ≠ x ∧ v ≠ y) := by
    intro v hv
    by_cases hvx : v = x
    · exact Or.inl hvx
    by_cases hvy : v = y
    · exact Or.inr (Or.inl hvy)
    rw [alStep_o al x y v hvx hvy] at hv
    exact Or.inr (Or.inr ⟨hv, hvx, hvy⟩)
  refine ⟨fun v hv => ?_, fun v hv => ?_, fun u v hu hv huv => ?_, fun w hw => ?_⟩
  · rcases hcl v hv with rfl | rfl | ⟨hv', hvx, hvy⟩
    · rw [moStep_x, moStep_y mo v y hxy]
      exact ⟨alStep_y al v y, rfl, Ne.symm hxy⟩
    · rw [moStep_y mo x v hxy, moStep_x]
      exact ⟨alStep_x al x v, rfl, hxy⟩
    · have hmx : mo v ≠ x := old_ne (h1 v hv').1 hx
      have hmy : mo v ≠ y := old_ne (h1 v hv').1 hy
      rw [moStep_o mo x y v hvx hvy, alStep_o al x y _ hmx hmy, moStep_o mo x y _ hmx hmy]
      exact h1 v hv'
  · rcases hcl v hv with rfl | rfl | ⟨hv', hvx, hvy⟩
    · rw [moStep_x]; exact hcapx
    · rw [moStep_y mo x v hxy]; exact hcapy
    · rw [moStep_o mo x y v hvx hvy]; exact h2 v hv'
  · rintro ⟨e1, e2⟩
    rcases hcl u hu with rfl | rfl | ⟨hu', hux, huy⟩ <;>
      rcases hcl v hv with rfl | rfl | ⟨hv', hvx, hvy⟩
    · exact huv rfl
    · rw [moStep_x] at e1; exact lt_irrefl _ e1
    · rw [moStep_x] at e1; rw [moStep_o mo u y v hvx hvy] at e2
      exact hb u y v hx hp.1 hv' e2 e1
    · rw [moStep_y mo v u hxy] at e1; exact lt_irrefl _ e1
    · exact huv rfl
    · rw [moStep_y mo x u hxy] at e1; rw [moStep_o mo x u v hvx hvy] at e2
      exact hb u x v hy hp.2 hv' e2 e1
    · rw [moStep_o mo v y u hux huy] at e1; rw [moStep_x] at e2
      exact hb v y u hx hp.1 hu' e1 e2
    · rw [moStep_o mo x v u hux huy] at e1; rw [moStep_y mo x v hxy] at e2
      exact hb v x u hy hp.2 hu' e1 e2
    · rw [moStep_o mo x y u hux huy] at e1; rw [moStep_o mo x y v hvx hvy] at e2
      exact h3 u v hu' hv' huv ⟨e1, e2⟩
  · have hwx : w ≠ x := by rintro rfl; rw [alStep_x] at hw; exact absurd hw (by decide)
    have hwy : w ≠ y := by rintro rfl; rw [alStep_y] at hw; exact absurd hw (by decide)
    have hw' : al w = true := by rw [alStep_o al x y w hwx hwy] at hw; exact hw
    apply eq_of_forall_le_iff
    intro z
    simp only [capStep, le_inf_iff, h4 w hw', le_capFrom_iff]
    constructor
    · rintro ⟨⟨⟨hk, hf⟩, hA⟩, hB⟩
      refine ⟨hk, fun f hf' hlt => ?_⟩
      by_cases fx : f = x
      · subst fx
        rw [moStep_x] at hlt
        rw [if_pos hlt] at hA
        exact hA
      by_cases fy : f = y
      · subst fy
        rw [moStep_y mo x f hxy] at hlt
        rw [if_pos hlt] at hB
        exact hB
      rw [alStep_o al x y f fx fy] at hf'
      rw [moStep_o mo x y f fx fy] at hlt
      exact hf f hf' hlt
    · rintro ⟨hk, hf⟩
      refine ⟨⟨⟨hk, fun f hf1 hlt => ?_⟩, ?_⟩, ?_⟩
      · have fx : f ≠ x := old_ne hf1 hx
        have fy : f ≠ y := old_ne hf1 hy
        refine hf f (by rw [alStep_o al x y f fx fy]; exact hf1) ?_
        rw [moStep_o mo x y f fx fy]; exact hlt
      · split_ifs with hc
        · exact hf x (alStep_x al x y) (by rw [moStep_x]; exact hc)
        · exact le_top
      · split_ifs with hc
        · exact hf y (alStep_y al x y) (by rw [moStep_y mo x y hxy]; exact hc)
        · exact le_top
theorem sr_partner_pf {J : Instance ℤ N} {al : Fin N → Bool} {mo : Fin N → Fin N}
    {cap : Fin N → WithTop ℤ} (h : SRInv J al mo cap) (hs : ∃ M, IsSolution (Emb J al cap) M)
    {x : Fin N} (hx : al x = true) :
    ∃ y, al y = true ∧ y ≠ x ∧ PairOK J cap x y ∧
      ∃ M, IsSolution (Emb J (alStep al x y) (capStep J cap x y)) M := by
  obtain ⟨M, hM, hext⟩ := (sr_iff h).1 hs
  have hinv : M (M x) = x := hM.1.1 x
  have hy : al (M x) = true := by
    by_contra hc
    rw [Bool.not_eq_true] at hc
    have e1 := hext _ hc
    rw [hinv] at e1
    have := (h.1 (M x) hc).1
    rw [← e1, hx] at this
    exact absurd this (by decide)
  have hne : M x ≠ x := hM.1.2 x
  have hp : PairOK J cap x (M x) := by
    refine ⟨?_, ?_⟩
    · rw [h.2.2.2 x hx]; exact q_le_capFrom hM hext hx
    · rw [h.2.2.2 (M x) hy]
      have := q_le_capFrom hM hext hy
      rwa [hinv] at this
  refine ⟨M x, hy, hne, hp, ?_⟩
  rw [sr_iff (sr_step_pf h hx hy (Ne.symm hne) hp)]
  refine ⟨M, hM, fun v hv => ?_⟩
  by_cases vx : v = x
  · subst vx; rw [moStep_x]
  by_cases vy : v = M x
  · rw [vy, hinv, moStep_y mo x (M x) (Ne.symm hne)]
  rw [alStep_o al x (M x) v vx vy] at hv
  rw [moStep_o mo x (M x) v vx vy]
  exact hext v hv
theorem sr_done_pf {J : Instance ℤ N} {al : Fin N → Bool} {mo : Fin N → Fin N}
    {cap : Fin N → WithTop ℤ} (h : SRInv J al mo cap) (hs : ∃ M, IsSolution (Emb J al cap) M)
    (hall : ∀ v, al v = false) : IsSolution J mo := by
  obtain ⟨M, hM, hext⟩ := (sr_iff h).1 hs
  have : M = mo := funext fun v => hext v (hall v)
  rw [← this]; exact hM
end WSR
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR.MG
open TwoMasterRoommates.Capped WSR
variable {n : ℕ}
theorem mem_optEdges {o : Option (ActualEdge n)} {e : ActualEdge n} :
    e ∈ optEdges o ↔ o = some e := by
  cases o <;> simp [optEdges, eq_comm]
theorem mem_endpoints {F : Finset (ActualEdge n)} {x : Fin n} :
    x ∈ endpoints F ↔ ∃ e ∈ F, x = e.1 ∨ x = e.2 := by
  unfold endpoints; simp [Finset.mem_biUnion]
theorem onO_iff {x : Fin n} {o : Option (ActualEdge n)} :
    onO x o = true ↔ ∃ e, o = some e ∧ (x = e.1 ∨ x = e.2) := by
  cases o <;> simp [onO]
theorem inVB_iff {L : List (Option (ActualEdge n))} {x : Fin n} :
    inVB L x = true ↔ ∃ e, some e ∈ L ∧ (x = e.1 ∨ x = e.2) := by
  unfold inVB
  rw [List.any_eq_true]
  constructor
  · rintro ⟨o, ho, h⟩
    obtain ⟨e, rfl, he⟩ := onO_iff.1 h
    exact ⟨e, ho, he⟩
  · rintro ⟨e, he, hx⟩
    exact ⟨some e, he, onO_iff.2 ⟨e, rfl, hx⟩⟩
theorem endpoints_of {F : Finset (ActualEdge n)} {L : List (Option (ActualEdge n))}
    (hF : ∀ e, e ∈ F ↔ some e ∈ L) (x : Fin n) : x ∈ endpoints F ↔ inVB L x = true := by
  rw [mem_endpoints, inVB_iff]
  constructor
  · rintro ⟨e, he, hx⟩; exact ⟨e, (hF e).1 he, hx⟩
  · rintro ⟨e, he, hx⟩; exact ⟨e, (hF e).2 he, hx⟩
noncomputable def FsE (s : BatchState n) (teb tz hl ht : Option (ActualEdge n)) :
    Finset (ActualEdge n) :=
  inputEdges s ∪ optEdges teb ∪ optEdges tz ∪ optEdges hl ∪ optEdges ht
theorem mem_FsE {s : BatchState n} {teb tz hl ht : Option (ActualEdge n)} (e : ActualEdge n) :
    e ∈ FsE s teb tz hl ht ↔ some e ∈ slots s teb tz hl ht := by
  simp only [FsE, inputEdges, Finset.mem_union, mem_optEdges, slots, List.mem_cons,
    List.not_mem_nil, or_false]
  simp only [@eq_comm _ (some e)]
  tauto
theorem mem_input {s : BatchState n} (e : ActualEdge n) :
    e ∈ inputEdges s ↔ some e ∈ inSlots s := by
  simp only [inputEdges, Finset.mem_union, mem_optEdges, inSlots, List.mem_cons,
    List.not_mem_nil, or_false]
  simp only [@eq_comm _ (some e)]
  tauto
theorem mem_out {s : BatchState n} {teb tz : Option (ActualEdge n)} (e : ActualEdge n) :
    e ∈ optEdges teb ∪ optEdges s.eb ∪ optEdges tz ↔ some e ∈ outSlots s teb tz := by
  simp only [Finset.mem_union, mem_optEdges, outSlots, List.mem_cons, List.not_mem_nil, or_false]
  simp only [@eq_comm _ (some e)]
  tauto
theorem ep_FsE {s : BatchState n} {teb tz hl ht : Option (ActualEdge n)} (x : Fin n) :
    x ∈ endpoints (FsE s teb tz hl ht) ↔ inVB (slots s teb tz hl ht) x = true :=
  endpoints_of mem_FsE x
theorem ep_input {s : BatchState n} (x : Fin n) :
    x ∈ endpoints (inputEdges s) ↔ inVB (inSlots s) x = true :=
  endpoints_of mem_input x
theorem ep_out {s : BatchState n} {teb tz : Option (ActualEdge n)} (x : Fin n) :
    x ∈ endpoints (optEdges teb ∪ optEdges s.eb ∪ optEdges tz) ↔ inVB (outSlots s teb tz) x = true :=
  endpoints_of mem_out x
theorem ep_opt {o : Option (ActualEdge n)} (x : Fin n) :
    x ∈ endpoints (optEdges o) ↔ onO x o = true := by
  rw [mem_endpoints, onO_iff]
  simp only [mem_optEdges]
theorem ep_opt2 {a b : Option (ActualEdge n)} (x : Fin n) :
    x ∈ endpoints (optEdges a ∪ optEdges b) ↔ (onO x a || onO x b) = true := by
  rw [mem_endpoints, Bool.or_eq_true, onO_iff, onO_iff]
  simp only [Finset.mem_union, mem_optEdges]
  constructor
  · rintro ⟨e, (he | he), hx⟩
    · exact Or.inl ⟨e, he, hx⟩
    · exact Or.inr ⟨e, he, hx⟩
  · rintro (⟨e, he, hx⟩ | ⟨e, he, hx⟩)
    · exact ⟨e, Or.inl he, hx⟩
    · exact ⟨e, Or.inr he, hx⟩
theorem mem_free {F : Instance ℤ n} {s : BatchState n} (x : Fin n) :
    x ∈ freeRegion F s ↔ freeB F s x = true := by
  simp only [freeRegion, boundary, rectangle, freeB, Finset.mem_sdiff, Finset.mem_union,
    Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true']
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨h1, fun h => h2 (Or.inl h)⟩, ?_⟩
    by_contra hc
    simp only [Bool.not_eq_false] at hc
    exact h2 (Or.inr ((ep_input x).2 hc))
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, ?_⟩
    rintro (h | h)
    · exact h2 h
    · rw [ep_input] at h; rw [h] at h3; exact Bool.noConfusion h3
theorem mem_LA {F : Instance ℤ n} {I j : ℤ} (x : Fin n) :
    x ∈ terminalA F I j ↔ inLA F I j x := by
  simp [terminalA, inLA]
section
variable {F : Instance ℤ n} {s : BatchState n} {teb tz hl ht : Option (ActualEdge n)} {I : ℤ}
theorem mem_W (x : Fin n) :
    x ∈ batchW F s I (FsE s teb tz hl ht) ↔ inW F s I (slots s teb tz hl ht) x := by
  simp only [batchW, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, ep_FsE, inW,
    Bool.not_eq_true]
  tauto
theorem mem_J (x : Fin n) :
    x ∈ batchJ F s (FsE s teb tz hl ht) ↔ inJ F s (slots s teb tz hl ht) x := by
  simp only [batchJ, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_union, ep_FsE, inJ, not_or, Bool.not_eq_true]
  tauto
theorem mem_D (x : Fin n) :
    x ∈ batchD F s I (FsE s teb tz hl ht) ↔ inD F s I (slots s teb tz hl ht) x := by
  simp only [batchD, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, ep_FsE, inD,
    Bool.not_eq_true]
  tauto
theorem mem_U (x : Fin n) :
    x ∈ batchU F s I (FsE s teb tz hl ht) ↔ inW F s I (slots s teb tz hl ht) x ∧ F.b x = s.j := by
  simp only [batchU, Finset.mem_filter, mem_W]
theorem mem_actual (x : Fin n) :
    x ∈ batchActual F s I (FsE s teb tz hl ht) ↔
      (inW F s I (slots s teb tz hl ht) x ∨ inJ F s (slots s teb tz hl ht) x ∨
        inD F s I (slots s teb tz hl ht) x) := by
  simp only [batchActual, Finset.mem_union, mem_W, mem_J, mem_D]
  tauto
end
theorem disj_iff {F : Finset (ActualEdge n)} {L : List (Option (ActualEdge n))}
    (hF : ∀ e, e ∈ F ↔ some e ∈ L) :
    DisjointEdges F ↔ (∀ e, some e ∈ L → e.1 < e.2) ∧
      (∀ e e', some e ∈ L → some e' ∈ L → e ≠ e' →
        e.1 ≠ e'.1 ∧ e.1 ≠ e'.2 ∧ e.2 ≠ e'.1 ∧ e.2 ≠ e'.2) := by
  unfold DisjointEdges
  have hd : ∀ e e' : ActualEdge n, Disjoint ({e.1, e.2} : Set (Fin n)) {e'.1, e'.2} ↔
      (e.1 ≠ e'.1 ∧ e.1 ≠ e'.2 ∧ e.2 ≠ e'.1 ∧ e.2 ≠ e'.2) := by
    intro e e'
    simp only [Set.disjoint_insert_left, Set.disjoint_insert_right, Set.disjoint_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    tauto
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun e he => h1 e ((hF e).2 he), fun e e' he he' hne => ?_⟩
    exact (hd e e').1 (h2 ((hF e).2 he) ((hF e').2 he') hne)
  · rintro ⟨h1, h2⟩
    refine ⟨fun e he => h1 e ((hF e).1 he), fun e he e' he' hne => ?_⟩
    exact (hd e e').2 (h2 e e' ((hF e).1 he) ((hF e').1 he') hne)
theorem disj_eq {F : Finset (ActualEdge n)} (hF : DisjointEdges F) {e f : ActualEdge n}
    (he : e ∈ F) (hf : f ∈ F) {x : Fin n} (hxe : x = e.1 ∨ x = e.2) (hxf : x = f.1 ∨ x = f.2) :
    e = f := by
  by_contra hne
  have hd : Disjoint ({e.1, e.2} : Set (Fin n)) {f.1, f.2} := hF.2 he hf hne
  rw [Set.disjoint_left] at hd
  apply hd (a := x)
  · rcases hxe with h | h <;> simp [h]
  · rcases hxf with h | h <;> simp [h]
def other (e : ActualEdge n) (x : Fin n) : Fin n := if x = e.1 then e.2 else e.1
theorem actualMate_eq {F : Finset (ActualEdge n)} (hF : DisjointEdges F) {e : ActualEdge n}
    (he : e ∈ F) {x : Fin n} (hx : x = e.1 ∨ x = e.2) : actualMate F x = other e x := by
  have key : F.toList.find? (fun e' => decide (e'.1 = x ∨ e'.2 = x)) = some e := by
    cases hfind : F.toList.find? (fun e' => decide (e'.1 = x ∨ e'.2 = x)) with
    | none =>
      exfalso
      rw [List.find?_eq_none] at hfind
      have := hfind e (Finset.mem_toList.2 he)
      simp only [decide_eq_true_eq] at this
      rcases hx with h | h
      · exact this (Or.inl h.symm)
      · exact this (Or.inr h.symm)
    | some e' =>
      have hmem := List.mem_of_find?_eq_some hfind
      have hp := List.find?_some hfind
      simp only [decide_eq_true_eq] at hp
      rw [Finset.mem_toList] at hmem
      congr 1
      symm
      exact disj_eq hF he hmem hx (by rcases hp with h | h <;> simp [h])
  unfold actualMate other
  rw [key]
  simp only
  by_cases h : x = e.1
  · subst h; simp
  · simp [h, Ne.symm h]
theorem actualMate_out {F : Finset (ActualEdge n)} {x : Fin n} (hx : x ∉ endpoints F) :
    actualMate F x = x := by
  have key : F.toList.find? (fun e' => decide (e'.1 = x ∨ e'.2 = x)) = none := by
    rw [List.find?_eq_none]
    intro e he
    simp only [decide_eq_true_eq]
    rintro (h | h)
    · exact hx (mem_endpoints.2 ⟨e, Finset.mem_toList.1 he, Or.inl h.symm⟩)
    · exact hx (mem_endpoints.2 ⟨e, Finset.mem_toList.1 he, Or.inr h.symm⟩)
  unfold actualMate; rw [key]
theorem mateL_eq {F : Finset (ActualEdge n)} (hF : DisjointEdges F) {e : ActualEdge n}
    (he : e ∈ F) {x : Fin n} (hx : x = e.1 ∨ x = e.2) :
    ∀ L : List (Option (ActualEdge n)), (∀ e', some e' ∈ L → e' ∈ F) →
      (∃ e', some e' ∈ L ∧ (x = e'.1 ∨ x = e'.2)) → mateL L x = other e x := by
  intro L
  induction L with
  | nil => intro _ h; obtain ⟨e', h1, _⟩ := h; simp at h1
  | cons o L ih =>
    intro hsub hex
    cases o with
    | none =>
      simp only [mateL]
      apply ih (fun e' h => hsub e' (List.mem_cons_of_mem _ h))
      obtain ⟨e', h1, h2⟩ := hex
      rcases List.mem_cons.1 h1 with h | h
      · cases h
      · exact ⟨e', h, h2⟩
    | some e'' =>
      have he'' : e'' ∈ F := hsub e'' (List.mem_cons_self ..)
      simp only [mateL]
      by_cases h1 : x = e''.1
      · have : e'' = e := disj_eq hF he'' he (Or.inl h1) hx
        subst this; simp [other, h1]
      · by_cases h2 : x = e''.2
        · have : e'' = e := disj_eq hF he'' he (Or.inr h2) hx
          subst this; simp [other, h1, h2]
        · simp only [h1, h2, if_false]
          apply ih (fun e' h => hsub e' (List.mem_cons_of_mem _ h))
          obtain ⟨e', h3, h4⟩ := hex
          rcases List.mem_cons.1 h3 with h | h
          · cases h; exfalso; rcases h4 with h4 | h4
            · exact h1 h4
            · exact h2 h4
          · exact ⟨e', h, h4⟩
theorem mateL_out {x : Fin n} : ∀ L : List (Option (ActualEdge n)), inVB L x = false → mateL L x = x := by
  intro L
  induction L with
  | nil => intro _; rfl
  | cons o L ih =>
    intro h
    have h' : inVB L x = false := by
      unfold inVB at h ⊢; simp only [List.any_cons, Bool.or_eq_false_iff] at h; exact h.2
    cases o with
    | none => simp only [mateL]; exact ih h'
    | some e =>
      have h0 : onO x (some e) = false := by
        unfold inVB at h; simp only [List.any_cons, Bool.or_eq_false_iff] at h; exact h.1
      simp only [onO, decide_eq_false_iff_not, not_or] at h0
      simp only [mateL, h0.1, h0.2, if_false]
      exact ih h'
theorem mate_eq {s : BatchState n} {teb tz hl ht : Option (ActualEdge n)}
    (hD : DisjointEdges (FsE s teb tz hl ht)) (x : Fin n) :
    mateL (slots s teb tz hl ht) x = actualMate (FsE s teb tz hl ht) x := by
  by_cases hx : inVB (slots s teb tz hl ht) x = true
  · obtain ⟨e, he, hxe⟩ := inVB_iff.1 hx
    have heF : e ∈ FsE s teb tz hl ht := (mem_FsE e).2 he
    rw [actualMate_eq hD heF hxe]
    exact mateL_eq hD heF hxe _ (fun e' h => (mem_FsE e').2 h) ⟨e, he, hxe⟩
  · have hx' : inVB (slots s teb tz hl ht) x = false := by simpa using hx
    rw [mateL_out _ hx', actualMate_out]
    rw [ep_FsE]; exact hx
theorem Q_eq {F : Instance ℤ n} {s : BatchState n} {teb tz hl ht : Option (ActualEdge n)}
    (hD : DisjointEdges (FsE s teb tz hl ht)) (x : Fin n) :
    actualQ F (FsE s teb tz hl ht) x = QL F (slots s teb tz hl ht) x := by
  simp only [actualQ, QL, mate_eq hD]
theorem le_foldl_cap {α : Type} (p : α → Prop) [DecidablePred p] (h : α → ℤ) (y : WithTop ℤ) :
    ∀ (l : List α) (c : ℤ), y ≤ ((l.foldl (fun c f => if p f then min c (h f) else c) c : ℤ) :
      WithTop ℤ) ↔ (y ≤ (c : WithTop ℤ) ∧ ∀ f ∈ l, p f → y ≤ ((h f : ℤ) : WithTop ℤ)) := by
  intro l
  induction l with
  | nil => intro c; simp
  | cons f l ih =>
    intro c
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    rw [ih]
    by_cases hp : p f
    · simp only [hp, if_true, WithTop.coe_min, le_min_iff, forall_const]
      tauto
    · simp only [hp, if_false, IsEmpty.forall_iff, true_and]
theorem cap_eq {F : Instance ℤ n} {s : BatchState n} {teb tz hl ht : Option (ActualEdge n)} {I : ℤ}
    (hD : DisjointEdges (FsE s teb tz hl ht)) (w : Fin n) :
    batchCap F I (FsE s teb tz hl ht) w = ((kcap F I (slots s teb tz hl ht) w : ℤ) : WithTop ℤ) := by
  apply le_antisymm_iff.2
  have key : ∀ y : WithTop ℤ, y ≤ batchCap F I (FsE s teb tz hl ht) w ↔
      y ≤ ((kcap F I (slots s teb tz hl ht) w : ℤ) : WithTop ℤ) := by
    intro y
    unfold kcap
    rw [le_foldl_cap]
    unfold batchCap
    simp only [le_min_iff, Finset.le_inf_iff, List.mem_finRange, true_implies]
    have hmin : ((min I ((F.κ w).untopD I) : ℤ) : WithTop ℤ) = min (I : WithTop ℤ) (F.κ w) := by
      cases h : F.κ w with
      | top => simp
      | coe k => simp [WithTop.coe_min]
    rw [hmin, le_min_iff]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun f ⟨hf, hr⟩ => ?_⟩
      have := h2 f ((ep_FsE f).2 hf)
      rw [Q_eq hD] at this
      simpa [hr] using this
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun f hf => ?_⟩
      rw [Q_eq hD]
      split_ifs with hr
      · exact h2 f ⟨(ep_FsE f).1 hf, hr⟩
      · exact le_top
  exact ⟨(key _).1 le_rfl, (key _).2 le_rfl⟩
theorem th_eq {F : Instance ℤ n} {s : BatchState n} {teb tz hl ht : Option (ActualEdge n)} {I : ℤ} :
    (terminalA F I s.j ∩ endpoints (FsE s teb tz hl ht)) \
        endpoints (optEdges teb ∪ optEdges s.eb ∪ optEdges tz) = thE F s I teb tz hl ht := by
  ext x
  simp only [thE, Finset.mem_sdiff, Finset.mem_inter, mem_LA, ep_FsE, ep_out, Finset.mem_filter,
    Finset.mem_univ, true_and, Bool.not_eq_true, and_assoc]
theorem cardV_eq {F : Instance ℤ n} {s : BatchState n} {teb tz hl ht : Option (ActualEdge n)} {I : ℤ} :
    ((Finset.univ.filter fun y => F.isA y = false ∧ F.a y = I ∧ s.j < F.b y) \
        endpoints (FsE s teb tz hl ht)).card =
      (Finset.univ.filter fun y => F.isA y = false ∧ F.a y = I ∧ s.j < F.b y ∧
        inVB (slots s teb tz hl ht) y = false).card := by
  congr 1
  ext y
  simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, ep_FsE,
    Bool.not_eq_true]
  tauto
end WSR.MG
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace WSR
open TwoMasterRoommates.Capped
section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem ks_exists_pairing (n : ℕ) : ∀ s : Finset ι, s.card = 2 * n →
    ∃ f : ι → ι, ∀ x ∈ s, f x ∈ s ∧ f x ≠ x ∧ f (f x) = x := by
  induction n with
  | zero =>
    intro s hs
    refine ⟨id, ?_⟩
    intro x hx
    have : s = ∅ := Finset.card_eq_zero.mp (by omega)
    subst this; simp at hx
  | succ n ih =>
    intro s hs
    have h1 : 0 < s.card := by omega
    obtain ⟨a, ha⟩ := Finset.card_pos.mp h1
    have h2 : 0 < (s.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
    obtain ⟨b, hb⟩ := Finset.card_pos.mp h2
    have hba : b ≠ a := Finset.ne_of_mem_erase hb
    have hbs : b ∈ s := Finset.mem_of_mem_erase hb
    have h3 : ((s.erase a).erase b).card = 2 * n := by
      rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]; omega
    obtain ⟨g, hg⟩ := ih _ h3
    refine ⟨fun x => if x = a then b else if x = b then a else g x, ?_⟩
    intro x hx
    by_cases hxa : x = a
    · subst hxa; simp [hba, hbs]
    · by_cases hxb : x = b
      · subst hxb; simp [hxa, ha, Ne.symm hxa]
      · have hx' : x ∈ (s.erase a).erase b := by simp [hxa, hxb, hx]
        obtain ⟨g1, g2, g3⟩ := hg x hx'
        have hgb : g x ≠ b := Finset.ne_of_mem_erase g1
        have hga : g x ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase g1)
        have hgs : g x ∈ s := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase g1)
        simp [hxa, hxb, hga, hgb, g2, g3, hgs]
theorem ks_exists_pairs (K : Kernel ι ℤ) (t : ℤ) (e u : Option ι) (jj : ℕ) (h : TierOK K t e u jj) :
    ∃ s : Finset ι, s ⊆ rest K t e u ∧ s.card = 2 * jj ∧ (∀ w ∈ s, (t : WithTop ℤ) ≤ K.c w) ∧
      ∀ w ∈ rest K t e u, K.marked w = false → (t : WithTop ℤ) ≤ K.c w → w ∈ s := by
  obtain ⟨_, h2, h3⟩ := h
  have hsub : ((rest K t e u).filter fun w => K.marked w = false ∧ (t : WithTop ℤ) ≤ K.c w) ⊆
      ((rest K t e u).filter fun w => (t : WithTop ℤ) ≤ K.c w) := by
    intro w hw; simp only [Finset.mem_filter] at hw ⊢; exact ⟨hw.1, hw.2.2⟩
  obtain ⟨s, hs1, hs2, hs3⟩ := Finset.exists_subsuperset_card_eq hsub h2 h3
  refine ⟨s, fun w hw => (Finset.mem_filter.mp (hs2 hw)).1, hs3,
    fun w hw => (Finset.mem_filter.mp (hs2 hw)).2, ?_⟩
  intro w hw hm hc; exact hs1 (Finset.mem_filter.mpr ⟨hw, hm, hc⟩)
theorem ks_hall (r : ι → ℤ) (d : ι → WithTop ℤ) (n : ℕ) : ∀ A B : Finset ι, A.card = n →
    A.card ≤ B.card →
    (∀ τ : ℤ, (A.filter fun a => d a ≤ (τ : WithTop ℤ)).card ≤ (B.filter fun b => r b ≤ τ).card) →
    ∃ σ : ι → ι, (∀ a ∈ A, σ a ∈ B ∧ ((r (σ a) : ℤ) : WithTop ℤ) ≤ d a) ∧ Set.InjOn σ A := by
  induction n with
  | zero =>
    intro A B hA _ _
    have : A = ∅ := Finset.card_eq_zero.mp hA
    subst this
    exact ⟨id, by simp, by simp⟩
  | succ n ih =>
    intro A B hA hAB hH
    have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
    have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a, ha, hamin⟩ := Finset.exists_min_image A d hAne
    obtain ⟨b, hb, hbmin⟩ := Finset.exists_min_image B r hBne
    have hrb : ((r b : ℤ) : WithTop ℤ) ≤ d a := by
      cases hda : d a with
      | top => exact le_top
      | coe τ0 =>
        have hc := hH τ0
        have hpos : 0 < (A.filter fun a => d a ≤ (τ0 : WithTop ℤ)).card :=
          Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, by rw [hda]⟩⟩
        obtain ⟨b', hb'⟩ := Finset.card_pos.mp (lt_of_lt_of_le hpos hc)
        rw [Finset.mem_filter] at hb'
        exact WithTop.coe_le_coe.mpr (le_trans (hbmin b' hb'.1) hb'.2)
    have hA' : (A.erase a).card = n := by rw [Finset.card_erase_of_mem ha]; omega
    have hAB' : (A.erase a).card ≤ (B.erase b).card := by
      rw [Finset.card_erase_of_mem ha, Finset.card_erase_of_mem hb]; omega
    have hH' : ∀ τ : ℤ, ((A.erase a).filter fun a => d a ≤ (τ : WithTop ℤ)).card ≤
        ((B.erase b).filter fun b => r b ≤ τ).card := by
      intro τ
      by_cases hτ : d a ≤ (τ : WithTop ℤ)
      · have hma : a ∈ A.filter (fun a => d a ≤ (τ : WithTop ℤ)) := Finset.mem_filter.mpr ⟨ha, hτ⟩
        have hmb : b ∈ B.filter (fun b => r b ≤ τ) :=
          Finset.mem_filter.mpr ⟨hb, WithTop.coe_le_coe.mp (le_trans hrb hτ)⟩
        rw [Finset.filter_erase, Finset.filter_erase, Finset.card_erase_of_mem hma,
          Finset.card_erase_of_mem hmb]
        have := hH τ; omega
      · have : ((A.erase a).filter fun a => d a ≤ (τ : WithTop ℤ)) = ∅ := by
          apply Finset.filter_eq_empty_iff.mpr
          intro x hx hx'
          exact hτ (le_trans (hamin x (Finset.mem_of_mem_erase hx)) hx')
        rw [this]; simp
    obtain ⟨σ', hσ1, hσ2⟩ := ih (A.erase a) (B.erase b) hA' hAB' hH'
    refine ⟨fun x => if x = a then b else σ' x, ?_, ?_⟩
    · intro x hx
      by_cases hxa : x = a
      · subst hxa; simp [hb, hrb]
      · have := hσ1 x (Finset.mem_erase.mpr ⟨hxa, hx⟩)
        simp only [hxa, if_false]
        exact ⟨Finset.mem_of_mem_erase this.1, this.2⟩
    · intro x hx y hy hxy
      simp only at hxy
      by_cases hxa : x = a
      · by_cases hya : y = a
        · rw [hxa, hya]
        · rw [if_pos hxa, if_neg hya] at hxy
          have := (hσ1 y (Finset.mem_erase.mpr ⟨hya, hy⟩)).1
          rw [← hxy] at this; simp at this
      · by_cases hya : y = a
        · rw [if_neg hxa, if_pos hya] at hxy
          have := (hσ1 x (Finset.mem_erase.mpr ⟨hxa, hx⟩)).1
          rw [hxy] at this; simp at this
        · rw [if_neg hxa, if_neg hya] at hxy
          exact hσ2 (Finset.mem_erase.mpr ⟨hxa, hx⟩) (Finset.mem_erase.mpr ⟨hya, hy⟩) hxy
noncomputable def hv (K : Kernel ι ℤ) (M : ι → ι) (D : ι → WithTop ℤ) (τ : ℤ) (x : ι) : ℤ :=
  (if K.kind x = .token ∧ M x = x ∧ K.r x ≤ τ then 1 else 0) -
  (if K.kind x = .active ∧ M x = x ∧ D x ≤ (τ : WithTop ℤ) then 1 else 0)
noncomputable def HH (K : Kernel ι ℤ) (M : ι → ι) (D : ι → WithTop ℤ) (τ : ℤ) : ℤ :=
  ∑ x, hv K M D τ x
def QQ (K : Kernel ι ℤ) (M : ι → ι) (D : ι → WithTop ℤ) (w : ι) : WithTop ℤ :=
  if M w = w then D w else (K.r (M w) : WithTop ℤ)
def pairM (s : Finset ι) (f M : ι → ι) (x : ι) : ι := if x ∈ s then f x else M x
def edgeM (u v : ι) (M : ι → ι) (x : ι) : ι := if x = u then v else if x = v then u else M x
def edgeD (K : Kernel ι ℤ) (t : ℤ) (v : ι) (D : ι → WithTop ℤ) (x : ι) : WithTop ℤ :=
  if t < K.r x ∧ K.r x < K.r v then min (K.c x) (t : WithTop ℤ) else D x
theorem ks_S0_eq (K : Kernel ι ℤ) (τ : ℤ) : S0 K τ = ∑ x, ((if K.kind x = .token ∧ K.r x ≤ τ then 1 else 0) -
    (if K.kind x = .active ∧ dz K x ≤ (τ : WithTop ℤ) then 1 else 0) : ℤ) := by
  rw [Finset.sum_sub_distrib, S0, Finset.card_filter, Finset.card_filter]; push_cast; rfl
theorem ks_HH_id (K : Kernel ι ℤ) (τ : ℤ) : HH K id (dz K) τ = S0 K τ := by
  rw [ks_S0_eq, HH]; apply Finset.sum_congr rfl; intro x _; simp [hv]
theorem ks_HH_card (K : Kernel ι ℤ) (M : ι → ι) (D : ι → WithTop ℤ) (τ : ℤ) : HH K M D τ =
    ((Finset.univ.filter fun x => K.kind x = .token ∧ M x = x ∧ K.r x ≤ τ).card : ℤ) -
    ((Finset.univ.filter fun x => K.kind x = .active ∧ M x = x ∧ D x ≤ (τ : WithTop ℤ)).card : ℤ) := by
  rw [HH, Finset.card_filter, Finset.card_filter]; push_cast
  rw [← Finset.sum_sub_distrib]; rfl
theorem ks_pair_invol {M f : ι → ι} {s : Finset ι} (hf : ∀ x ∈ s, f x ∈ s ∧ f x ≠ x ∧ f (f x) = x)
    (hsM : ∀ x ∈ s, M x = x) (hM : ∀ x, M (M x) = x) (x : ι) :
    pairM s f M (pairM s f M x) = x := by
  unfold pairM
  by_cases hx : x ∈ s
  · simp only [hx, if_true, (hf x hx).1, (hf x hx).2.2]
  · have hMx : M x ∉ s := by
      intro h; have h1 := hsM _ h; rw [hM x] at h1; rw [← h1] at h; exact hx h
    simp only [hx, hMx, if_false, hM]
theorem ks_pair_hv (K : Kernel ι ℤ) {M f : ι → ι} {s : Finset ι} {D : ι → WithTop ℤ} {t τ : ℤ}
    (hf : ∀ x ∈ s, f x ∈ s ∧ f x ≠ x ∧ f (f x) = x)
    (hs : ∀ x ∈ s, K.kind x = .active ∧ M x = x ∧ D x = (t : WithTop ℤ)) (x : ι) :
    hv K (pairM s f M) D τ x = hv K M D τ x + (if x ∈ s ∧ t ≤ τ then 1 else 0) := by
  unfold hv pairM
  by_cases hx : x ∈ s
  · obtain ⟨h1, h2, h3⟩ := hs x hx
    have hfx := (hf x hx).2.1
    simp only [hx, if_true, hfx, h2, h3, h1, WithTop.coe_le_coe]
    by_cases ht : t ≤ τ <;> simp [ht]
  · simp [hx]
theorem ks_pair_H (K : Kernel ι ℤ) {M f : ι → ι} {s : Finset ι} {D : ι → WithTop ℤ} {t τ : ℤ}
    (hf : ∀ x ∈ s, f x ∈ s ∧ f x ≠ x ∧ f (f x) = x)
    (hs : ∀ x ∈ s, K.kind x = .active ∧ M x = x ∧ D x = (t : WithTop ℤ)) :
    HH K (pairM s f M) D τ = HH K M D τ + (s.card : ℤ) * (if t ≤ τ then 1 else 0) := by
  unfold HH
  rw [Finset.sum_congr rfl (fun x _ => ks_pair_hv K hf hs x), Finset.sum_add_distrib]
  congr 1
  by_cases h : t ≤ τ
  · simp [h]
  · simp [h]
theorem ks_pair_Q (K : Kernel ι ℤ) {M f : ι → ι} {s : Finset ι} {D : ι → WithTop ℤ} {t : ℤ}
    (hf : ∀ x ∈ s, f x ∈ s ∧ f x ≠ x ∧ f (f x) = x)
    (hs : ∀ x ∈ s, K.kind x = .active ∧ M x = x ∧ D x = (t : WithTop ℤ))
    (hsr : ∀ x ∈ s, K.r x = t) (x : ι) : QQ K (pairM s f M) D x = QQ K M D x := by
  unfold QQ pairM
  by_cases hx : x ∈ s
  · obtain ⟨h1, h2, h3⟩ := hs x hx
    simp only [hx, if_true, (hf x hx).2.1, if_false, h2, h3, hsr _ (hf x hx).1]
  · simp only [hx, if_false]
noncomputable def icnt (K : Kernel ι ℤ) (t : ℤ) (v : ι) (τ : ℤ) : ℤ :=
  ((Finset.univ.filter fun w => K.kind w = .active ∧ t < K.r w ∧ K.r w < K.r v ∧
      min (K.c w) (t : WithTop ℤ) ≤ (τ : WithTop ℤ) ∧ (τ : WithTop ℤ) < dz K w).card : ℤ)
noncomputable def vterm (K : Kernel ι ℤ) (v : ι) (τ : ℤ) : ℤ :=
  (if K.kind v = .active ∧ dz K v ≤ (τ : WithTop ℤ) then 1 else 0) -
  (if K.kind v = .token ∧ K.r v ≤ τ then 1 else 0)
theorem ks_edge_hv (K : Kernel ι ℤ) {M : ι → ι} {D : ι → WithTop ℤ} {t τ : ℤ} {u v : ι}
    (hua : K.kind u = .active) (huM : M u = u) (huD : D u = (t : WithTop ℤ)) (hur : K.r u = t)
    (hvM : M v = v) (hvD : D v = dz K v) (huv : u ≠ v)
    (hint : ∀ x, t < K.r x → K.r x < K.r v → M x = x ∧ D x = dz K x) (x : ι) :
    hv K (edgeM u v M) (edgeD K t v D) τ x = hv K M D τ x + ((if x = u ∧ t ≤ τ then 1 else 0) +
      (if x = v then vterm K v τ else 0) -
      (if K.kind x = .active ∧ t < K.r x ∧ K.r x < K.r v ∧
        min (K.c x) (t : WithTop ℤ) ≤ (τ : WithTop ℤ) ∧ (τ : WithTop ℤ) < dz K x then 1 else 0)) := by
  unfold hv edgeM edgeD vterm
  by_cases hxu : x = u
  · subst hxu
    simp only [if_true, huv, if_false, hua, huM, huD, hur, lt_irrefl, false_and, and_false,
      WithTop.coe_le_coe, true_and]
    by_cases ht : t ≤ τ <;> simp [ht, huv, Ne.symm huv]
  · by_cases hxv : x = v
    · subst hxv
      simp only [hxu, if_false, if_true, hvM, hvD, lt_irrefl, false_and, and_false, true_and]
      simp only [huv, false_and, and_false, if_false]
      ring
    · simp only [hxu, hxv, if_false, false_and, add_zero, zero_add]
      by_cases hi : t < K.r x ∧ K.r x < K.r v
      · obtain ⟨hx1, hx2⟩ := hint x hi.1 hi.2
        simp only [hi, and_self, if_true, hx1, hx2, true_and]
        have hmin : min (K.c x) (t : WithTop ℤ) ≤ dz K x := by
          unfold dz; exact min_le_min le_rfl (WithTop.coe_le_coe.mpr (le_of_lt hi.1))
        by_cases ha : K.kind x = .active
        · simp only [ha, true_and]
          by_cases h1 : dz K x ≤ (τ : WithTop ℤ)
          · have h2 : min (K.c x) (t : WithTop ℤ) ≤ (τ : WithTop ℤ) := le_trans hmin h1
            simp [h1, h2]
          · have h1' : (τ : WithTop ℤ) < dz K x := lt_of_not_ge h1
            by_cases h2 : min (K.c x) (t : WithTop ℤ) ≤ (τ : WithTop ℤ)
            · simp [h1, h2, h1']
            · simp [h1, h2]
        · simp [ha]
      · simp only [hi, if_false]
        have : ¬ (K.kind x = .active ∧ t < K.r x ∧ K.r x < K.r v ∧
            min (K.c x) (t : WithTop ℤ) ≤ (τ : WithTop ℤ) ∧ (τ : WithTop ℤ) < dz K x) :=
          fun h => hi ⟨h.2.1, h.2.2.1⟩
        rw [if_neg this]; ring
theorem ks_edge_H (K : Kernel ι ℤ) {M : ι → ι} {D : ι → WithTop ℤ} {t τ : ℤ} {u v : ι}
    (hua : K.kind u = .active) (huM : M u = u) (huD : D u = (t : WithTop ℤ)) (hur : K.r u = t)
    (hvM : M v = v) (hvD : D v = dz K v) (huv : u ≠ v)
    (hint : ∀ x, t < K.r x → K.r x < K.r v → M x = x ∧ D x = dz K x) :
    HH K (edgeM u v M) (edgeD K t v D) τ =
      HH K M D τ + (if t ≤ τ then 1 else 0) + vterm K v τ - icnt K t v τ := by
  unfold HH
  rw [Finset.sum_congr rfl (fun x _ => ks_edge_hv K hua huM huD hur hvM hvD huv hint x),
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, icnt, Finset.card_filter]
  push_cast
  have h1 : (∑ x : ι, (if x = u ∧ t ≤ τ then (1 : ℤ) else 0)) = if t ≤ τ then 1 else 0 := by
    by_cases ht : t ≤ τ <;> simp [ht]
  have h2 : (∑ x : ι, (if x = v then vterm K v τ else 0)) = vterm K v τ := by simp
  rw [h1, h2]; ring
theorem ks_edge_Q_u (K : Kernel ι ℤ) {M : ι → ι} {D : ι → WithTop ℤ} {t : ℤ} {u v : ι} (huv : u ≠ v) :
    QQ K (edgeM u v M) (edgeD K t v D) u = (K.r v : WithTop ℤ) := by
  unfold QQ edgeM; simp [Ne.symm huv]
theorem ks_edge_Q_v (K : Kernel ι ℤ) {M : ι → ι} {D : ι → WithTop ℤ} {t : ℤ} {u v : ι} (huv : u ≠ v) :
    QQ K (edgeM u v M) (edgeD K t v D) v = (K.r u : WithTop ℤ) := by
  unfold QQ edgeM; simp [Ne.symm huv, huv]
theorem ks_edge_Q_le (K : Kernel ι ℤ) {M : ι → ι} {D : ι → WithTop ℤ} {t : ℤ} {u v x : ι}
    (hxu : x ≠ u) (hxv : x ≠ v)
    (hint : ∀ x, t < K.r x → K.r x < K.r v → M x = x ∧ D x = dz K x) :
    QQ K (edgeM u v M) (edgeD K t v D) x ≤ QQ K M D x := by
  unfold QQ edgeM edgeD
  simp only [hxu, hxv, if_false]
  by_cases hM : M x = x
  · simp only [hM, if_true]
    by_cases hi : t < K.r x ∧ K.r x < K.r v
    · rw [if_pos hi, (hint x hi.1 hi.2).2]
      unfold dz; exact min_le_min le_rfl (WithTop.coe_le_coe.mpr (le_of_lt hi.1))
    · rw [if_neg hi]
  · simp only [hM, if_false, le_refl]
theorem ks_edge_Q_int (K : Kernel ι ℤ) {M : ι → ι} {D : ι → WithTop ℤ} {t : ℤ} {u v x : ι}
    (hxu : x ≠ u) (hxv : x ≠ v) (h1 : t < K.r x) (h2 : K.r x < K.r v)
    (hint : ∀ x, t < K.r x → K.r x < K.r v → M x = x ∧ D x = dz K x) :
    QQ K (edgeM u v M) (edgeD K t v D) x ≤ (t : WithTop ℤ) := by
  unfold QQ edgeM edgeD
  simp only [hxu, hxv, if_false, (hint x h1 h2).1, if_true, h1, h2, and_self]
  exact min_le_right _ _
theorem ks_icnt_lo (K : Kernel ι ℤ) {t τ : ℤ} (v : ι) (h : τ < t) : icnt K t v τ = 0 := by
  unfold icnt
  rw [Finset.card_eq_zero.mpr]; · simp
  apply Finset.filter_eq_empty_iff.mpr
  intro w _ hw
  obtain ⟨_, _, _, h1, h2⟩ := hw
  rcases le_total (K.c w) (t : WithTop ℤ) with hc | hc
  · rw [min_eq_left hc] at h1
    have : dz K w ≤ K.c w := min_le_left _ _
    exact absurd (lt_of_lt_of_le h2 (le_trans this h1)) (lt_irrefl _)
  · rw [min_eq_right hc] at h1
    exact absurd (WithTop.coe_le_coe.mp h1) (not_le.mpr h)
theorem ks_icnt_hi (K : Kernel ι ℤ) {t τ : ℤ} (v : ι) (h : K.r v ≤ τ) : icnt K t v τ = 0 := by
  unfold icnt
  rw [Finset.card_eq_zero.mpr]; · simp
  apply Finset.filter_eq_empty_iff.mpr
  intro w _ hw
  obtain ⟨_, _, h3, _, h2⟩ := hw
  have : dz K w ≤ (K.r w : WithTop ℤ) := min_le_right _ _
  have h4 := lt_of_lt_of_le h2 this
  have h5 : τ < K.r w := WithTop.coe_lt_coe.mp h4
  omega
theorem ks_vterm_lo (K : Kernel ι ℤ) {t τ : ℤ} {v : ι} (h : τ < t) (htv : t < K.r v)
    (hcv : K.kind v = .active → (t : WithTop ℤ) ≤ K.c v) : vterm K v τ = 0 := by
  unfold vterm
  have h1 : ¬ (K.kind v = .active ∧ dz K v ≤ (τ : WithTop ℤ)) := by
    rintro ⟨ha, hd⟩
    have : (t : WithTop ℤ) ≤ dz K v :=
      le_min (hcv ha) (WithTop.coe_le_coe.mpr (le_of_lt htv))
    exact absurd (WithTop.coe_le_coe.mp (le_trans this hd)) (not_le.mpr h)
  have h2 : ¬ (K.kind v = .token ∧ K.r v ≤ τ) := fun h' => by omega
  rw [if_neg h1, if_neg h2]; rfl
theorem ks_vterm_mid (K : Kernel ι ℤ) {τ : ℤ} {v : ι} (h : τ < K.r v) :
    vterm K v τ = if K.kind v = .active ∧ dz K v ≤ (τ : WithTop ℤ) then 1 else 0 := by
  unfold vterm
  have h2 : ¬ (K.kind v = .token ∧ K.r v ≤ τ) := fun h' => by omega
  rw [if_neg h2]; ring
theorem ks_vterm_hi (K : Kernel ι ℤ) {τ : ℤ} {v : ι} (h : K.r v ≤ τ) (hvo : K.kind v ≠ .optional) :
    vterm K v τ = if K.kind v = .active then 1 else -1 := by
  unfold vterm
  have hd : dz K v ≤ (τ : WithTop ℤ) := le_trans (min_le_right _ _) (WithTop.coe_le_coe.mpr h)
  cases hk : K.kind v with
  | active => simp [hd]
  | token => simp [h]
  | optional => exact absurd hk hvo
theorem ks_mem_rest {K : Kernel ι ℤ} {t : ℤ} {e u : Option ι} {w : ι} :
    w ∈ rest K t e u ↔ K.kind w = .active ∧ K.r w = t ∧ e ≠ some w ∧ u ≠ some w := by
  simp only [rest, Finset.mem_filter, Finset.mem_univ, true_and]
structure Basic (K : Kernel ι ℤ) (M : ι → ι) (D : ι → WithTop ℤ) : Prop where
  invol : ∀ x, M (M x) = x
  nopt : ∀ x, M x ≠ x → K.kind x ≠ .optional
  perm : ∀ x, M x ≠ x → KPermitted K x (M x)
  cap : ∀ w, K.kind w = .active → M w ≠ w → (K.r (M w) : WithTop ℤ) ≤ K.c w
  dle : ∀ w, K.kind w = .active → M w = w → D w ≤ dz K w
structure Inv (K : Kernel ι ℤ) (t : ℤ) (e : Option ι) (k : ℕ) (M : ι → ι) (D : ι → WithTop ℤ) :
    Prop where
  b : Basic K M D
  stab : ∀ a c, a ≠ c → K.kind a = .active → K.kind c = .active →
    ¬ ((K.r c : WithTop ℤ) < QQ K M D a ∧ (K.r a : WithTop ℤ) < QQ K M D c)
  qb : ∀ z, K.kind z = .active → K.r z ≤ t → QQ K M D z ≤ (t : WithTop ℤ)
  fut : ∀ x, t < K.r x → M x = x ∧ D x = dz K x
  cur : ∀ x, K.r x = t → e ≠ some x → M x = x ∧ D x = dz K x
  lab : ∀ v, e = some v → M v ≠ v
  mkd : ∀ w, K.kind w = .active → M w = w → K.r w < t → K.marked w = true
  hlo : ∀ τ : ℤ, τ < t → 0 ≤ HH K M D τ
  hhi : ∀ τ : ℤ, t ≤ τ → HH K M D τ = S0 K τ + 2 * (k : ℤ)
theorem ks_pair_basic (K : Kernel ι ℤ) {M f : ι → ι} {s : Finset ι} {D : ι → WithTop ℤ} {t : ℤ}
    (B : Basic K M D) (hf : ∀ x ∈ s, f x ∈ s ∧ f x ≠ x ∧ f (f x) = x)
    (hs : ∀ x ∈ s, K.kind x = .active ∧ M x = x ∧ D x = (t : WithTop ℤ))
    (hsr : ∀ x ∈ s, K.r x = t) (hsc : ∀ x ∈ s, (t : WithTop ℤ) ≤ K.c x) :
    Basic K (pairM s f M) D := by
  refine ⟨ks_pair_invol hf (fun x hx => (hs x hx).2.1) B.invol, ?_, ?_, ?_, ?_⟩
  · intro x hx
    by_cases hxs : x ∈ s
    · rw [(hs x hxs).1]; simp
    · unfold pairM at hx; rw [if_neg hxs] at hx; exact B.nopt x hx
  · intro x hx
    by_cases hxs : x ∈ s
    · unfold pairM; rw [if_pos hxs]
      exact Or.inl ⟨(hs x hxs).1, (hs (f x) (hf x hxs).1).1⟩
    · unfold pairM at hx ⊢; rw [if_neg hxs] at hx ⊢; exact B.perm x hx
  · intro w hw hx
    by_cases hxs : w ∈ s
    · unfold pairM; rw [if_pos hxs, hsr _ (hf w hxs).1]; exact hsc w hxs
    · unfold pairM at hx ⊢; rw [if_neg hxs] at hx ⊢; exact B.cap w hw hx
  · intro w hw hx
    by_cases hxs : w ∈ s
    · unfold pairM at hx; rw [if_pos hxs] at hx; exact absurd hx (hf w hxs).2.1
    · unfold pairM at hx; rw [if_neg hxs] at hx; exact B.dle w hw hx
theorem ks_edge_basic (K : Kernel ι ℤ) {M : ι → ι} {D : ι → WithTop ℤ} {t : ℤ} {u v : ι}
    (B : Basic K M D) (hua : K.kind u = .active) (huM : M u = u) (hvM : M v = v) (huv : u ≠ v)
    (hvo : K.kind v ≠ .optional) (hpuv : KPermitted K u v) (hpvu : KPermitted K v u)
    (hcu : (K.r v : WithTop ℤ) ≤ K.c u) (hcv : K.kind v = .active → (K.r u : WithTop ℤ) ≤ K.c v)
    (hint : ∀ x, t < K.r x → K.r x < K.r v → M x = x ∧ D x = dz K x) :
    Basic K (edgeM u v M) (edgeD K t v D) := by
  have hne : ∀ x, x ≠ u → x ≠ v → edgeM u v M x = M x := by
    intro x h1 h2; unfold edgeM; rw [if_neg h1, if_neg h2]
  have hu' : edgeM u v M u = v := by unfold edgeM; simp
  have hv' : edgeM u v M v = u := by unfold edgeM; simp [Ne.symm huv]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    by_cases hxu : x = u
    · subst hxu; rw [hu', hv']
    · by_cases hxv : x = v
      · subst hxv; rw [hv', hu']
      · rw [hne x hxu hxv]
        have h1 : M x ≠ u := by intro h; rw [← h, B.invol] at huM; exact hxu (huM.trans h)
        have h2 : M x ≠ v := by intro h; rw [← h, B.invol] at hvM; exact hxv (hvM.trans h)
        rw [hne _ h1 h2, B.invol]
  · intro x hx
    by_cases hxu : x = u
    · rw [hxu, hua]; simp
    · by_cases hxv : x = v
      · rw [hxv]; exact hvo
      · rw [hne x hxu hxv] at hx; exact B.nopt x hx
  · intro x hx
    by_cases hxu : x = u
    · rw [hxu, hu']; exact hpuv
    · by_cases hxv : x = v
      · rw [hxv, hv']; exact hpvu
      · rw [hne x hxu hxv] at hx ⊢; exact B.perm x hx
  · intro w hw hx
    by_cases hxu : w = u
    · rw [hxu, hu']; exact hcu
    · by_cases hxv : w = v
      · rw [hxv, hv']; rw [hxv] at hw; exact hcv hw
      · rw [hne w hxu hxv] at hx ⊢; exact B.cap w hw hx
  · intro w hw hx
    by_cases hxu : w = u
    · rw [hxu, hu'] at hx; exact absurd hx.symm huv
    · by_cases hxv : w = v
      · rw [hxv, hv'] at hx; exact absurd hx huv
      · rw [hne w hxu hxv] at hx
        unfold edgeD
        by_cases hi : t < K.r w ∧ K.r w < K.r v
        · rw [if_pos hi]
          unfold dz; exact min_le_min le_rfl (WithTop.coe_le_coe.mpr (le_of_lt hi.1))
        · rw [if_neg hi]; exact B.dle w hw hx
theorem ks_Delta_eq (K : Kernel ι ℤ) (t : ℤ) (v : ι) (τ : ℤ) : Delta K t v τ =
    1 + (if K.kind v = .active ∧ dz K v ≤ (τ : WithTop ℤ) then 1 else 0) - icnt K t v τ := rfl
theorem ks_init (K : Kernel ι ℤ) (R : ℤ) (hr : ∀ x, K.kind x ≠ .optional → 0 ≤ K.r x ∧ K.r x < R)
    (h0 : 0 ≤ S0 K (-1)) : Inv K 0 none 0 id (dz K) := by
  have htk : ∀ σ : ℤ, σ < 0 → (Finset.univ.filter fun x => K.kind x = .token ∧ K.r x ≤ σ) = ∅ := by
    intro σ hσ
    apply Finset.filter_eq_empty_iff.mpr
    intro x _ hx
    have := (hr x (by rw [hx.1]; simp)).1
    omega
  refine ⟨⟨fun _ => rfl, fun x h => absurd rfl h, fun x h => absurd rfl h, fun w _ h => absurd rfl h,
    fun w _ _ => le_rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a c _ _ _ hh
    obtain ⟨h1, h2⟩ := hh
    simp only [QQ, id, if_true] at h1 h2
    have h3 := WithTop.coe_lt_coe.mp (lt_of_lt_of_le h1 (min_le_right _ _))
    have h4 := WithTop.coe_lt_coe.mp (lt_of_lt_of_le h2 (min_le_right _ _))
    omega
  · intro z _ hz
    simp only [QQ, id, if_true]
    exact le_trans (min_le_right _ _) (WithTop.coe_le_coe.mpr hz)
  · intro x _; exact ⟨rfl, rfl⟩
  · intro x _ _; exact ⟨rfl, rfl⟩
  · intro v h; exact absurd h (by simp)
  · intro w hw _ hlt
    have := (hr w (by rw [hw]; simp)).1
    omega
  · intro τ hτ
    rw [ks_HH_id]
    have hsub : (Finset.univ.filter fun w => K.kind w = .active ∧ dz K w ≤ (τ : WithTop ℤ)) ⊆
        (Finset.univ.filter fun w => K.kind w = .active ∧ dz K w ≤ ((-1 : ℤ) : WithTop ℤ)) := by
      intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact ⟨hw.1, le_trans hw.2 (WithTop.coe_le_coe.mpr (by omega))⟩
    have hc := Finset.card_le_card hsub
    unfold S0 at h0 ⊢
    rw [htk τ hτ] at ⊢
    rw [htk (-1) (by norm_num)] at h0
    simp only [Finset.card_empty, Nat.cast_zero, zero_sub] at h0 ⊢
    have : ((Finset.univ.filter fun w => K.kind w = .active ∧ dz K w ≤ (τ : WithTop ℤ)).card : ℤ) ≤
        ((Finset.univ.filter fun w => K.kind w = .active ∧ dz K w ≤ ((-1 : ℤ) : WithTop ℤ)).card : ℤ) := by
      exact_mod_cast hc
    linarith
  · intro τ _
    rw [ks_HH_id]; simp
theorem ks_next (K : Kernel ι ℤ) {t : ℤ} {e : Option ι} {k jj : ℕ} {M : ι → ι} {D : ι → WithTop ℤ}
    (I : Inv K t e k M D) (hT : TierOK K t e none jj) (hS : 0 ≤ S0 K t + 2 * ((k + jj : ℕ) : ℤ)) :
    ∃ M' D', Inv K (t + 1) none (k + jj) M' D' := by
  obtain ⟨s, hsr, hsc, hsc2, hsall⟩ := ks_exists_pairs K t e none jj hT
  obtain ⟨f, hf⟩ := ks_exists_pairing jj s hsc
  have hmem : ∀ w ∈ s, K.kind w = .active ∧ K.r w = t ∧ e ≠ some w := fun w hw =>
    let h := ks_mem_rest.mp (hsr hw); ⟨h.1, h.2.1, h.2.2.1⟩
  have hsrt : ∀ w ∈ s, K.r w = t := fun w hw => (hmem w hw).2.1
  have hs : ∀ w ∈ s, K.kind w = .active ∧ M w = w ∧ D w = (t : WithTop ℤ) := by
    intro w hw
    obtain ⟨h1, h2, h3⟩ := hmem w hw
    obtain ⟨h4, h5⟩ := I.cur w h2 h3
    refine ⟨h1, h4, ?_⟩
    rw [h5]; unfold dz; rw [h2]; exact min_eq_right (hsc2 w hw)
  have hQ : QQ K (pairM s f M) D = QQ K M D := funext (ks_pair_Q K hf hs hsrt)
  have hP : ∀ x, x ∉ s → pairM s f M x = M x := fun x hx => by unfold pairM; rw [if_neg hx]
  have hPs : ∀ x, x ∈ s → pairM s f M x ≠ x := fun x hx => by
    unfold pairM; rw [if_pos hx]; exact (hf x hx).2.1
  refine ⟨pairM s f M, D, ks_pair_basic K I.b hf hs hsrt hsc2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hQ]; exact I.stab
  · intro z hz hrz
    rw [hQ]
    by_cases h : K.r z ≤ t
    · exact le_trans (I.qb z hz h) (WithTop.coe_le_coe.mpr (by omega))
    · obtain ⟨h1, h2⟩ := I.fut z (by omega)
      unfold QQ; rw [if_pos h1, h2]
      exact le_trans (min_le_right _ _) (WithTop.coe_le_coe.mpr hrz)
  · intro x hx
    have hxs : x ∉ s := fun h => by have := hsrt x h; omega
    rw [hP x hxs]; exact I.fut x (by omega)
  · intro x hx _
    have hxs : x ∉ s := fun h => by have := hsrt x h; omega
    rw [hP x hxs]; exact I.fut x (by omega)
  · intro v h; exact absurd h (by simp)
  · intro w hw hM hlt
    have hws : w ∉ s := fun h => hPs w h hM
    rw [hP w hws] at hM
    rcases lt_or_eq_of_le (show K.r w ≤ t by omega) with h | h
    · exact I.mkd w hw hM h
    · have he : e ≠ some w := fun he => I.lab w he hM
      have hwr : w ∈ rest K t e none := ks_mem_rest.mpr ⟨hw, h, he, by simp⟩
      by_cases hc : K.c w < (t : WithTop ℤ)
      · exact hT.1 w hwr hc
      · cases hm : K.marked w
        · exact absurd (hsall w hwr hm (not_lt.mp hc)) hws
        · rfl
  · intro τ hτ
    rw [ks_pair_H K hf hs]
    rcases lt_or_eq_of_le (show τ ≤ t by omega) with h | h
    · rw [if_neg (by omega)]; have := I.hlo τ h; linarith
    · rw [if_pos (by omega), I.hhi τ (by omega), hsc, h]
      push_cast at hS ⊢; linarith
  · intro τ hτ
    rw [ks_pair_H K hf hs, if_pos (by omega), I.hhi τ (by omega), hsc]; push_cast; ring
theorem ks_jump (K : Kernel ι ℤ) {t : ℤ} {e : Option ι} {k jj : ℕ} {u v : ι} {M : ι → ι}
    {D : ι → WithTop ℤ}
    (I : Inv K t e k M D) (hua : K.kind u = .active) (hur : K.r u = t) (heu : e ≠ some u)
    (hT : TierOK K t e (some u) jj) (hJ : JumpOK K t e (k + jj) u v) :
    ∃ M' D', Inv K (K.r v) (some v) (k + jj + (if K.kind v = .active then 1 else 0)) M' D' := by
  obtain ⟨hvu, _, hvo, htv, htok, hcu, hcv, hintm, _, hhall⟩ := hJ
  obtain ⟨s, hsr, hsc, hsc2, hsall⟩ := ks_exists_pairs K t e (some u) jj hT
  obtain ⟨f, hf⟩ := ks_exists_pairing jj s hsc
  have hmem : ∀ w ∈ s, K.kind w = .active ∧ K.r w = t ∧ e ≠ some w ∧ w ≠ u := fun w hw =>
    let h := ks_mem_rest.mp (hsr hw); ⟨h.1, h.2.1, h.2.2.1, fun h' => h.2.2.2 (by rw [h'])⟩
  have hsrt : ∀ w ∈ s, K.r w = t := fun w hw => (hmem w hw).2.1
  have hs : ∀ w ∈ s, K.kind w = .active ∧ M w = w ∧ D w = (t : WithTop ℤ) := by
    intro w hw
    obtain ⟨h1, h2, h3, _⟩ := hmem w hw
    obtain ⟨h4, h5⟩ := I.cur w h2 h3
    refine ⟨h1, h4, ?_⟩
    rw [h5]; unfold dz; rw [h2]; exact min_eq_right (hsc2 w hw)
  have huv : u ≠ v := Ne.symm hvu
  have hus : u ∉ s := fun h => (hmem u h).2.2.2 rfl
  obtain ⟨huM, huD⟩ := I.cur u hur heu
  have hcu' : (t : WithTop ℤ) ≤ K.c u := le_trans (WithTop.coe_le_coe.mpr htv.le) hcu
  have huD' : D u = (t : WithTop ℤ) := by rw [huD]; unfold dz; rw [hur]; exact min_eq_right hcu'
  obtain ⟨hvM, hvD⟩ := I.fut v htv
  have hP : ∀ x, x ∉ s → pairM s f M x = M x := fun x hx => by unfold pairM; rw [if_neg hx]
  have hPs : ∀ x, x ∈ s → pairM s f M x ≠ x := fun x hx => by
    unfold pairM; rw [if_pos hx]; exact (hf x hx).2.1
  have hvs : v ∉ s := fun h => by have := hsrt v h; omega
  have hM1u : pairM s f M u = u := by rw [hP u hus, huM]
  have hM1v : pairM s f M v = v := by rw [hP v hvs, hvM]
  have hint : ∀ x, t < K.r x → K.r x < K.r v → pairM s f M x = x ∧ D x = dz K x := by
    intro x h1 _
    have hxs : x ∉ s := fun h => by have := hsrt x h; omega
    exact ⟨by rw [hP x hxs]; exact (I.fut x h1).1, (I.fut x h1).2⟩
  have B1 := ks_pair_basic K I.b hf hs hsrt hsc2
  have hQ1 : QQ K (pairM s f M) D = QQ K M D := funext (ks_pair_Q K hf hs hsrt)
  have hpuv : KPermitted K u v := by
    by_cases hva : K.kind v = .active
    · exact Or.inl ⟨hua, hva⟩
    · have htk : K.kind v = .token := by cases h : K.kind v <;> simp_all
      exact Or.inr (Or.inl ⟨hua, htok htk, hva⟩)
  have hpvu : KPermitted K v u := by
    by_cases hva : K.kind v = .active
    · exact Or.inl ⟨hva, hua⟩
    · have htk : K.kind v = .token := by cases h : K.kind v <;> simp_all
      exact Or.inr (Or.inr (Or.inl ⟨hua, htok htk, hva⟩))
  have hcv' : K.kind v = .active → (K.r u : WithTop ℤ) ≤ K.c v := fun h => by rw [hur]; exact hcv h
  have B' := ks_edge_basic (t := t) K B1 hua hM1u hM1v huv hvo hpuv hpvu hcu hcv' hint
  have hne : ∀ x, x ≠ u → x ≠ v → edgeM u v (pairM s f M) x = pairM s f M x := by
    intro x h1 h2; unfold edgeM; rw [if_neg h1, if_neg h2]
  have hEu : edgeM u v (pairM s f M) u = v := by unfold edgeM; simp
  have hEv : edgeM u v (pairM s f M) v = u := by unfold edgeM; simp [Ne.symm huv]
  have hQu : QQ K (edgeM u v (pairM s f M)) (edgeD K t v D) u = K.r v := ks_edge_Q_u K huv
  have hQv : QQ K (edgeM u v (pairM s f M)) (edgeD K t v D) v = K.r u := ks_edge_Q_v K huv
  have hQle : ∀ x, x ≠ u → K.kind x = .active →
      QQ K (edgeM u v (pairM s f M)) (edgeD K t v D) x ≤ QQ K M D x := by
    intro x hxu hxa
    by_cases hxv : x = v
    · rw [hxv, hQv, hur]; unfold QQ; rw [if_pos hvM, hvD]
      rw [hxv] at hxa
      exact le_min (hcv hxa) (WithTop.coe_le_coe.mpr htv.le)
    · rw [← hQ1]; exact ks_edge_Q_le K hxu hxv hint
  have hQlow : ∀ z, z ≠ u → K.kind z = .active → K.r z < K.r v →
      QQ K (edgeM u v (pairM s f M)) (edgeD K t v D) z ≤ (t : WithTop ℤ) := by
    intro z hzu hza hzr
    have hzv : z ≠ v := fun h => by rw [h] at hzr; exact lt_irrefl _ hzr
    by_cases h : K.r z ≤ t
    · exact le_trans (hQle z hzu hza) (I.qb z hza h)
    · exact ks_edge_Q_int K hzu hzv (by omega) hzr hint
  have hH : ∀ τ, HH K (edgeM u v (pairM s f M)) (edgeD K t v D) τ = HH K M D τ +
      (2 * (jj : ℤ)) * (if t ≤ τ then 1 else 0) + (if t ≤ τ then 1 else 0) + vterm K v τ -
      icnt K t v τ := by
    intro τ
    rw [ks_edge_H K hua hM1u huD' hur hM1v hvD huv hint, ks_pair_H K hf hs, hsc]; push_cast; ring
  refine ⟨edgeM u v (pairM s f M), edgeD K t v D, B', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a c hac ha hc hh
    obtain ⟨h1, h2⟩ := hh
    by_cases hau : a = u
    · rw [hau] at h1 h2 hac
      rw [hQu] at h1
      have := hQlow c (Ne.symm hac) hc (WithTop.coe_lt_coe.mp h1)
      rw [hur] at h2
      exact absurd (lt_of_lt_of_le h2 this) (lt_irrefl _)
    · by_cases hcu2 : c = u
      · rw [hcu2] at h1 h2 hac
        rw [hQu] at h2
        have := hQlow a hau ha (WithTop.coe_lt_coe.mp h2)
        rw [hur] at h1
        exact absurd (lt_of_lt_of_le h1 this) (lt_irrefl _)
      · exact I.stab a c hac ha hc ⟨lt_of_lt_of_le h1 (hQle a hau ha),
          lt_of_lt_of_le h2 (hQle c hcu2 hc)⟩
  · intro z hz hzr
    by_cases hzu : z = u
    · rw [hzu, hQu]
    · rcases lt_or_eq_of_le hzr with h | h
      · exact le_trans (hQlow z hzu hz h) (WithTop.coe_le_coe.mpr htv.le)
      · by_cases hzv : z = v
        · rw [hzv, hQv, hur]; exact WithTop.coe_le_coe.mpr htv.le
        · have := hQle z hzu hz
          obtain ⟨h1, h2⟩ := I.fut z (by omega)
          have hq : QQ K M D z = dz K z := by unfold QQ; rw [if_pos h1, h2]
          rw [hq] at this
          exact le_trans this (le_trans (min_le_right _ _) (WithTop.coe_le_coe.mpr h.le))
  · intro x hx
    have hxu : x ≠ u := fun h => by rw [h] at hx; omega
    have hxv : x ≠ v := fun h => by rw [h] at hx; omega
    have hxs : x ∉ s := fun h => by have := hsrt x h; omega
    obtain ⟨h1, h2⟩ := I.fut x (by omega)
    refine ⟨by rw [hne x hxu hxv, hP x hxs, h1], ?_⟩
    unfold edgeD; rw [if_neg (by omega), h2]
  · intro x hx hxe
    have hxv : x ≠ v := fun h => hxe (by rw [h])
    have hxu : x ≠ u := fun h => by rw [h] at hx; omega
    have hxs : x ∉ s := fun h => by have := hsrt x h; omega
    obtain ⟨h1, h2⟩ := I.fut x (by omega)
    refine ⟨by rw [hne x hxu hxv, hP x hxs, h1], ?_⟩
    unfold edgeD; rw [if_neg (by omega), h2]
  · intro w hw
    have hvw : v = w := Option.some.inj hw
    rw [← hvw, hEv]; exact huv
  · intro w hw hM hlt
    have hwu : w ≠ u := fun h => by rw [h, hEu] at hM; exact huv hM.symm
    have hwv : w ≠ v := fun h => by rw [h, hEv] at hM; exact huv hM
    rw [hne w hwu hwv] at hM
    have hws : w ∉ s := fun h => hPs w h hM
    rw [hP w hws] at hM
    rcases lt_trichotomy (K.r w) t with h | h | h
    · exact I.mkd w hw hM h
    · have he : e ≠ some w := fun he => I.lab w he hM
      have hwr : w ∈ rest K t e (some u) :=
        ks_mem_rest.mpr ⟨hw, h, he, fun h' => hwu (Option.some.inj h').symm⟩
      by_cases hc : K.c w < (t : WithTop ℤ)
      · exact hT.1 w hwr hc
      · cases hm : K.marked w
        · exact absurd (hsall w hwr hm (not_lt.mp hc)) hws
        · rfl
    · exact hintm w hw h hlt
  · intro τ hτ
    rw [hH τ]
    by_cases h : τ < t
    · rw [if_neg (by omega), ks_vterm_lo K h htv hcv, ks_icnt_lo K v h]
      have := I.hlo τ h; linarith
    · rw [if_pos (by omega), I.hhi τ (by omega), ks_vterm_mid K hτ]
      have := hhall τ (by omega) hτ
      rw [ks_Delta_eq] at this
      push_cast at this ⊢; linarith
  · intro τ hτ
    rw [hH τ, if_pos (by omega), I.hhi τ (by omega), ks_vterm_hi K hτ hvo, ks_icnt_hi K v hτ]
    split_ifs <;> push_cast <;> ring
theorem ks_reach (K : Kernel ι ℤ) (R : ℤ) (hr : ∀ x, K.kind x ≠ .optional → 0 ≤ K.r x ∧ K.r x < R)
    {st : KSt ι} (h : KReach K R st) : ∃ M D, Inv K st.t st.e st.k M D := by
  induction h with
  | init h0 => exact ⟨id, dz K, ks_init K R hr h0⟩
  | next _ hT _ hS _ ih =>
    obtain ⟨M, D, I⟩ := ih
    exact ks_next K I hT hS
  | jump _ hua hur heu hT hJ ih =>
    obtain ⟨M, D, I⟩ := ih
    exact ks_jump K I hua hur heu hT hJ
theorem ks_final (K : Kernel ι ℤ) (R : ℤ) (hr : ∀ x, K.kind x ≠ .optional → 0 ≤ K.r x ∧ K.r x < R)
    {M : ι → ι} {D : ι → WithTop ℤ} (I : Inv K R none (KK K) M D) (hle : nT K ≤ nA K)
    (hev : Even (nA K - nT K)) : ∃ M, KSolM K M := by
  have hS0 : ∀ τ, R ≤ τ → S0 K τ = (nT K : ℤ) - nA K := by
    intro τ hτ
    have e1 : (Finset.univ.filter fun x => K.kind x = .token ∧ K.r x ≤ τ) =
        Finset.univ.filter fun x => K.kind x = .token := by
      apply Finset.filter_congr
      intro x _
      constructor
      · exact fun h => h.1
      · intro h; refine ⟨h, ?_⟩; have := (hr x (by rw [h]; simp)).2; omega
    have e2 : (Finset.univ.filter fun w => K.kind w = .active ∧ dz K w ≤ (τ : WithTop ℤ)) =
        Finset.univ.filter fun x => K.kind x = .active := by
      apply Finset.filter_congr
      intro x _
      constructor
      · exact fun h => h.1
      · intro h; refine ⟨h, ?_⟩
        have := (hr x (by rw [h]; simp)).2
        exact le_trans (min_le_right _ _) (WithTop.coe_le_coe.mpr (by omega))
    unfold S0 nT nA; rw [e1, e2]
  have hKK : 2 * (KK K : ℤ) = (nA K : ℤ) - nT K := by
    unfold KK
    have h1 : (nA K - nT K) / 2 * 2 = nA K - nT K := Nat.div_mul_cancel (even_iff_two_dvd.mp hev)
    omega
  have hHnn : ∀ τ, 0 ≤ HH K M D τ := by
    intro τ
    by_cases h : τ < R
    · exact I.hlo τ h
    · rw [I.hhi τ (by omega), hS0 τ (by omega)]; linarith
  have hHR : HH K M D R = 0 := by rw [I.hhi R le_rfl, hS0 R le_rfl]; linarith
  have hDf : ∀ w, K.kind w = .active → M w = w → D w ≤ (K.r w : WithTop ℤ) :=
    fun w hw hM => le_trans (I.b.dle w hw hM) (min_le_right _ _)
  have hW : (Finset.univ.filter fun x => K.kind x = .active ∧ M x = x ∧ D x ≤ (R : WithTop ℤ)) =
      Finset.univ.filter fun x => K.kind x = .active ∧ M x = x := by
    apply Finset.filter_congr
    intro x _
    constructor
    · exact fun h => ⟨h.1, h.2.1⟩
    · intro h; refine ⟨h.1, h.2, ?_⟩
      have := (hr x (by rw [h.1]; simp)).2
      exact le_trans (hDf x h.1 h.2) (WithTop.coe_le_coe.mpr (by omega))
  have hT : (Finset.univ.filter fun x => K.kind x = .token ∧ M x = x ∧ K.r x ≤ R) =
      Finset.univ.filter fun x => K.kind x = .token ∧ M x = x := by
    apply Finset.filter_congr
    intro x _
    constructor
    · exact fun h => ⟨h.1, h.2.1⟩
    · intro h; refine ⟨h.1, h.2, ?_⟩
      have := (hr x (by rw [h.1]; simp)).2
      omega
  have hcard : (Finset.univ.filter fun x => K.kind x = .token ∧ M x = x).card =
      (Finset.univ.filter fun x => K.kind x = .active ∧ M x = x).card := by
    have := ks_HH_card K M D R; rw [hW, hT, hHR] at this; omega
  have hHall : ∀ τ : ℤ, ((Finset.univ.filter fun x => K.kind x = .active ∧ M x = x).filter
      fun a => D a ≤ (τ : WithTop ℤ)).card ≤
      ((Finset.univ.filter fun x => K.kind x = .token ∧ M x = x).filter fun b => K.r b ≤ τ).card := by
    intro τ
    have h1 := ks_HH_card K M D τ
    have h2 := hHnn τ
    rw [Finset.filter_filter, Finset.filter_filter]
    simp only [and_assoc]
    omega
  obtain ⟨σ, hσ, hinj⟩ := ks_hall K.r D _ _ _ rfl hcard.ge hHall
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨id, fun x => isEmptyElim x, fun x => isEmptyElim x, fun x => isEmptyElim x,
      fun x => isEmptyElim x, fun x => isEmptyElim x⟩
  have memW : ∀ x, x ∈ (Finset.univ.filter fun x => K.kind x = .active ∧ M x = x) ↔
      K.kind x = .active ∧ M x = x := by intro x; simp
  have memT : ∀ x, x ∈ (Finset.univ.filter fun x => K.kind x = .token ∧ M x = x) ↔
      K.kind x = .token ∧ M x = x := by intro x; simp
  have himg : (Finset.univ.filter fun x => K.kind x = .active ∧ M x = x).image σ =
      Finset.univ.filter fun x => K.kind x = .token ∧ M x = x := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
      exact (hσ a ha).1
    · rw [Finset.card_image_of_injOn hinj, hcard]
  have hg : ∀ y, K.kind y = .token → M y = y →
      (K.kind (Function.invFunOn σ ((Finset.univ.filter fun x => K.kind x = .active ∧ M x = x) :
        Set ι) y) = .active ∧
      M (Function.invFunOn σ ((Finset.univ.filter fun x => K.kind x = .active ∧ M x = x) :
        Set ι) y) = Function.invFunOn σ ((Finset.univ.filter fun x => K.kind x = .active ∧ M x = x) :
        Set ι) y) ∧
      σ (Function.invFunOn σ ((Finset.univ.filter fun x => K.kind x = .active ∧ M x = x) :
        Set ι) y) = y := by
    intro y h1 h2
    have hy : y ∈ (Finset.univ.filter fun x => K.kind x = .active ∧ M x = x).image σ := by
      rw [himg]; exact (memT y).mpr ⟨h1, h2⟩
    obtain ⟨a, ha, hay⟩ := Finset.mem_image.mp hy
    have hex : ∃ a ∈ ((Finset.univ.filter fun x => K.kind x = .active ∧ M x = x) : Set ι), σ a = y :=
      ⟨a, Finset.mem_coe.mpr ha, hay⟩
    exact ⟨(memW _).mp (Finset.mem_coe.mp (Function.invFunOn_mem hex)), Function.invFunOn_eq hex⟩
  set WR := (Finset.univ.filter fun x => K.kind x = .active ∧ M x = x) with hWR
  set g := Function.invFunOn σ (WR : Set ι) with hgdef
  have hσa : ∀ a, K.kind a = .active → M a = a → K.kind (σ a) = .token ∧ M (σ a) = σ a :=
    fun a h1 h2 => (memT _).mp (hσ a ((memW a).mpr ⟨h1, h2⟩)).1
  have hgσ : ∀ a, K.kind a = .active → M a = a → g (σ a) = a := by
    intro a h1 h2
    obtain ⟨t1, t2⟩ := hσa a h1 h2
    have h := hg (σ a) t1 t2
    exact hinj (Finset.mem_coe.mpr ((memW _).mpr h.1)) (Finset.mem_coe.mpr ((memW a).mpr ⟨h1, h2⟩)) h.2
  let Mf : ι → ι := fun x => if M x ≠ x then M x else if K.kind x = .active then σ x
    else if K.kind x = .token then g x else x
  have hMm : ∀ x, M x ≠ x → Mf x = M x := fun x h => by simp only [Mf, if_pos h]
  have hMa : ∀ x, M x = x → K.kind x = .active → Mf x = σ x := fun x h1 h2 => by
    simp only [Mf, h1, h2, ne_eq, not_true_eq_false, if_false, if_true]
  have hMt : ∀ x, M x = x → K.kind x = .token → Mf x = g x := fun x h1 h2 => by
    simp only [Mf, h1, h2, ne_eq, not_true_eq_false, if_false, if_true]; simp
  have hMo : ∀ x, M x = x → K.kind x = .optional → Mf x = x := fun x h1 h2 => by
    simp only [Mf, h1, h2, ne_eq, not_true_eq_false, if_false, if_true]; simp
  have hmk : ∀ w, K.kind w = .active → M w = w → K.marked w = true := fun w hw hM =>
    I.mkd w hw hM (hr w (by rw [hw]; simp)).2
  have hq : ∀ w, K.kind w = .active → (K.r (Mf w) : WithTop ℤ) ≤ QQ K M D w := by
    intro w hw
    by_cases hM : M w = w
    · rw [hMa w hM hw]; unfold QQ; rw [if_pos hM]
      exact (hσ w ((memW w).mpr ⟨hw, hM⟩)).2
    · rw [hMm w hM]; unfold QQ; rw [if_neg hM]
  refine ⟨Mf, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hM : M x = x := by
      by_contra h; exact I.b.nopt x h hx
    exact hMo x hM hx
  · intro x hx
    by_cases hM : M x = x
    · cases hk : K.kind x with
      | active =>
        obtain ⟨t1, t2⟩ := hσa x hk hM
        rw [hMa x hM hk, hMt _ t2 t1, hgσ x hk hM]
        refine ⟨rfl, fun h => ?_, by rw [t1]; simp⟩
        rw [h, hk] at t1; cases t1
      | token =>
        obtain ⟨⟨t1, t2⟩, t3⟩ := hg x hk hM
        rw [hMt x hM hk, hMa _ t2 t1, t3]
        refine ⟨rfl, fun h => ?_, by rw [t1]; simp⟩
        rw [h, hk] at t1; cases t1
      | optional => exact absurd hk hx
    · have h2 : M (M x) ≠ M x := by rw [I.b.invol]; exact Ne.symm hM
      rw [hMm x hM, hMm _ h2, I.b.invol]
      exact ⟨rfl, hM, I.b.nopt _ h2⟩
  · intro v hv
    by_cases hM : M v = v
    · cases hk : K.kind v with
      | active =>
        obtain ⟨t1, _⟩ := hσa v hk hM
        rw [hMa v hM hk]
        exact Or.inr (Or.inl ⟨hk, hmk v hk hM, by rw [t1]; simp⟩)
      | token =>
        obtain ⟨⟨t1, t2⟩, _⟩ := hg v hk hM
        rw [hMt v hM hk]
        exact Or.inr (Or.inr (Or.inl ⟨t1, hmk _ t1 t2, by rw [hk]; simp⟩))
      | optional => exact absurd hk hv
    · rw [hMm v hM]; exact I.b.perm v hM
  · intro w hw
    by_cases hM : M w = w
    · rw [hMa w hM hw]
      exact le_trans (hσ w ((memW w).mpr ⟨hw, hM⟩)).2 (le_trans (I.b.dle w hw hM) (min_le_left _ _))
    · rw [hMm w hM]; exact I.b.cap w hw hM
  · intro a c hac ha hc hh
    obtain ⟨h1, h2⟩ := hh
    exact I.stab a c hac ha hc ⟨lt_of_lt_of_le (WithTop.coe_lt_coe.mpr h1) (hq a ha),
      lt_of_lt_of_le (WithTop.coe_lt_coe.mpr h2) (hq c hc)⟩
end
theorem kmand_sound' {ι : Type} [Fintype ι] [DecidableEq ι] (K : Kernel ι ℤ) (R : ℤ)
    (hr : ∀ x, K.kind x ≠ .optional → 0 ≤ K.r x ∧ K.r x < R) :
    KMandOK K R → ∃ M, KSolM K M := by
  rintro (⟨hA, hT⟩ | ⟨hle, hev, e, k, jj, hR, hTi, hk, hS⟩)
  · have hnon : ∀ x, K.kind x ≠ .optional → False := by
      intro x hx
      cases hk : K.kind x with
      | active =>
        have hm : x ∈ Finset.univ.filter (fun x => K.kind x = .active) := by simp [hk]
        unfold nA at hA; rw [Finset.card_eq_zero] at hA; rw [hA] at hm; simp at hm
      | token =>
        have hm : x ∈ Finset.univ.filter (fun x => K.kind x = .token) := by simp [hk]
        unfold nT at hT; rw [Finset.card_eq_zero] at hT; rw [hT] at hm; simp at hm
      | optional => exact hx hk
    exact ⟨id, fun x _ => rfl, fun x hx => (hnon x hx).elim, fun x hx => (hnon x hx).elim,
      fun w hw => (hnon w (by rw [hw]; simp)).elim, fun u _ _ hu _ => (hnon u (by rw [hu]; simp)).elim⟩
  · obtain ⟨M, D, I⟩ := ks_reach K R hr hR
    obtain ⟨M', D', I'⟩ := ks_next K I hTi hS
    have h1 : R - 1 + 1 = R := by ring
    rw [h1, hk] at I'
    exact ks_final K R hr I' hle hev
end WSR
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false
namespace WSR
open TwoMasterRoommates.Capped
namespace KCm
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem act_ne_opt {K : Kernel ι ℤ} {w : ι} (h : K.kind w = .active) : K.kind w ≠ .optional := by
  rw [h]; decide
theorem even_card_of_invol (M : ι → ι) : ∀ (n : ℕ) (s : Finset ι), s.card = n →
    (∀ x ∈ s, M x ∈ s ∧ M (M x) = x ∧ M x ≠ x) → Even s.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s hn hs
    rcases s.eq_empty_or_nonempty with h | ⟨x, hx⟩
    · simp [h]
    · obtain ⟨hMx, hMMx, hne⟩ := hs x hx
      have hMx' : M x ∈ s.erase x := Finset.mem_erase.2 ⟨hne, hMx⟩
      have c1 := Finset.card_erase_of_mem hx
      have c2 := Finset.card_erase_of_mem hMx'
      have c3 : 0 < (s.erase x).card := Finset.card_pos.2 ⟨M x, hMx'⟩
      have c4 : 0 < s.card := Finset.card_pos.2 ⟨x, hx⟩
      have := ih ((s.erase x).erase (M x)).card (by omega) ((s.erase x).erase (M x)) rfl (by
        intro y hy
        simp only [Finset.mem_erase] at hy
        obtain ⟨h1, h2, h3⟩ := hy
        obtain ⟨a, b, c⟩ := hs y h3
        refine ⟨?_, b, c⟩
        simp only [Finset.mem_erase]
        refine ⟨?_, ?_, a⟩
        · intro h; apply h2; rw [← b, h, hMMx]
        · intro h; apply h1; rw [← b, h])
      have e : s.card = ((s.erase x).erase (M x)).card + 2 := by omega
      rw [e]; exact this.add even_two
section
variable {K : Kernel ι ℤ} {M : ι → ι}
theorem invol (hM : KSolM K M) {x : ι} (h : K.kind x ≠ .optional) : M (M x) = x := (hM.2.1 x h).1
theorem partner_nonopt (hM : KSolM K M) {x : ι} (h : K.kind x ≠ .optional) :
    K.kind (M x) ≠ .optional := (hM.2.1 x h).2.2
theorem cap (hM : KSolM K M) {w : ι} (h : K.kind w = .active) : (K.r (M w) : WithTop ℤ) ≤ K.c w :=
  hM.2.2.2.1 w h
theorem H5 (hM : KSolM K M) {a b : ι} (hab : a ≠ b) (ha : K.kind a = .active)
    (hb : K.kind b = .active) : ¬ (K.r b < K.r (M a) ∧ K.r a < K.r (M b)) :=
  hM.2.2.2.2 a b hab ha hb
theorem tm_of (hM : KSolM K M) {w : ι} (hw : K.kind w = .active) (hn : K.kind (M w) ≠ .active) :
    K.kind (M w) = .token ∧ K.marked w = true := by
  have h1 := partner_nonopt hM (act_ne_opt hw)
  have hp := hM.2.2.1 w (act_ne_opt hw)
  refine ⟨?_, ?_⟩
  · revert h1 hn; cases K.kind (M w) <;> simp
  · rcases hp with h | h | h | h
    · exact absurd h.2 hn
    · exact h.2.1
    · exact absurd h.1 hn
    · exact absurd h.1 (act_ne_opt hw)
theorem tok_partner (hM : KSolM K M) {x : ι} (hx : K.kind x = .token) :
    K.kind (M x) = .active := by
  have hxo : K.kind x ≠ .optional := by rw [hx]; decide
  have hxa : K.kind x ≠ .active := by rw [hx]; decide
  rcases hM.2.2.1 x hxo with h | h | h | h
  · exact absurd h.1 hxa
  · exact absurd h.1 hxa
  · exact h.1
  · exact absurd h.1 hxo
theorem interior (hM : KSolM K M) {u w : ι} (hu : K.kind u = .active) (hw : K.kind w = .active)
    (h1 : K.r u < K.r w) (h2 : K.r w < K.r (M u)) :
    K.kind (M w) = .token ∧ K.r (M w) ≤ K.r u := by
  have hwu : w ≠ u := by rintro rfl; exact lt_irrefl _ h1
  have hle : K.r (M w) ≤ K.r u := by
    by_contra h; exact H5 hM hwu hw hu ⟨not_le.1 h, h2⟩
  refine ⟨?_, hle⟩
  by_contra hne
  have hMa : K.kind (M w) = .active := by
    have := partner_nonopt hM (act_ne_opt hw)
    revert this hne; cases K.kind (M w) <;> simp
  have hMu : M w ≠ u := by
    intro h
    have : w = M u := by rw [← h, invol hM (act_ne_opt hw)]
    rw [this] at h2; exact lt_irrefl _ h2
  apply H5 hM hMu hMa hu
  rw [invol hM (act_ne_opt hw)]
  exact ⟨h1, lt_of_le_of_lt hle (lt_trans h1 h2)⟩
theorem dz_le (hM : KSolM K M) {w : ι} (hw : K.kind w = .active) {τ : ℤ}
    (h : dz K w ≤ (τ : WithTop ℤ)) : K.r (M w) ≤ τ ∨ (K.r w ≤ τ ∧ τ < K.r (M w)) := by
  by_cases h1 : K.r (M w) ≤ τ
  · exact Or.inl h1
  · right; refine ⟨?_, not_le.1 h1⟩
    unfold dz at h
    rcases min_le_iff.1 h with h2 | h2
    · exact absurd (WithTop.coe_le_coe.1 (le_trans (cap hM hw) h2)) h1
    · exact WithTop.coe_le_coe.1 h2
noncomputable def AAall (K : Kernel ι ℤ) (M : ι → ι) : Finset ι :=
  Finset.univ.filter fun w => K.kind w = .active ∧ K.kind (M w) = .active
noncomputable def AAlt (K : Kernel ι ℤ) (M : ι → ι) (t : ℤ) : Finset ι :=
  Finset.univ.filter fun w => K.kind w = .active ∧ K.kind (M w) = .active ∧
    (K.r w < t ∨ K.r (M w) < t)
noncomputable def PP (K : Kernel ι ℤ) (M : ι → ι) (t : ℤ) : Finset ι :=
  Finset.univ.filter fun w => K.kind w = .active ∧ K.kind (M w) = .active ∧
    K.r w = t ∧ K.r (M w) = t
def Vis (K : Kernel ι ℤ) (M : ι → ι) (t : ℤ) : Prop :=
  ∀ u, K.kind u = .active → ¬ (K.r u < t ∧ t < K.r (M u))
def ESpec (K : Kernel ι ℤ) (M : ι → ι) (t : ℤ) (e : Option ι) : Prop :=
  ∀ v, e = some v ↔ (K.kind v ≠ .optional ∧ K.kind (M v) = .active ∧ K.r (M v) < t ∧ K.r v = t)
theorem even_AA (hM : KSolM K M) (P : ι → Prop) [DecidablePred P] (hP : ∀ w, P w → P (M w)) :
    Even (Finset.univ.filter fun w => K.kind w = .active ∧ K.kind (M w) = .active ∧ P w).card := by
  apply even_card_of_invol M _ _ rfl
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  obtain ⟨h1, h2, h3⟩ := hx
  have hi := invol hM (act_ne_opt h1)
  refine ⟨⟨h2, by rw [hi]; exact h1, hP x h3⟩, hi, (hM.2.1 x (act_ne_opt h1)).2.1⟩
theorem counts (hM : KSolM K M) : nA K = nT K + (AAall K M).card ∧ Even (AAall K M).card := by
  refine ⟨?_, ?_⟩
  · have h := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter fun x => K.kind x = .active) (fun w => K.kind (M w) = .active)
    rw [Finset.filter_filter, Finset.filter_filter] at h
    have hT : (Finset.univ.filter fun w => K.kind w = .active ∧ ¬ K.kind (M w) = .active).card
        = nT K := by
      apply le_antisymm
      · apply Finset.card_le_card_of_injOn M
        · intro w hw
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hw ⊢
          exact (tm_of hM hw.1 hw.2).1
        · intro a ha b hb hab
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
          rw [← invol hM (act_ne_opt ha.1), hab, invol hM (act_ne_opt hb.1)]
      · apply Finset.card_le_card_of_injOn M
        · intro w hw
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hw ⊢
          have hwo : K.kind w ≠ .optional := by rw [hw]; decide
          refine ⟨tok_partner hM hw, ?_⟩
          rw [invol hM hwo, hw]; decide
        · intro a ha b hb hab
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
          have hao : K.kind a ≠ .optional := by rw [ha]; decide
          have hbo : K.kind b ≠ .optional := by rw [hb]; decide
          rw [← invol hM hao, hab, invol hM hbo]
    unfold nA AAall; rw [← h, hT]; ring
  · have := even_AA hM (fun _ => True) (fun _ _ => trivial)
    simpa [AAall] using this
theorem tier_ok (hM : KSolM K M) {t : ℤ} {e uo : Option ι} (hE : ESpec K M t e)
    (hstart : ∀ w, K.kind w = .active → K.r w = t → t < K.r (M w) → uo = some w)
    (huo : ∀ w, uo = some w → t < K.r (M w)) :
    TierOK K t e uo ((PP K M t).card / 2) ∧ 2 * ((PP K M t).card / 2) = (PP K M t).card := by
  have hev : Even (PP K M t).card := by
    have := even_AA hM (fun w => K.r w = t ∧ K.r (M w) = t) (by
      intro w ⟨h1, h2⟩
      refine ⟨h2, ?_⟩
      by_cases ho : K.kind w = .optional
      · rw [hM.1 w ho, hM.1 w ho]; exact h1
      · rw [invol hM ho]; exact h1)
    exact this
  have h2 : 2 * ((PP K M t).card / 2) = (PP K M t).card := by obtain ⟨m, hm⟩ := hev; omega
  have F : ∀ w ∈ rest K t e uo, K.kind (M w) = .active → K.r (M w) = t := by
    intro w hw hMa
    simp only [rest, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    obtain ⟨ha, hrt, he, hu⟩ := hw
    rcases lt_trichotomy (K.r (M w)) t with h | h | h
    · exact absurd ((hE w).2 ⟨act_ne_opt ha, hMa, h, hrt⟩) he
    · exact h
    · exact absurd (hstart w ha hrt h) hu
  refine ⟨⟨?_, ?_, ?_⟩, h2⟩
  · intro w hw hc
    have ha : K.kind w = .active := by
      simp only [rest, Finset.mem_filter, Finset.mem_univ, true_and] at hw; exact hw.1
    by_cases hMa : K.kind (M w) = .active
    · have h3 := F w hw hMa
      have hcap := cap hM ha
      rw [h3] at hcap
      exact absurd (lt_of_le_of_lt hcap hc) (lt_irrefl _)
    · exact (tm_of hM ha hMa).2
  · rw [h2]; apply Finset.card_le_card; intro w hw
    rw [Finset.mem_filter] at hw
    obtain ⟨hw, hm, _⟩ := hw
    have hw' := hw
    simp only [rest, Finset.mem_filter, Finset.mem_univ, true_and] at hw'
    have hMa : K.kind (M w) = .active := by
      by_contra hn; have := (tm_of hM hw'.1 hn).2; rw [hm] at this; exact absurd this (by decide)
    simp only [PP, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hw'.1, hMa, hw'.2.1, F w hw hMa⟩
  · rw [h2]; apply Finset.card_le_card; intro w hw
    simp only [PP, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    obtain ⟨ha, hMa, hrt, hrMt⟩ := hw
    simp only [rest, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨⟨ha, hrt, ?_, ?_⟩, ?_⟩
    · intro he; have := ((hE w).1 he).2.2.1; omega
    · intro hu; have := huo w hu; omega
    · have := cap hM ha; rw [hrMt] at this; exact this
theorem hall_next (hM : KSolM K M) {t : ℤ} (hV : Vis K M t)
    (hns : ∀ w, K.kind w = .active → K.r w = t → K.r (M w) ≤ t) :
    0 ≤ S0 K t + ((AAlt K M (t + 1)).card : ℤ) := by
  set A := Finset.univ.filter fun w => K.kind w = .active ∧ dz K w ≤ (t : WithTop ℤ)
  set B := Finset.univ.filter fun w => K.kind w = .active ∧ K.kind (M w) = .token ∧ K.r (M w) ≤ t
  set T := Finset.univ.filter fun x => K.kind x = .token ∧ K.r x ≤ t
  have hS : S0 K t = (T.card : ℤ) - A.card := rfl
  have hBT : B.card ≤ T.card := by
    apply Finset.card_le_card_of_injOn M
    · intro w hw
      simp only [B, T, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hw ⊢
      exact hw.2
    · intro a ha b hb hab
      simp only [B, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
      rw [← invol hM (act_ne_opt ha.1), hab, invol hM (act_ne_opt hb.1)]
  have hAB : A ⊆ B ∪ AAlt K M (t + 1) := by
    intro w hw
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    obtain ⟨ha, hd⟩ := hw
    have hdz := dz_le hM ha hd
    rw [Finset.mem_union]
    by_cases hMa : K.kind (M w) = .active
    · right
      simp only [AAlt, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨ha, hMa, ?_⟩; omega
    · left
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨ha, (tm_of hM ha hMa).1, ?_⟩
      rcases hdz with h | ⟨h1, h2⟩
      · exact h
      · rcases lt_or_eq_of_le h1 with h1 | h1
        · exact absurd ⟨h1, h2⟩ (hV w ha)
        · have := hns w ha h1; omega
  have := (Finset.card_le_card hAB).trans (Finset.card_union_le _ _)
  rw [hS]; omega
theorem hall_jump (hM : KSolM K M) {t τ : ℤ} {u : ι} (hu : K.kind u = .active) (hut : K.r u = t)
    (ht : t ≤ τ) (hτ : τ < K.r (M u)) :
    0 ≤ S0 K τ + (((AAlt K M t).card + (PP K M t).card : ℕ) : ℤ) + Delta K t (M u) τ := by
  have hpos : t < K.r (M u) := lt_of_le_of_lt ht hτ
  have huo := act_ne_opt hu
  set A := Finset.univ.filter fun w => K.kind w = .active ∧ dz K w ≤ (τ : WithTop ℤ)
  set B := Finset.univ.filter fun w => K.kind w = .active ∧ K.kind (M w) = .token ∧ K.r (M w) ≤ τ
  set T := Finset.univ.filter fun x => K.kind x = .token ∧ K.r x ≤ τ
  set I := Finset.univ.filter fun w => K.kind w = .active ∧ t < K.r w ∧ K.r w < K.r (M u) ∧
      min (K.c w) (t : WithTop ℤ) ≤ (τ : WithTop ℤ) ∧ (τ : WithTop ℤ) < dz K w
  set V := Finset.univ.filter fun x => x = M u ∧ K.kind x = .active ∧ dz K x ≤ (τ : WithTop ℤ)
  set E0 := Finset.univ.filter fun w => K.kind w = .active ∧ K.kind (M w) = .active ∧
      (K.r w ≤ t ∨ K.r (M w) ≤ t) ∧ w ≠ u ∧ w ≠ M u
  have hS : S0 K τ = (T.card : ℤ) - A.card := rfl
  have hD : Delta K t (M u) τ = 1 + (if K.kind (M u) = .active ∧ dz K (M u) ≤ (τ : WithTop ℤ)
      then 1 else 0) - (I.card : ℤ) := rfl
  have hV : (V.card : ℤ) ≤ (if K.kind (M u) = .active ∧ dz K (M u) ≤ (τ : WithTop ℤ)
      then 1 else 0) := by
    split_ifs with hc
    · have : V ⊆ {M u} := by
        intro x hx; simp only [V, Finset.mem_filter] at hx; simp [hx.2.1]
      have := Finset.card_le_card this; simp at this; omega
    · have : V = ∅ := by
        apply Finset.filter_eq_empty_iff.2
        rintro x - ⟨rfl, h1, h2⟩; exact hc ⟨h1, h2⟩
      simp [this]
  have hBT : B.card ≤ T.card := by
    apply Finset.card_le_card_of_injOn M
    · intro w hw
      simp only [B, T, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hw ⊢
      exact hw.2
    · intro a ha b hb hab
      simp only [B, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
      rw [← invol hM (act_ne_opt ha.1), hab, invol hM (act_ne_opt hb.1)]
  have hE0 : E0 ⊆ AAlt K M t ∪ PP K M t := by
    intro w hw
    simp only [E0, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    obtain ⟨ha, hMa, hle, hwu, hwv⟩ := hw
    have hi := invol hM (act_ne_opt ha)
    have hMu : M w ≠ u := by intro h; apply hwv; rw [← h, hi]
    have n1 := H5 hM hwu ha hu
    have n2 := H5 hM hMu hMa hu
    rw [hi] at n2
    rw [Finset.mem_union]
    by_cases hlt : K.r w < t ∨ K.r (M w) < t
    · left; simp only [AAlt, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨ha, hMa, hlt⟩
    · right; simp only [PP, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨ha, hMa, ?_, ?_⟩
      · by_contra hc
        rcases hle with h | h
        · omega
        · exact n2 ⟨by omega, by omega⟩
      · by_contra hc
        rcases hle with h | h
        · exact n1 ⟨by omega, by omega⟩
        · omega
  have hsub : A ∪ I ⊆ insert u (V ∪ E0 ∪ B) := by
    intro w hw
    have ha : K.kind w = .active := by
      rcases Finset.mem_union.1 hw with h | h
      · simp only [A, Finset.mem_filter] at h; exact h.2.1
      · simp only [I, Finset.mem_filter] at h; exact h.2.1
    rw [Finset.mem_insert, Finset.mem_union, Finset.mem_union]
    by_cases hwu : w = u
    · exact Or.inl hwu
    right
    have hi := invol hM (act_ne_opt ha)
    by_cases hwv : w = M u
    · left; left
      rcases Finset.mem_union.1 hw with h | h
      · simp only [A, Finset.mem_filter] at h
        simp only [V, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hwv, ha, h.2.2⟩
      · simp only [I, Finset.mem_filter] at h
        rw [hwv] at h; exact absurd h.2.2.2.1 (lt_irrefl _)
    by_cases hint : t < K.r w ∧ K.r w < K.r (M u)
    · right
      have := interior hM hu ha (by omega) hint.2
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨ha, this.1, by omega⟩
    have hd : dz K w ≤ (τ : WithTop ℤ) := by
      rcases Finset.mem_union.1 hw with h | h
      · simp only [A, Finset.mem_filter] at h; exact h.2.2
      · simp only [I, Finset.mem_filter] at h; exact absurd ⟨h.2.2.1, h.2.2.2.1⟩ hint
    have hdz := dz_le hM ha hd
    by_cases hMa : K.kind (M w) = .active
    · left; right
      simp only [E0, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨ha, hMa, ?_, hwu, hwv⟩
      by_contra hc
      have hMu : M w ≠ u := by intro h; apply hwv; rw [← h, hi]
      have n2 := H5 hM hMu hMa hu
      rw [hi] at n2
      rcases hdz with h | ⟨h1, h2⟩
      · exact n2 ⟨by omega, by omega⟩
      · exact hint ⟨by omega, by omega⟩
    · right
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨ha, (tm_of hM ha hMa).1, ?_⟩
      rcases hdz with h | ⟨h1, h2⟩
      · exact h
      · exact absurd ⟨by omega, by omega⟩ (H5 hM hwu ha hu)
  have hdisj : Disjoint A I := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    simp only [A, I, Finset.mem_filter] at h1 h2
    exact absurd (lt_of_lt_of_le h2.2.2.2.2.2 h1.2.2) (lt_irrefl _)
  have c1 := Finset.card_union_of_disjoint hdisj
  have c2 := Finset.card_le_card hsub
  have c3 := Finset.card_insert_le u (V ∪ E0 ∪ B)
  have c4 := Finset.card_union_le (V ∪ E0) B
  have c5 := Finset.card_union_le V E0
  have c6 := (Finset.card_le_card hE0).trans (Finset.card_union_le _ _)
  rw [hS, hD]; push_cast; omega
theorem card_next (hM : KSolM K M) {t : ℤ}
    (hns : ∀ w, K.kind w = .active → K.r w = t → K.r (M w) ≤ t) :
    (AAlt K M (t + 1)).card = (AAlt K M t).card + (PP K M t).card := by
  have hdisj : Disjoint (AAlt K M t) (PP K M t) := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    simp only [AAlt, PP, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext w
  simp only [AAlt, PP, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨ha, hMa, h⟩
    by_cases hlt : K.r w < t ∨ K.r (M w) < t
    · exact Or.inl ⟨ha, hMa, hlt⟩
    · right
      have n1 := hns w ha
      have n2 := hns (M w) hMa
      rw [invol hM (act_ne_opt ha)] at n2
      refine ⟨ha, hMa, ?_, ?_⟩
      · by_contra hc; have := n2 (by omega); omega
      · by_contra hc; have := n1 (by omega); omega
  · rintro (⟨ha, hMa, h⟩ | ⟨ha, hMa, h1, h2⟩)
    · exact ⟨ha, hMa, by omega⟩
    · exact ⟨ha, hMa, by omega⟩
theorem card_jump (hM : KSolM K M) {t : ℤ} {u : ι} (hu : K.kind u = .active) (hut : K.r u = t)
    (hpos : t < K.r (M u)) :
    (AAlt K M (K.r (M u))).card = (AAlt K M t).card + (PP K M t).card +
      (if K.kind (M u) = .active then 2 else 0) := by
  have hiu := invol hM (act_ne_opt hu)
  set D := Finset.univ.filter fun w => (w = u ∨ w = M u) ∧ K.kind w = .active ∧
    K.kind (M w) = .active
  have hDc : D.card = if K.kind (M u) = .active then 2 else 0 := by
    split_ifs with hc
    · have : D = {u, M u} := by
        ext w; simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · exact fun h => h.1
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, hu, hc⟩
          · exact ⟨Or.inr rfl, hc, by rw [hiu]; exact hu⟩
      rw [this, Finset.card_pair]
      exact fun h => (hM.2.1 u (act_ne_opt hu)).2.1 h.symm
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro w - ⟨rfl | rfl, h1, h2⟩
      · exact hc h2
      · exact hc h1
  have hdisj : Disjoint (AAlt K M t) (PP K M t) := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    simp only [AAlt, PP, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  have hdisj2 : Disjoint (AAlt K M t ∪ PP K M t) D := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at h2
    simp only [AAlt, PP, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1
    rcases h2.1 with rfl | rfl
    · omega
    · rw [hiu] at h1; omega
  rw [← hDc, ← Finset.card_union_of_disjoint hdisj, ← Finset.card_union_of_disjoint hdisj2]
  congr 1
  ext w
  simp only [AAlt, PP, D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨ha, hMa, h⟩
    by_cases hD : w = u ∨ w = M u
    · exact Or.inr ⟨hD, ha, hMa⟩
    left
    have hi := invol hM (act_ne_opt ha)
    have hwu : w ≠ u := fun h => hD (Or.inl h)
    have hMu : M w ≠ u := by intro h; apply hD; right; rw [← h, hi]
    have n1 := H5 hM hwu ha hu
    have n2 := H5 hM hMu hMa hu
    rw [hi] at n2
    by_cases hlt : K.r w < t ∨ K.r (M w) < t
    · exact Or.inl ⟨ha, hMa, hlt⟩
    right
    refine ⟨ha, hMa, ?_, ?_⟩
    · by_contra hc
      rcases lt_or_gt_of_ne hc with hc | hc
      · omega
      by_cases h2 : K.r (M w) = t
      · exact n2 ⟨by omega, by omega⟩
      have h3 : t < K.r (M w) := by omega
      rcases h with h | h
      · have := (interior hM hu ha (by omega) h).1; rw [hMa] at this; exact absurd this (by decide)
      · have := (interior hM hu hMa (by omega) h).1; rw [hi, ha] at this
        exact absurd this (by decide)
    · by_contra hc
      rcases lt_or_gt_of_ne hc with hc | hc
      · omega
      by_cases h2 : K.r w = t
      · exact n1 ⟨by omega, by omega⟩
      have h3 : t < K.r w := by omega
      rcases h with h | h
      · have := (interior hM hu ha (by omega) h).1; rw [hMa] at this; exact absurd this (by decide)
      · have := (interior hM hu hMa (by omega) h).1; rw [hi, ha] at this
        exact absurd this (by decide)
  · rintro ((⟨ha, hMa, h⟩ | ⟨ha, hMa, h1, h2⟩) | ⟨hD, ha, hMa⟩)
    · exact ⟨ha, hMa, by omega⟩
    · exact ⟨ha, hMa, by omega⟩
    · refine ⟨ha, hMa, ?_⟩
      rcases hD with rfl | rfl
      · omega
      · rw [hiu]; omega
theorem AAlt_le (hM : KSolM K M) (t : ℤ) : (AAlt K M t).card ≤ 2 * KK K := by
  obtain ⟨h1, ⟨m, hm⟩⟩ := counts hM
  have : (AAlt K M t).card ≤ (AAall K M).card := by
    apply Finset.card_le_card; intro w hw
    simp only [AAlt, AAall, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact ⟨hw.1, hw.2.1⟩
  unfold KK; omega
theorem walk (hM : KSolM K M) (R : ℤ)
    (hr : ∀ x, K.kind x ≠ .optional → 0 ≤ K.r x ∧ K.r x < R) :
    ∀ n : ℕ, (n : ℤ) < R → Vis K M n →
      ∃ e k, ESpec K M n e ∧ 2 * k = (AAlt K M n).card ∧ KReach K R ⟨n, e, k⟩ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hnR hVn
  by_cases hA : ∃ v, K.kind v ≠ .optional ∧ K.kind (M v) = .active ∧ K.r (M v) < n ∧
      K.r v = n
  · obtain ⟨v, hvo, hu, hlt, hvn⟩ := hA
    set u := M v with hu_def
    have hMu : M u = v := invol hM hvo
    have ha0 := (hr u (act_ne_opt hu)).1
    have hVa : Vis K M (K.r u) := by
      rintro u' hu' ⟨h1, h2⟩
      by_cases he : u' = u
      · rw [he] at h1; exact lt_irrefl _ h1
      · apply H5 hM he hu' hu; rw [hMu]; exact ⟨h2, by omega⟩
    obtain ⟨e, k, hE, hk, hR⟩ := ih (K.r u).toNat (by omega) (by omega)
      (by rw [Int.toNat_of_nonneg ha0]; exact hVa)
    rw [Int.toNat_of_nonneg ha0] at hE hk hR
    have hstart : ∀ w, K.kind w = .active → K.r w = (K.r u) → (K.r u) < K.r (M w) → some u = some w := by
      intro w hw hwa hlt'
      by_contra hne
      have hne' : w ≠ u := fun h => hne (by rw [h])
      apply H5 hM hne' hw hu; rw [hMu]; exact ⟨by omega, by omega⟩
    have huo : ∀ w, some u = some w → (K.r u) < K.r (M w) := by
      intro w hw; cases hw; rw [hMu]; omega
    obtain ⟨hT, hjj⟩ := tier_ok hM hE hstart huo
    have hcj := card_jump hM hu rfl (show (K.r u) < K.r (M u) by rw [hMu]; omega)
    have hJ : JumpOK K (K.r u) e (k + ((PP K M (K.r u)).card / 2)) u (M u) := by
      have hpos : (K.r u) < K.r (M u) := by rw [hMu]; omega
      refine ⟨(hM.2.1 u (act_ne_opt hu)).2.1, ?_, partner_nonopt hM (act_ne_opt hu), hpos,
        ?_, cap hM hu, ?_, ?_, ?_, ?_⟩
      · intro h; have := ((hE (M u)).1 h).2.2.2; omega
      · intro h
        by_contra hm
        have := hM.2.2.1 u (act_ne_opt hu)
        rcases this with h' | h' | h' | h'
        · rw [h] at h'; exact absurd h'.2 (by decide)
        · exact hm h'.2.1
        · rw [h] at h'; exact absurd h'.1 (by decide)
        · exact act_ne_opt hu h'.1
      · intro h; have := cap hM h; rw [invol hM (act_ne_opt hu)] at this; exact this
      · intro w hw h1 h2
        exact (tm_of hM hw (by rw [(interior hM hu hw h1 h2).1]; decide)).2
      · have := AAlt_le hM (K.r (M u)); rw [hcj] at this
        split_ifs at this ⊢ <;> omega
      · intro τ h1 h2
        have := hall_jump hM hu rfl h1 h2
        have e2 : ((k + ((PP K M (K.r u)).card / 2) : ℕ) : ℤ) * 2 = (((AAlt K M (K.r u)).card + (PP K M (K.r u)).card : ℕ) : ℤ) := by
          push_cast; omega
        push_cast at e2 this ⊢; omega
    have hR' := KReach.jump hR hu rfl
      (by intro h; have := ((hE u).1 h).2.2.1; rw [hMu] at this; omega) hT hJ
    rw [hMu, hvn] at hR'
    refine ⟨some v, _, ?_, ?_, hR'⟩
    · intro v'
      constructor
      · intro h; cases h; exact ⟨hvo, hu, hlt, hvn⟩
      · rintro ⟨hvo', hMa', hlt', hvn'⟩
        by_contra hne
        have hne' : M v' ≠ u := by
          intro h; apply hne; rw [← invol hM hvo', h, hMu]
        apply H5 hM hne' hMa' hu
        rw [invol hM hvo', hMu]; exact ⟨by omega, by omega⟩
    · rw [← hvn, ← hMu, hcj]; split_ifs <;> omega
  · 
    rcases Nat.eq_zero_or_pos n with hn0 | hn0
    · subst hn0
      refine ⟨none, 0, ?_, ?_, ?_⟩
      · intro v; simp only [reduceCtorEq, false_iff, not_and]
        intro hvo hMa hlt; have := (hr _ (act_ne_opt hMa)).1; push_cast at hlt; omega
      · symm; rw [Finset.card_eq_zero, AAlt, Finset.filter_eq_empty_iff]
        rintro w - ⟨ha, hMa, h⟩
        have := (hr _ (act_ne_opt ha)).1; have := (hr _ (act_ne_opt hMa)).1
        push_cast at h; omega
      · apply KReach.init
        have : (Finset.univ.filter fun w => K.kind w = .active ∧
            dz K w ≤ ((-1 : ℤ) : WithTop ℤ)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          rintro w - ⟨ha, hd⟩
          have := dz_le hM ha hd
          have := (hr _ (act_ne_opt ha)).1
          have := (hr _ (partner_nonopt hM (act_ne_opt ha))).1
          omega
        unfold S0; rw [this]; simp
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hns : ∀ w, K.kind w = .active → K.r w = m → K.r (M w) ≤ m := by
        intro w hw hwm
        by_contra hc
        by_cases h : K.r (M w) = ((m + 1 : ℕ) : ℤ)
        · apply hA
          refine ⟨M w, partner_nonopt hM (act_ne_opt hw), ?_, ?_, h⟩
          · rw [invol hM (act_ne_opt hw)]; exact hw
          · rw [invol hM (act_ne_opt hw)]; push_cast; omega
        · apply hVn w hw; push_cast at h ⊢; omega
      have hVm : Vis K M m := by
        rintro w hw ⟨h1, h2⟩
        by_cases h : K.r (M w) = ((m + 1 : ℕ) : ℤ)
        · apply hA
          refine ⟨M w, partner_nonopt hM (act_ne_opt hw), ?_, ?_, h⟩
          · rw [invol hM (act_ne_opt hw)]; exact hw
          · rw [invol hM (act_ne_opt hw)]; push_cast; omega
        · apply hVn w hw; push_cast at h ⊢; omega
      obtain ⟨e, k, hE, hk, hR⟩ := ih m (by omega) (by push_cast at hnR; omega) hVm
      obtain ⟨hT, hjj⟩ := tier_ok (uo := none) hM hE
        (by intro w hw h1 h2; have := hns w hw h1; omega) (by intro w h; cases h)
      have hcn := card_next hM hns
      have hR' := KReach.next (jj := (PP K M m).card / 2) hR hT
        (by have := AAlt_le hM ((m : ℤ) + 1); omega)
        (by have := hall_next hM hVm hns; push_cast; omega)
        (by push_cast at hnR; omega)
      refine ⟨none, _, ?_, ?_, by push_cast; exact hR'⟩
      · intro v; simp only [reduceCtorEq, false_iff]
        intro h; exact hA ⟨v, h⟩
      · push_cast; rw [hcn]; omega
end
end KCm
open KCm in
theorem kmand_complete' {ι : Type} [Fintype ι] [DecidableEq ι] (K : Kernel ι ℤ) (R : ℤ)
    (hr : ∀ x, K.kind x ≠ .optional → 0 ≤ K.r x ∧ K.r x < R) :
    (∃ M, KSolM K M) → KMandOK K R := by
  rintro ⟨M, hM⟩
  by_cases h0 : nA K = 0 ∧ nT K = 0
  · exact Or.inl h0
  right
  obtain ⟨hc, ⟨m, hm⟩⟩ := counts hM
  have hKK : 2 * KK K = (AAall K M).card := by unfold KK; omega
  refine ⟨by omega, ⟨m, by omega⟩, ?_⟩
  have hR0 : 0 < R := by
    have : ∃ x, K.kind x ≠ .optional := by
      by_contra hn
      push Not at hn
      apply h0
      constructor
      · unfold nA; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x _ h; rw [hn x] at h; exact absurd h (by decide)
      · unfold nT; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x _ h; rw [hn x] at h; exact absurd h (by decide)
    obtain ⟨x, hx⟩ := this
    have := hr x hx; omega
  have hV : Vis K M (R - 1) := by
    rintro u hu ⟨h1, h2⟩
    have := (hr _ (partner_nonopt hM (act_ne_opt hu))).2; omega
  have hns : ∀ w, K.kind w = .active → K.r w = R - 1 → K.r (M w) ≤ R - 1 := by
    intro w hw _; have := (hr _ (partner_nonopt hM (act_ne_opt hw))).2; omega
  have hcast : (((R - 1).toNat : ℕ) : ℤ) = R - 1 := Int.toNat_of_nonneg (by omega)
  obtain ⟨e, k, hE, hk, hRe⟩ := walk hM R hr (R - 1).toNat (by omega) (by rw [hcast]; exact hV)
  rw [hcast] at hE hk hRe
  obtain ⟨hT, hjj⟩ := tier_ok (uo := none) hM hE
    (by intro w hw h1 h2; have := hns w hw h1; omega) (by intro w h; cases h)
  have hcn := card_next hM hns
  have hall : AAlt K M (R - 1 + 1) = AAall K M := by
    ext w
    simp only [AAlt, AAall, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => ⟨h.1, h.2.1⟩
    · intro h; refine ⟨h.1, h.2, ?_⟩; have := (hr _ (act_ne_opt h.1)).2; omega
  rw [hall] at hcn
  refine ⟨e, k, (PP K M (R - 1)).card / 2, hRe, hT, by omega, ?_⟩
  have := hall_next hM hV hns
  rw [hall] at this
  push_cast; omega
end WSR
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR
open TwoMasterRoommates.Capped
theorem kmand_sound {ι : Type} [Fintype ι] [DecidableEq ι] (K : Kernel ι ℤ) (R : ℤ)
    (hr : ∀ x, K.kind x ≠ .optional → 0 ≤ K.r x ∧ K.r x < R) :
    KMandOK K R → ∃ M, KSolM K M := kmand_sound' K R hr
theorem kmand_complete {ι : Type} [Fintype ι] [DecidableEq ι] (K : Kernel ι ℤ) (R : ℤ)
    (hr : ∀ x, K.kind x ≠ .optional → 0 ≤ K.r x ∧ K.r x < R) :
    (∃ M, KSolM K M) → KMandOK K R := kmand_complete' K R hr
end WSR
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR
open TwoMasterRoommates.Capped
namespace KO
section
variable {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
abbrev lex (K : Kernel ι ℤ) (a b : ι) : Prop := K.r a < K.r b ∨ (K.r a = K.r b ∧ a < b)
lemma lex_trans (K : Kernel ι ℤ) {a b c : ι} (h1 : lex K a b) (h2 : lex K b c) : lex K a c := by
  unfold lex at *
  rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩
  · left; omega
  · left; omega
  · left; omega
  · right; exact ⟨h1.trans h2, h1'.trans h2'⟩
lemma lex_irrefl (K : Kernel ι ℤ) (a : ι) : ¬ lex K a a := by
  unfold lex; simp
lemma lex_total (K : Kernel ι ℤ) {a b : ι} (h : a ≠ b) : lex K a b ∨ lex K b a := by
  unfold lex
  rcases lt_trichotomy (K.r a) (K.r b) with h1 | h1 | h1
  · exact Or.inl (Or.inl h1)
  · rcases lt_or_gt_of_ne h with h2 | h2
    · exact Or.inl (Or.inr ⟨h1, h2⟩)
    · exact Or.inr (Or.inr ⟨h1.symm, h2⟩)
  · exact Or.inr (Or.inl h1)
lemma pos_def (K : Kernel ι ℤ) (y : ι) :
    pos K y = (Finset.univ.filter fun y' => K.kind y' = Kind.optional ∧ lex K y' y).card := rfl
lemma pos_lt_pos (K : Kernel ι ℤ) {x y : ι} (hx : K.kind x = .optional) (h : lex K x y) :
    pos K x < pos K y := by
  rw [pos_def, pos_def]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨x, by simp [hx, h], by simp [lex_irrefl]⟩
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact ⟨hz.1, lex_trans K hz.2 h⟩
lemma r_le_of_pos_lt (K : Kernel ι ℤ) {x y : ι} (hx : K.kind x = .optional)
    (h : pos K y < pos K x) : K.r y ≤ K.r x := by
  by_contra hc
  push Not at hc
  have := pos_lt_pos K hx (Or.inl hc)
  omega
lemma pos_injOn (K : Kernel ι ℤ) :
    Set.InjOn (pos K) (Finset.univ.filter fun y => K.kind y = .optional : Finset ι) := by
  intro a ha b hb hab
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
  by_contra hne
  rcases lex_total K hne with h | h
  · have := pos_lt_pos K ha h; omega
  · have := pos_lt_pos K hb h; omega
lemma pos_lt_nO (K : Kernel ι ℤ) {y : ι} (hy : K.kind y = .optional) : pos K y < nO K := by
  rw [pos_def, nO]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨y, by simp [hy], by simp [lex_irrefl]⟩
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact hz.1
noncomputable def P (K : Kernel ι ℤ) (ℓ : ℕ) : Finset ι :=
  Finset.univ.filter fun y => K.kind y = .optional ∧ pos K y < ℓ
lemma card_P (K : Kernel ι ℤ) {ℓ : ℕ} (hℓ : ℓ ≤ nO K) : (P K ℓ).card = ℓ := by
  set O : Finset ι := Finset.univ.filter fun y => K.kind y = .optional with hO
  have himg : O.image (pos K) = Finset.range (nO K) := by
    apply Finset.eq_of_subset_of_card_le
    · intro n hn
      simp only [Finset.mem_image, hO, Finset.mem_filter, Finset.mem_univ, true_and] at hn
      obtain ⟨y, hy, rfl⟩ := hn
      exact Finset.mem_range.2 (pos_lt_nO K hy)
    · rw [Finset.card_image_of_injOn (pos_injOn K), Finset.card_range]; rfl
  have hP : P K ℓ = O.filter fun y => pos K y < ℓ := by
    ext y; simp [P, hO]
  have hinj : Set.InjOn (pos K) (O.filter fun y => pos K y < ℓ : Finset ι) := by
    intro a ha b hb hab
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ha hb
    exact pos_injOn K (by simpa [hO] using ha.1) (by simpa [hO] using hb.1) hab
  have himg2 : (O.filter fun y => pos K y < ℓ).image (pos K) = Finset.range ℓ := by
    ext n
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨y, ⟨_, hy⟩, rfl⟩; exact hy
    · intro hn
      have : n ∈ O.image (pos K) := by rw [himg]; exact Finset.mem_range.2 (by omega)
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 this
      exact ⟨y, ⟨hy, hn⟩, rfl⟩
  rw [hP, ← Finset.card_image_of_injOn hinj, himg2, Finset.card_range]
lemma pk_kind (K : Kernel ι ℤ) (ℓ : ℕ) (y : ι) : (prefK K ℓ).kind y =
    if K.kind y = .optional ∧ pos K y < ℓ then .token else K.kind y := rfl
lemma pk_active (K : Kernel ι ℤ) (ℓ : ℕ) (y : ι) :
    (prefK K ℓ).kind y = .active ↔ K.kind y = .active := by
  rw [pk_kind]; split_ifs with h
  · simp [h.1]
  · rfl
lemma pk_opt (K : Kernel ι ℤ) (ℓ : ℕ) (y : ι) :
    (prefK K ℓ).kind y = .optional ↔ K.kind y = .optional ∧ ¬ pos K y < ℓ := by
  rw [pk_kind]; split_ifs with h
  · simp [h.2]
  · constructor
    · intro h'; exact ⟨h', fun h'' => h ⟨h', h''⟩⟩
    · intro h'; exact h'.1
lemma perm_of_pk (K : Kernel ι ℤ) (ℓ : ℕ) {v w : ι} (h : KPermitted (prefK K ℓ) v w) :
    KPermitted K v w := by
  unfold KPermitted at h ⊢
  have hm : (prefK K ℓ).marked = K.marked := rfl
  simp only [ne_eq, pk_active, hm] at h
  rcases h with h | h | h | ⟨h1, h2⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr ⟨((pk_opt K ℓ v).1 h1).1, ((pk_opt K ℓ w).1 h2).1⟩))
lemma pk_of_perm (K : Kernel ι ℤ) (ℓ : ℕ) {v w : ι} (h : KPermitted K v w)
    (hn : ¬ (K.kind v = .optional ∧ K.kind w = .optional)) : KPermitted (prefK K ℓ) v w := by
  unfold KPermitted at h ⊢
  have hm : (prefK K ℓ).marked = K.marked := rfl
  simp only [ne_eq, pk_active, hm]
  rcases h with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact absurd h hn
lemma exists_pairing : ∀ (k : ℕ) (S : Finset ι), S.card = 2 * k → ∃ f : ι → ι,
    (∀ x ∈ S, f x ∈ S ∧ f x ≠ x ∧ f (f x) = x) ∧ ∀ x ∉ S, f x = x
  | 0, S, h => ⟨id, by
      intro x hx
      have : S = ∅ := Finset.card_eq_zero.1 (by omega)
      subst this; simp at hx, fun _ _ => rfl⟩
  | k + 1, S, h => by
    obtain ⟨a, ha⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
    have h1 : (S.erase a).card = 2 * k + 1 := by rw [Finset.card_erase_of_mem ha]; omega
    obtain ⟨b, hb⟩ : (S.erase a).Nonempty := Finset.card_pos.1 (by omega)
    have h2 : ((S.erase a).erase b).card = 2 * k := by rw [Finset.card_erase_of_mem hb]; omega
    obtain ⟨g, hg1, hg2⟩ := exists_pairing k _ h2
    have hab : b ≠ a := (Finset.mem_erase.1 hb).1
    have hbS : b ∈ S := (Finset.mem_erase.1 hb).2
    refine ⟨fun x => if x = a then b else if x = b then a else g x, ?_, ?_⟩
    · intro x hx
      by_cases hxa : x = a
      · subst hxa; simp [hab, hbS]
      by_cases hxb : x = b
      · subst hxb; simp [hab, ha, Ne.symm hab]
      have hx' : x ∈ (S.erase a).erase b := by simp [hxa, hxb, hx]
      obtain ⟨m, n, o⟩ := hg1 x hx'
      simp only [Finset.mem_erase] at m
      simp [hxa, hxb, m.1, m.2.1, m.2.2, n, o]
    · intro x hx
      have hxa : x ≠ a := fun h => hx (h ▸ ha)
      have hxb : x ≠ b := fun h => hx (h ▸ hbS)
      simp [hxa, hxb, hg2 x (by simp [hx])]
lemma even_card_of_pairing (S : Finset ι) (f : ι → ι)
    (hf : ∀ x ∈ S, f x ∈ S ∧ f x ≠ x ∧ f (f x) = x) : Even S.card := by
  have hAB : (S.filter fun x => x < f x).card = (S.filter fun x => ¬ x < f x).card := by
    apply Finset.card_nbij' f f
    · intro x hx
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx ⊢
      obtain ⟨m, _, o⟩ := hf x hx.1
      refine ⟨m, ?_⟩; rw [o]; exact not_lt.2 hx.2.le
    · intro x hx
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx ⊢
      obtain ⟨m, n, o⟩ := hf x hx.1
      refine ⟨m, ?_⟩; rw [o]; exact lt_of_le_of_ne (not_lt.1 hx.2) n
    · intro x hx
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx
      exact (hf x hx.1).2.2
    · intro x hx
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx
      exact (hf x hx.1).2.2
  rw [← Finset.card_filter_add_card_filter_not (s := S) (fun x => x < f x), hAB]
  exact ⟨_, rfl⟩
lemma card_pkopt (K : Kernel ι ℤ) {ℓ : ℕ} (hℓ : ℓ ≤ nO K) :
    (Finset.univ.filter fun x => (prefK K ℓ).kind x = .optional).card = nO K - ℓ := by
  have h := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun y => K.kind y = .optional) (fun y => pos K y < ℓ)
  have e1 : ((Finset.univ.filter fun y => K.kind y = .optional).filter fun y => pos K y < ℓ)
      = P K ℓ := by ext y; simp [P]
  have e2 : ((Finset.univ.filter fun y => K.kind y = .optional).filter fun y => ¬ pos K y < ℓ)
      = Finset.univ.filter fun x => (prefK K ℓ).kind x = .optional := by
    ext y; simp [pk_opt]
  rw [e1, e2, card_P K hℓ] at h
  change _ = (Finset.univ.filter fun y => K.kind y = .optional).card - ℓ
  omega
lemma sound_dir (K : Kernel ι ℤ) (R : ℤ) (hr : ∀ x, 0 ≤ K.r x ∧ K.r x < R) :
    KOptOK K R → ∃ M, KSolution K M := by
  rintro ⟨ℓ, hℓ, hev, hmand⟩
  obtain ⟨M, h1, h2, h3, h4, h5⟩ := kmand_sound (prefK K ℓ) R (fun x _ => hr x) hmand
  set S := Finset.univ.filter fun x => (prefK K ℓ).kind x = .optional with hS
  have hSc : S.card = nO K - ℓ := card_pkopt K hℓ
  obtain ⟨k, hk⟩ := hev
  obtain ⟨f, hf1, hf2⟩ := exists_pairing k S (by rw [hSc, hk]; ring)
  have memS : ∀ x, x ∈ S ↔ (prefK K ℓ).kind x = .optional := by intro x; simp [hS]
  refine ⟨fun x => if x ∈ S then f x else M x, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ S
    · have := hf1 x hx; simp [hx, this.1, this.2.2]
    · have hx' := (memS x).not.1 hx
      obtain ⟨m, _, o⟩ := h2 x hx'
      have : M x ∉ S := (memS _).not.2 o
      simp [hx, this, m]
  · intro x
    by_cases hx : x ∈ S
    · simp [hx, (hf1 x hx).2.1]
    · simp [hx, (h2 x ((memS x).not.1 hx)).2.1]
  · intro v
    by_cases hv : v ∈ S
    · simp only [hv, if_true]
      have a1 := (memS v).1 hv
      have a2 := (memS _).1 (hf1 v hv).1
      exact Or.inr (Or.inr (Or.inr ⟨((pk_opt K ℓ v).1 a1).1, ((pk_opt K ℓ _).1 a2).1⟩))
    · simp only [hv, if_false]
      exact perm_of_pk K ℓ (h3 v ((memS v).not.1 hv))
  · intro w hw
    have hw' : (prefK K ℓ).kind w = .active := (pk_active K ℓ w).2 hw
    have : w ∉ S := by rw [memS, hw']; simp
    simp only [this, if_false]
    exact h4 w hw'
  · intro u v huv hu hv
    have hu' : (prefK K ℓ).kind u = .active := (pk_active K ℓ u).2 hu
    have hv' : (prefK K ℓ).kind v = .active := (pk_active K ℓ v).2 hv
    have hu'' : u ∉ S := by rw [memS, hu']; simp
    have hv'' : v ∉ S := by rw [memS, hv']; simp
    simp only [hu'', hv'', if_false]
    exact h5 u v huv hu' hv'
noncomputable def used (K : Kernel ι ℤ) (M : ι → ι) : Finset ι :=
  Finset.univ.filter fun y => K.kind y = .optional ∧ K.kind (M y) ≠ .optional
lemma exchange (K : Kernel ι ℤ) (M : ι → ι) (hM : KSolution K M) {x y : ι}
    (hx : x ∈ used K M) (hyo : K.kind y = .optional) (hy : y ∉ used K M) (hr : K.r y ≤ K.r x) :
    KSolution K (fun w => Equiv.swap x y (M (Equiv.swap x y w))) ∧
    used K (fun w => Equiv.swap x y (M (Equiv.swap x y w))) = insert y ((used K M).erase x) := by
  obtain ⟨⟨hinv, hfix⟩, hperm, hcap, hst⟩ := hM
  simp only [used, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at hx hy
  have hMy := hy hyo
  have hk : K.kind x = K.kind y := by rw [hx.1, hyo]
  have hxy : x ≠ y := by rintro rfl; exact hx.2 hMy
  have kind_sw : ∀ z, K.kind (Equiv.swap x y z) = K.kind z := by
    intro z
    rcases eq_or_ne z x with rfl | hzx
    · simp [hk]
    rcases eq_or_ne z y with rfl | hzy
    · simp [hk]
    · rw [Equiv.swap_apply_of_ne_of_ne hzx hzy]
  have fix_act : ∀ z, K.kind z = .active → Equiv.swap x y z = z := by
    intro z hz
    apply Equiv.swap_apply_of_ne_of_ne
    · rintro rfl; rw [hx.1] at hz; exact absurd hz (by decide)
    · rintro rfl; rw [hyo] at hz; exact absurd hz (by decide)
  have perm_sw : ∀ a b, KPermitted K a b →
      KPermitted K (Equiv.swap x y a) (Equiv.swap x y b) := by
    intro a b h
    unfold KPermitted at h ⊢
    rw [kind_sw, kind_sw]
    rcases h with h | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h1, by rw [fix_act a h1]; exact h2, h3⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h1, by rw [fix_act b h1]; exact h2, h3⟩))
    · exact Or.inr (Or.inr (Or.inr h))
  have rle : ∀ w, K.kind w = .active → K.r (Equiv.swap x y (M w)) ≤ K.r (M w) := by
    intro w hw
    by_cases h1 : M w = x
    · rw [h1, Equiv.swap_apply_left]; exact hr
    by_cases h2 : M w = y
    · exfalso
      have e : M y = w := by rw [← h2]; exact hinv w
      rw [e, hw] at hMy; exact absurd hMy (by decide)
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
  · intro w
    show Equiv.swap x y (M (Equiv.swap x y (Equiv.swap x y (M (Equiv.swap x y w))))) = w
    rw [Equiv.swap_apply_self, hinv (Equiv.swap x y w), Equiv.swap_apply_self]
  · intro w h
    have := congrArg (Equiv.swap x y) h
    simp only [Equiv.swap_apply_self] at this
    exact hfix _ this
  · intro v
    show KPermitted K v (Equiv.swap x y (M (Equiv.swap x y v)))
    have := perm_sw _ _ (hperm (Equiv.swap x y v))
    rwa [Equiv.swap_apply_self] at this
  · intro w hw
    show (K.r (Equiv.swap x y (M (Equiv.swap x y w))) : WithTop ℤ) ≤ K.c w
    rw [fix_act w hw]
    exact le_trans (WithTop.coe_le_coe.2 (rle w hw)) (hcap w hw)
  · intro u v huv hu hv
    show ¬ (K.r v < K.r (Equiv.swap x y (M (Equiv.swap x y u))) ∧
      K.r u < K.r (Equiv.swap x y (M (Equiv.swap x y v))))
    rw [fix_act u hu, fix_act v hv]
    rintro ⟨h1, h2⟩
    exact hst u v huv hu hv ⟨lt_of_lt_of_le h1 (rle u hu), lt_of_lt_of_le h2 (rle v hv)⟩
  · ext w
    simp only [used, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_erase, kind_sw]
    rcases eq_or_ne w x with rfl | hwx
    · simp only [Equiv.swap_apply_left, hMy, hxy]; simp
    rcases eq_or_ne w y with rfl | hwy
    · simp only [Equiv.swap_apply_right]; simp [hyo, hx.2]
    · rw [Equiv.swap_apply_of_ne_of_ne hwx hwy]; simp [hwx, hwy]
lemma iterate (K : Kernel ι ℤ) (ℓ : ℕ) (hPc : (P K ℓ).card = ℓ) : ∀ (n : ℕ) (M : ι → ι),
    KSolution K M → ((used K M) \ P K ℓ).card = n → (used K M).card = ℓ →
    ∃ M₁, KSolution K M₁ ∧ used K M₁ = P K ℓ
  | 0, M, hM, hn, hc => ⟨M, hM, by
      have hsub : used K M ⊆ P K ℓ :=
        Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 hn)
      exact Finset.eq_of_subset_of_card_le hsub (by omega)⟩
  | n + 1, M, hM, hn, hc => by
    obtain ⟨x, hx⟩ : ((used K M) \ P K ℓ).Nonempty := Finset.card_pos.1 (by omega)
    have h1 := Finset.card_sdiff_add_card_inter (used K M) (P K ℓ)
    have h2 := Finset.card_sdiff_add_card_inter (P K ℓ) (used K M)
    rw [Finset.inter_comm] at h2
    obtain ⟨y, hy⟩ : ((P K ℓ) \ used K M).Nonempty := Finset.card_pos.1 (by omega)
    have hx' := Finset.mem_sdiff.1 hx
    have hy' := Finset.mem_sdiff.1 hy
    have hxo : K.kind x = .optional := (Finset.mem_filter.1 hx'.1).2.1
    have hyP := (Finset.mem_filter.1 hy'.1).2
    have hxP : ¬ pos K x < ℓ := fun h => hx'.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hxo, h⟩)
    have hr : K.r y ≤ K.r x := r_le_of_pos_lt K hxo (by omega)
    obtain ⟨hM', hu⟩ := exchange K M hM hx'.1 hyP.1 hy'.2 hr
    refine iterate K ℓ hPc n _ hM' ?_ ?_
    · rw [hu]
      have e : insert y ((used K M).erase x) \ P K ℓ = ((used K M) \ P K ℓ).erase x := by
        ext z
        by_cases hz : z = y
        · subst hz; simp [hy'.1]
        · simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, hz, false_or]
          tauto
      rw [e, Finset.card_erase_of_mem hx]; omega
    · have hyx : y ∉ (used K M).erase x := fun h => hy'.2 (Finset.mem_of_mem_erase h)
      rw [hu, Finset.card_insert_of_notMem hyx, Finset.card_erase_of_mem hx'.1]
      have := Finset.card_pos.2 ⟨x, hx'.1⟩
      omega
lemma complete_dir (K : Kernel ι ℤ) (R : ℤ) (hr : ∀ x, 0 ≤ K.r x ∧ K.r x < R) :
    (∃ M, KSolution K M) → KOptOK K R := by
  rintro ⟨M₀, hM₀⟩
  have hO : used K M₀ ⊆ Finset.univ.filter fun y => K.kind y = .optional := by
    intro y hy
    simp only [used, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact hy.1
  have hℓ : (used K M₀).card ≤ nO K := Finset.card_le_card hO
  refine ⟨(used K M₀).card, hℓ, ?_, ?_⟩
  · have hU : ((Finset.univ.filter fun y => K.kind y = .optional) \ used K M₀).card =
        nO K - (used K M₀).card := by
      rw [Finset.card_sdiff_of_subset hO]; rfl
    rw [← hU]
    apply even_card_of_pairing _ M₀
    intro x hx
    simp only [used, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, not_and,
      not_not] at hx ⊢
    have hMx := hx.2 hx.1
    have hinv := hM₀.1.1 x
    refine ⟨⟨hMx, fun _ => by rw [hinv]; exact hx.1⟩, hM₀.1.2 x, hinv⟩
  · set ℓ := (used K M₀).card with hℓdef
    obtain ⟨M₁, hM₁, hu⟩ := iterate K ℓ (card_P K hℓ) _ M₀ hM₀ rfl rfl
    apply kmand_complete (prefK K ℓ) R (fun x _ => hr x)
    obtain ⟨⟨hinv, hfix⟩, hperm, hcap, hst⟩ := hM₁
    have memU : ∀ z, z ∈ used K M₁ ↔ K.kind z = .optional ∧ K.kind (M₁ z) ≠ .optional := by
      intro z; simp [used]
    have memP : ∀ z, z ∈ P K ℓ ↔ K.kind z = .optional ∧ pos K z < ℓ := by
      intro z; simp [P]
    have npo : ∀ z, (prefK K ℓ).kind z ≠ .optional → (prefK K ℓ).kind (M₁ z) ≠ .optional ∧
        ¬ (K.kind z = .optional ∧ K.kind (M₁ z) = .optional) := by
      intro z hz
      simp only [ne_eq, pk_opt] at hz ⊢
      by_cases hzo : K.kind z = .optional
      · have hzP : z ∈ P K ℓ := (memP z).2 ⟨hzo, by tauto⟩
        rw [← hu, memU] at hzP
        exact ⟨fun h => hzP.2 h.1, fun h => hzP.2 h.2⟩
      · refine ⟨?_, fun h => hzo h.1⟩
        rintro ⟨h1, h2⟩
        have : M₁ z ∈ used K M₁ := (memU _).2 ⟨h1, by rw [hinv z]; exact hzo⟩
        rw [hu, memP] at this
        exact h2 this.2
    refine ⟨fun x => if (prefK K ℓ).kind x = .optional then x else M₁ x, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx; simp [hx]
    · intro x hx
      have := npo x hx
      simp only [hx, this.1, if_false]
      exact ⟨hinv x, hfix x, this.1⟩
    · intro v hv
      simp only [hv, if_false]
      exact pk_of_perm K ℓ (hperm v) (npo v hv).2
    · intro w hw
      have hw' := (pk_active K ℓ w).1 hw
      have : (prefK K ℓ).kind w ≠ .optional := by rw [hw]; simp
      simp only [this, if_false]
      exact hcap w hw'
    · intro u v huv hu hv
      have hu' := (pk_active K ℓ u).1 hu
      have hv' := (pk_active K ℓ v).1 hv
      have h1 : (prefK K ℓ).kind u ≠ .optional := by rw [hu]; simp
      have h2 : (prefK K ℓ).kind v ≠ .optional := by rw [hv]; simp
      simp only [h1, h2, if_false]
      exact hst u v huv hu' hv'
end
end KO
theorem kopt_correct' {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι] (K : Kernel ι ℤ)
    (R : ℤ) (hr : ∀ x, 0 ≤ K.r x ∧ K.r x < R) : KOptOK K R ↔ ∃ M, KSolution K M :=
  ⟨KO.sound_dir K R hr, KO.complete_dir K R hr⟩
end WSR
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR
open TwoMasterRoommates.Capped
theorem kopt_correct {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι] (K : Kernel ι ℤ) (R : ℤ)
    (hr : ∀ x, 0 ≤ K.r x ∧ K.r x < R) :
    KOptOK K R ↔ ∃ M, KSolution K M := kopt_correct' K R hr
end WSR
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace TwoMasterRoommates.Capped
def Kernel.comap {ι ι' R : Type} [LinearOrder R] (K : Kernel ι' R) (e : ι ≃ ι') : Kernel ι R :=
  ⟨K.kind ∘ e, K.marked ∘ e, K.r ∘ e, K.c ∘ e⟩
end TwoMasterRoommates.Capped
namespace WSR
open TwoMasterRoommates.Capped
lemma comap_comap_symm {ι ι' R : Type} [LinearOrder R] (K : Kernel ι' R) (e : ι ≃ ι') :
    (K.comap e).comap e.symm = K := by
  cases K
  simp [Kernel.comap, Function.comp_def]
lemma ksolution_comap_of {ι ι' R : Type} [LinearOrder R] (K : Kernel ι' R) (e : ι ≃ ι')
    (M : ι' → ι') (h : KSolution K M) : KSolution (K.comap e) (e.symm ∘ M ∘ e) := by
  obtain ⟨⟨hinv, hfix⟩, hperm, hcap, hst⟩ := h
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro x; simp [hinv (e x)]
  · intro x hx
    apply hfix (e x)
    have := congrArg e hx
    simpa using this
  · intro v
    simpa [KPermitted, Kernel.comap] using hperm (e v)
  · intro w hw
    simpa [Kernel.comap] using hcap (e w) hw
  · intro u v huv hu hv
    simpa [Kernel.comap] using hst (e u) (e v) (e.injective.ne huv) hu hv
theorem ksolution_comap {ι ι' R : Type} [LinearOrder R] (K : Kernel ι' R) (e : ι ≃ ι')
    (M : ι' → ι') : KSolution K M ↔ KSolution (K.comap e) (e.symm ∘ M ∘ e) := by
  refine ⟨ksolution_comap_of K e M, fun h => ?_⟩
  have := ksolution_comap_of (K.comap e) e.symm _ h
  rw [comap_comap_symm] at this
  have hM : (e.symm.symm ∘ (e.symm ∘ M ∘ e) ∘ e.symm) = M := by
    funext x; simp
  rwa [hM] at this
end WSR
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR.MG
open TwoMasterRoommates.Capped WSR
theorem ksol_transfer {ι : Type} (K K' : Kernel ι ℤ) (hk : ∀ x, K'.kind x = K.kind x)
    (hm : ∀ x, K'.marked x = K.marked x) (hr : ∀ x y, K'.r x < K'.r y ↔ K.r x < K.r y)
    (hc : ∀ w x, K.kind w = .active →
      ((K'.r x : WithTop ℤ) ≤ K'.c w ↔ (K.r x : WithTop ℤ) ≤ K.c w))
    (M : ι → ι) : KSolution K' M ↔ KSolution K M := by
  unfold KSolution KPermitted
  simp only [hk, hm, hr]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, fun w hw => (hc w (M w) hw).1 (h3 w hw), h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, fun w hw => (hc w (M w) hw).2 (h3 w hw), h4⟩
variable {n : ℕ}
section
variable (F : Instance ℤ n) (s : BatchState n) (I : ℤ) (teb tz hl ht : Option (ActualEdge n))
  (q2 : ℕ)
theorem mem_actList (x : Fin n) :
    x ∈ actList F s I (slots s teb tz hl ht) ↔ x ∈ batchActual F s I (FsE s teb tz hl ht) := by
  rw [mem_actual]
  simp [actList]
theorem nodup_actList : (actList F s I (slots s teb tz hl ht)).Nodup :=
  (List.nodup_finRange n).filter _
noncomputable def eA : Fin (actList F s I (slots s teb tz hl ht)).length ≃
    {v // v ∈ batchActual F s I (FsE s teb tz hl ht)} :=
  (List.Nodup.getEquiv _ (nodup_actList F s I teb tz hl ht)).trans
    (Equiv.subtypeEquivRight (mem_actList F s I teb tz hl ht))
theorem eA_val (p : Fin (actList F s I (slots s teb tz hl ht)).length) :
    (eA F s I teb tz hl ht p).val = (actList F s I (slots s teb tz hl ht)).get p := by
  simp [eA]
noncomputable def ePop : Fin (bkSize F s I (slots s teb tz hl ht) q2) ≃
    BatchPopulation F s I (FsE s teb tz hl ht) q2 where
  toFun p :=
    if h : p.val < (actList F s I (slots s teb tz hl ht)).length then
      Sum.inl (eA F s I teb tz hl ht ⟨p.val, h⟩)
    else if h2 : p.val < (actList F s I (slots s teb tz hl ht)).length + s.q then
      Sum.inr (Sum.inl ⟨p.val - (actList F s I (slots s teb tz hl ht)).length, by omega⟩)
    else Sum.inr (Sum.inr ⟨p.val - (actList F s I (slots s teb tz hl ht)).length - s.q, by
      have := p.2; unfold bkSize at this; omega⟩)
  invFun x := match x with
    | Sum.inl y => ⟨((eA F s I teb tz hl ht).symm y).val, by
        have := ((eA F s I teb tz hl ht).symm y).2; unfold bkSize; omega⟩
    | Sum.inr (Sum.inl k) => ⟨(actList F s I (slots s teb tz hl ht)).length + k.val, by
        have := k.2; unfold bkSize; omega⟩
    | Sum.inr (Sum.inr k) => ⟨(actList F s I (slots s teb tz hl ht)).length + s.q + k.val, by
        have := k.2; unfold bkSize; omega⟩
  left_inv p := by
    by_cases h : p.val < (actList F s I (slots s teb tz hl ht)).length
    · simp only [h, dif_pos, Equiv.symm_apply_apply]
    · by_cases h2 : p.val < (actList F s I (slots s teb tz hl ht)).length + s.q
      · simp only [h, h2, dif_pos, dif_neg, not_false_eq_true]
        ext; simp; omega
      · simp only [h, h2, dif_neg, not_false_eq_true]
        ext; simp; omega
  right_inv x := by
    rcases x with y | k | k
    · have h := ((eA F s I teb tz hl ht).symm y).2
      simp only [h, dif_pos]
      simp
    · have := k.2
      simp only
      rw [dif_neg (by omega), dif_pos (by omega)]
      simp only [Sum.inr.injEq, Sum.inl.injEq]; ext; simp
    · have := k.2
      simp only
      rw [dif_neg (by omega), dif_neg (by omega)]
      simp only [Sum.inr.injEq]; ext; simp; omega
end
section
variable {F : Instance ℤ n} {s : BatchState n} {I : ℤ} {teb tz hl ht : Option (ActualEdge n)}
  {q2 : ℕ}
theorem bk_fields (hD : DisjointEdges (FsE s teb tz hl ht))
    (p : Fin (bkSize F s I (slots s teb tz hl ht) q2)) :
    let K := (kernelOf F s I (FsE s teb tz hl ht) q2).comap (ePop F s I teb tz hl ht q2)
    let K' := bkArr F s I (slots s teb tz hl ht) q2
    K'.kind p = K.kind p ∧ K'.marked p = K.marked p ∧ K'.r p = K.r p + 1 ∧
      (K.kind p = .active → ∃ c : ℤ, K.c p = (c : WithTop ℤ) ∧ K'.c p = ((c + 1 : ℤ) : WithTop ℤ)) := by
  intro K K'
  by_cases h : p.val < (actList F s I (slots s teb tz hl ht)).length
  · have he : ePop F s I teb tz hl ht q2 p = Sum.inl (eA F s I teb tz hl ht ⟨p.val, h⟩) := by
      simp [ePop, h]
    set y := (actList F s I (slots s teb tz hl ht)).get ⟨p.val, h⟩ with hy
    have hyv : (eA F s I teb tz hl ht ⟨p.val, h⟩).val = y := eA_val F s I teb tz hl ht _
    simp only [K, K', Kernel.comap, Function.comp_apply, he, kernelOf, bkArr, h, dif_pos]
    rw [hyv, ← hy]
    simp only [mem_W, mem_J, mem_U]
    refine ⟨trivial, trivial, trivial, ?_⟩
    intro hk
    have hW : inW F s I (slots s teb tz hl ht) y := by
      by_contra hn; simp only [hn, if_false] at hk; split_ifs at hk
    refine ⟨kcap F I (slots s teb tz hl ht) y, cap_eq hD y, ?_⟩
    simp [hW]
  · by_cases h2 : p.val < (actList F s I (slots s teb tz hl ht)).length + s.q
    · have he : ePop F s I teb tz hl ht q2 p =
          Sum.inr (Sum.inl ⟨p.val - (actList F s I (slots s teb tz hl ht)).length, by omega⟩) := by
        simp [ePop, h, h2]
      simp only [K, K', Kernel.comap, Function.comp_apply, he, kernelOf, bkArr, h, h2, dif_neg,
        not_false_eq_true, if_true]
      refine ⟨trivial, trivial, trivial, ?_⟩
      intro hk; cases hk
    · have he : ePop F s I teb tz hl ht q2 p =
          Sum.inr (Sum.inr ⟨p.val - (actList F s I (slots s teb tz hl ht)).length - s.q, by
            have := p.2; unfold bkSize at this; omega⟩) := by
        simp [ePop, h, h2]
      simp only [K, K', Kernel.comap, Function.comp_apply, he, kernelOf, bkArr, h, h2, dif_neg,
        not_false_eq_true, if_false]
      refine ⟨trivial, trivial, trivial, ?_⟩
      intro hk; cases hk
theorem kernel_iff (hD : DisjointEdges (FsE s teb tz hl ht)) :
    (∃ M, KSolution (kernelOf F s I (FsE s teb tz hl ht) q2) M) ↔
      ∃ M, KSolution (bkArr F s I (slots s teb tz hl ht) q2) M := by
  have htr : ∀ M, KSolution (bkArr F s I (slots s teb tz hl ht) q2) M ↔
      KSolution ((kernelOf F s I (FsE s teb tz hl ht) q2).comap (ePop F s I teb tz hl ht q2)) M := by
    intro M
    apply ksol_transfer
    · intro x; exact (bk_fields hD x).1
    · intro x; exact (bk_fields hD x).2.1
    · intro x y; rw [(bk_fields hD x).2.2.1, (bk_fields hD y).2.2.1]; omega
    · intro w x hw
      obtain ⟨c, hc, hc'⟩ := (bk_fields hD w).2.2.2 hw
      rw [hc, hc', (bk_fields hD x).2.2.1]
      simp only [WithTop.coe_le_coe]; omega
  constructor
  · rintro ⟨M, hM⟩
    exact ⟨_, (htr _).2 ((ksolution_comap _ (ePop F s I teb tz hl ht q2) M).1 hM)⟩
  · rintro ⟨M, hM⟩
    refine ⟨ePop F s I teb tz hl ht q2 ∘ M ∘ (ePop F s I teb tz hl ht q2).symm, ?_⟩
    rw [ksolution_comap _ (ePop F s I teb tz hl ht q2)]
    have : ((ePop F s I teb tz hl ht q2).symm ∘ (ePop F s I teb tz hl ht q2 ∘ M ∘
      (ePop F s I teb tz hl ht q2).symm) ∘ ePop F s I teb tz hl ht q2) = M := by funext x; simp
    rw [this]; exact (htr M).1 hM
end
end WSR.MG
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR.MG
open TwoMasterRoommates.Capped WSR
variable {n : ℕ}
theorem FsE_def (s : BatchState n) (teb tz hl ht : Option (ActualEdge n)) :
    inputEdges s ∪ optEdges teb ∪ optEdges tz ∪ optEdges hl ∪ optEdges ht = FsE s teb tz hl ht := rfl
theorem ep_sub_free {F : Instance ℤ n} {s : BatchState n} (e : ActualEdge n) :
    endpoints {e} ⊆ freeRegion F s ↔ freeB F s e.1 = true ∧ freeB F s e.2 = true := by
  constructor
  · intro h
    exact ⟨(mem_free _).1 (h (mem_endpoints.2 ⟨e, Finset.mem_singleton_self _, Or.inl rfl⟩)),
      (mem_free _).1 (h (mem_endpoints.2 ⟨e, Finset.mem_singleton_self _, Or.inr rfl⟩))⟩
  · rintro ⟨h1, h2⟩ x hx
    obtain ⟨e', he', hx⟩ := mem_endpoints.1 hx
    rw [Finset.mem_singleton] at he'
    rw [he'] at hx
    rcases hx with hx | hx <;> rw [hx, mem_free] <;> assumption
theorem card_aux {p : Fin n → Prop} [DecidablePred p] {q : Fin n → Prop} [DecidablePred q]
    {V : Finset (Fin n)} (h : ∀ y, q y ↔ p y ∧ y ∉ V) :
    (Finset.univ.filter q).card = (Finset.univ.filter p \ V).card := by
  congr 1; ext y; simp [h]
theorem le_foldl_max (l : List ℤ) : ∀ b : ℤ, b ≤ l.foldl max b ∧ ∀ a ∈ l, a ≤ l.foldl max b := by
  induction l with
  | nil => intro b; simp
  | cons x l ih =>
    intro b
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    obtain ⟨h1, h2⟩ := ih (max b x)
    exact ⟨le_trans (le_max_left _ _) h1, le_trans (le_max_right _ _) h1, h2⟩
theorem le_maxRank (f : Fin n → ℤ) (x : Fin n) : f x ≤ maxRank f := by
  unfold maxRank
  apply (le_foldl_max _ (-1)).2
  rw [Finset.mem_toList]
  unfold attained
  simp
theorem bk_ranks {F : Instance ℤ n} (ha : ∀ v, 0 ≤ F.a v) {s : BatchState n} {I : ℤ}
    {L : List (Option (ActualEdge n))} {q2 : ℕ} (hs1 : -1 ≤ s.i) (hs2 : s.i < I)
    (hI : I ≤ maxRank F.a) (x : Fin (bkSize F s I L q2)) :
    0 ≤ (bkArr F s I L q2).r x ∧ (bkArr F s I L q2).r x < maxRank F.a + 2 := by
  simp only [bkArr]
  split_ifs with h1 h2
  · have := ha ((actList F s I L).get ⟨x.val, h1⟩)
    have := le_maxRank F.a ((actList F s I L).get ⟨x.val, h1⟩)
    constructor <;> omega
  · constructor <;> omega
  · constructor <;> omega
theorem kopt_bk {F : Instance ℤ n} (ha : ∀ v, 0 ≤ F.a v) {s : BatchState n} {I : ℤ}
    {teb tz hl ht : Option (ActualEdge n)} {q2 : ℕ} (hD : DisjointEdges (FsE s teb tz hl ht))
    (hs1 : -1 ≤ s.i) (hs2 : s.i < I) (hI : I ≤ maxRank F.a) :
    KOptOK (bkArr F s I (slots s teb tz hl ht) q2) (maxRank F.a + 2) ↔
      ∃ M, KSolution (kernelOf F s I (FsE s teb tz hl ht) q2) M := by
  rw [kernel_iff hD, kopt_correct]
  exact bk_ranks ha hs1 hs2 hI
theorem bwd {F : Instance ℤ n} (ha : ∀ v, 0 ≤ F.a v) {s : BatchState n} {I : ℤ}
    {teb tz hl ht : Option (ActualEdge n)} {q2 : ℕ} (h : ABatchE F s I teb tz hl ht q2) :
    ABatch F s (succE s F I teb tz hl ht q2) := by
  obtain ⟨⟨hSB, hI1, hI2, hq2, hlt, hdis, hav, hnl, hnt, hs1, hs2, hs3, hs4, hcap, hprom, c1, c2,
    c3, c4, c5, c6, hcard, hinact, hJD, hLA, hq, hp1, hp2, hp3, hp4⟩, hK⟩ := h
  have hD : DisjointEdges (FsE s teb tz hl ht) := (disj_iff mem_FsE).2 ⟨hlt, hdis⟩
  refine ⟨hSB, hI1, hI2, rfl, hq2, rfl, hl, ht, ?_⟩
  simp only [succE, FsE_def]
  simp only [EdgeShape, mem_optEdges, Finset.mem_union, ep_FsE, mem_free, mem_LA, ep_out, ep_opt,
    ep_opt2, Q_eq hD, th_eq, inactive, Finset.mem_sdiff, mem_input, mem_FsE, mem_J, mem_D,
    Bool.not_eq_true, ep_sub_free]
  refine ⟨hD, hav, ?_, hs1, hs2, hs3, hs4, hcap, hprom, c1, c2, c3, c4, c5, c6, trivial, hcard,
    fun v hv => hinact v hv.1 hv.2, hJD, fun y hy => hLA y hy.1 hy.2, ?_,
    fun u hu v hv huv => hp1 u v hu hv huv, fun y hy f hf => hp2 y f hy hf,
    fun y hy f hf => hp3 y f hy.1 hy.2 hf, hp4, ?_⟩
  · rintro e (he | he)
    · exact hnl e he
    · exact hnt e he
  · refine le_of_le_of_eq hq (card_aux ?_)
    intro y
    simp only [ep_FsE, Bool.not_eq_true]
    tauto
  · exact (kopt_bk ha hD (by have := hSB.1; omega) hI1 hI2).1 hK
theorem fwd {F : Instance ℤ n} (ha : ∀ v, 0 ≤ F.a v) {s t : BatchState n}
    (ho : t.orientA = !s.orientA) (h : ABatch F s t) :
    ∃ (I : ℤ) (teb tz hl ht : Option (ActualEdge n)) (q2 : ℕ),
      t = succE s F I teb tz hl ht q2 ∧ ABatchE F s I teb tz hl ht q2 := by
  obtain ⟨hSB, hI1, hI2, hti, htq, htea, hl, ht, hb⟩ := h
  simp only [FsE_def] at hb
  have hD : DisjointEdges (FsE s t.eb t.z hl ht) := hb.1
  simp only [EdgeShape, mem_optEdges, Finset.mem_union, ep_FsE, mem_free, mem_LA, ep_out, ep_opt,
    ep_opt2, Q_eq hD, th_eq, inactive, Finset.mem_sdiff, mem_input, mem_FsE, mem_J, mem_D,
    Bool.not_eq_true, ep_sub_free] at hb
  obtain ⟨_, hav, hnin, hs1, hs2, hs3, hs4, hcap, hprom, c1, c2, c3, c4, c5, c6, hth, hcard,
    hinact, hJD, hLA, hq, hp1, hp2, hp3, hp4, hK⟩ := hb
  have hdj := (disj_iff mem_FsE).1 hD
  refine ⟨t.j, t.eb, t.z, hl, ht, t.q, ?_, ?_⟩
  · rcases t with ⟨o, i, j, q, ea, eb, z, hh⟩
    dsimp only at ho hti htea hth ⊢
    subst ho hti htea hth
    rfl
  · refine ⟨⟨hSB, hI1, hI2, htq, hdj.1, hdj.2, hav, fun e he => hnin e (Or.inl he),
      fun e he => hnin e (Or.inr he), hs1, hs2, hs3, hs4, hcap, hprom, c1, c2, c3, c4, c5, c6,
      ?_, fun v h1 h2 => hinact v ⟨h1, h2⟩, hJD, fun y h1 h2 => hLA y ⟨h1, h2⟩, ?_,
      fun u v hu hv huv => hp1 u hu v hv huv, fun y f hy hf => hp2 y hy f hf,
      fun y f h1 h2 hf => hp3 y ⟨h1, h2⟩ f hf, hp4⟩, ?_⟩
    · rw [← hth]; exact hcard
    · refine le_of_le_of_eq hq (card_aux ?_).symm
      intro y
      simp only [ep_FsE, Bool.not_eq_true]
      tauto
    · exact (kopt_bk ha hD (by have := hSB.1; omega) hI1 hI2).2 hK
theorem loc_a_nonneg {N : ℕ} {D : Instance ℤ N} (hD : DenseWF N D) (s : BatchState N) :
    ∀ v, 0 ≤ (localInstance D s).a v := by
  intro v
  unfold localInstance
  split_ifs
  · exact (hD.2.1 v).1
  · exact (hD.2.2.1 v).1
end WSR.MG
namespace WSR
open TwoMasterRoommates.Capped
theorem arc_iff_pf {N : ℕ} (D : Instance ℤ N) (hD : DenseWF N D) (s t : BatchState N) :
    BatchArc D s t ↔ ∃ (I : ℤ) (teb tz hl ht : Option (ActualEdge N)) (q2 : ℕ),
      t = succE s (localInstance D s) I teb tz hl ht q2 ∧
      ABatchE (localInstance D s) s I teb tz hl ht q2 := by
  constructor
  · rintro ⟨ho, h⟩
    exact MG.fwd (MG.loc_a_nonneg hD s) ho h
  · rintro ⟨I, teb, tz, hl, ht, q2, rfl, h⟩
    exact ⟨rfl, MG.bwd (MG.loc_a_nonneg hD s) h⟩
end WSR
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR
open Light TwoMasterRoommates.Capped
theorem arc_iff {N : ℕ} (D : Instance ℤ N) (hD : DenseWF N D) (s t : BatchState N) :
    BatchArc D s t ↔ ∃ (I : ℤ) (teb tz hl ht : Option (ActualEdge N)) (q2 : ℕ),
      t = succE s (localInstance D s) I teb tz hl ht q2 ∧
      ABatchE (localInstance D s) s I teb tz hl ht q2 := by
  exact arc_iff_pf D hD s t
theorem same_cmp_sol {R : Type} [LinearOrder R] {N : ℕ}
    (I : Instance R N) (J : Instance ℤ N) (h : SameComparisons I J) (M : Fin N → Fin N) :
    IsSolution I M ↔ IsSolution J M := by
  exact same_cmp_sol_pf I J h M
theorem odd_no_sol {R : Type} [LinearOrder R] {N : ℕ} (I : Instance R N) (h : ¬ Even N) :
    ¬ ∃ M, IsSolution I M := by
  exact odd_no_sol_pf I h
theorem zero_sol {R : Type} [LinearOrder R] (I : Instance R 0) : ∃ M, IsSolution I M := by
  exact zero_sol_pf I
section SR
variable {N : ℕ}
theorem sr_init (J : Instance ℤ N) (mo : Fin N → Fin N) : SRInv J (fun _ => true) mo J.κ := by
  exact sr_init_pf J mo
theorem sr_init_emb (J : Instance ℤ N) :
    (∃ M, IsSolution (Emb J (fun _ => true) J.κ) M) ↔ ∃ M, IsSolution J M := by
  exact sr_init_emb_pf J
theorem sr_step {J : Instance ℤ N} {al : Fin N → Bool} {mo : Fin N → Fin N}
    {cap : Fin N → WithTop ℤ} (h : SRInv J al mo cap) {x y : Fin N} (hx : al x = true)
    (hy : al y = true) (hxy : x ≠ y) (hp : PairOK J cap x y) :
    SRInv J (alStep al x y) (moStep mo x y) (capStep J cap x y) := by
  exact sr_step_pf h hx hy hxy hp
theorem sr_partner {J : Instance ℤ N} {al : Fin N → Bool} {mo : Fin N → Fin N}
    {cap : Fin N → WithTop ℤ} (h : SRInv J al mo cap) (hs : ∃ M, IsSolution (Emb J al cap) M)
    {x : Fin N} (hx : al x = true) :
    ∃ y, al y = true ∧ y ≠ x ∧ PairOK J cap x y ∧
      ∃ M, IsSolution (Emb J (alStep al x y) (capStep J cap x y)) M := by
  exact sr_partner_pf h hs hx
theorem sr_done {J : Instance ℤ N} {al : Fin N → Bool} {mo : Fin N → Fin N}
    {cap : Fin N → WithTop ℤ} (h : SRInv J al mo cap) (hs : ∃ M, IsSolution (Emb J al cap) M)
    (hall : ∀ v, al v = false) : IsSolution J mo := by
  exact sr_done_pf h hs hall
end SR
end WSR
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR
open Light TwoMasterRoommates.Capped
theorem space_le (N : ℕ) : SPACE N ≤ 2 ^ 12 * (N + 1) ^ 11 := by
  have h1 : N + 2 ≤ 2 * (N + 1) := by omega
  have h2 : N * N + 1 ≤ (N + 1) ^ 2 := by nlinarith
  have hG : GSZ N ≤ 8 * (N + 1) ^ 11 := by
    unfold GSZ EC HC
    calc 2 * (N + 2) * (N + 2) * (N + 1) * (N * N + 1) ^ 3 * ((N + 1) * (N + 1))
        ≤ 2 * (2 * (N + 1)) * (2 * (N + 1)) * (N + 1) * ((N + 1) ^ 2) ^ 3 * ((N + 1) * (N + 1)) := by
          gcongr
      _ = 8 * (N + 1) ^ 11 := by ring
  have hK : KMSZ N ≤ 800 * (N + 1) ^ 3 := by
    unfold KMSZ KM
    have : N + 4 ≤ 4 * (N + 1) := by omega
    have h5 : 3 * N + 3 + 2 ≤ 5 * (N + 1) := by omega
    calc 8 * (N + 4) * (3 * N + 3 + 2) ^ 2 ≤ 8 * (4 * (N + 1)) * (5 * (N + 1)) ^ 2 := by gcongr
      _ = 800 * (N + 1) ^ 3 := by ring
  have hp1 : (N + 1) ^ 3 ≤ (N + 1) ^ 11 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hp2 : (N + 1) ≤ (N + 1) ^ 11 := by
    calc N + 1 = (N + 1) ^ 1 := (pow_one _).symm
      _ ≤ (N + 1) ^ 11 := Nat.pow_le_pow_right (by omega) (by norm_num)
  unfold SPACE GT KMS KB BASE
  unfold KM at *
  omega
theorem word_le (N : ℕ) : (2 ^ 20 * ((SPACE N : ℤ) + 1)) ≤ ((N + 2) ^ 44 : ℤ) := by
  have h := space_le N
  have h2 : ((SPACE N : ℕ) : ℤ) ≤ 2 ^ 12 * ((N : ℤ) + 1) ^ 11 := by exact_mod_cast h
  generalize ((SPACE N : ℕ) : ℤ) = sp at h2 ⊢
  generalize hx : (N : ℤ) = x at h2 ⊢
  have h0 : (0 : ℤ) ≤ x := by omega
  have a : (2 : ℤ) ^ 33 ≤ (x + 2) ^ 33 := pow_le_pow_left₀ (by norm_num) (by omega) 33
  have b : (x + 1) ^ 11 ≤ (x + 2) ^ 11 := pow_le_pow_left₀ (by omega) (by omega) 11
  have h3 : (1 : ℤ) ≤ (x + 1) ^ 11 := one_le_pow₀ (by omega)
  have h4 : (2 : ℤ) ^ 33 * (x + 1) ^ 11 ≤ (x + 2) ^ 33 * (x + 2) ^ 11 :=
    mul_le_mul a b (pow_nonneg (by omega) _) (pow_nonneg (by omega) _)
  have h5 : (x + 2) ^ 33 * (x + 2) ^ 11 = (x + 2) ^ 44 := by rw [← pow_add]
  have h6 : (2 : ℤ) ^ 20 * (sp + 1) ≤ 2 ^ 20 * (2 ^ 12 * (x + 1) ^ 11 + (x + 1) ^ 11) := by
    have : (sp + 1) ≤ 2 ^ 12 * (x + 1) ^ 11 + (x + 1) ^ 11 := by linarith
    exact mul_le_mul_of_nonneg_left this (by norm_num)
  have h7 : (2 : ℤ) ^ 20 * (2 ^ 12 * (x + 1) ^ 11 + (x + 1) ^ 11) ≤ 2 ^ 33 * (x + 1) ^ 11 := by
    have : (0 : ℤ) ≤ (x + 1) ^ 11 := pow_nonneg (by omega) _
    generalize (x + 1) ^ 11 = y at this ⊢
    norm_num; linarith
  calc (2 : ℤ) ^ 20 * (sp + 1) ≤ 2 ^ 33 * (x + 1) ^ 11 := h6.trans h7
    _ ≤ (x + 2) ^ 44 := h5 ▸ h4
theorem top_of_main (P : Program) (hM : SpecMain P) :
    ∃ P : Light.Program, ∃ D C d c : ℕ, 0 < C ∧
      ∀ (n : ℕ) {R : Type} [LinearOrder R] (I : Instance R n)
        (J : Instance ℤ n), SameComparisons I J →
      ∃ S : ℕ, S ≤ C * (n + 1)^d ∧
        Light.Ends ⟨((n + 2)^c : ℤ), S, D⟩ P 0 entry (start J)
          (C * (n + 1)^31) (Reports I S) := by
  obtain ⟨body, hb, hspec⟩ := hM
  refine ⟨P, 8, 2 ^ 65, 11, 44, by positivity, ?_⟩
  intro n R _ I J hIJ
  refine ⟨SPACE n, ?_, ?_⟩
  · calc SPACE n ≤ 2 ^ 12 * (n + 1) ^ 11 := space_le n
      _ ≤ 2 ^ 65 * (n + 1) ^ 11 := by gcongr <;> norm_num
  · have hok : OkL ⟨((n + 2) ^ 44 : ℤ), SPACE n, 8⟩ n 1 7 :=
      ⟨by simpa using word_le n, le_rfl, by norm_num⟩
    have hrun := hspec ⟨((n + 2) ^ 44 : ℤ), SPACE n, 8⟩ n J hok
    show Ends _ P 0 (.call 0 [] 0) _ _ _
    have hc := Ends.call' (lim := ⟨((n + 2) ^ 44 : ℤ), SPACE n, 8⟩) (P := P) (d := 0)
      (σ := start J) (p := 0) (args := []) (x := 0) (body := body)
      (Q := Reports I (SPACE n)) (T := TMAIN n) (by simp) hb (by norm_num) ?_
    · refine Ends.mono hc ?_ (fun _ h => h)
      have : TMAIN n ≤ 2 ^ 64 * (n + 1) ^ 31 := by
        unfold TMAIN
        gcongr
        · omega
        · norm_num
      have h1 : 1 ≤ (n + 1) ^ 31 := Nat.one_le_pow _ _ (by omega)
      simp only [List.map_nil, List.sum_nil]
      omega
    · refine Ends.mono hrun le_rfl ?_
      intro σ hR
      have hsol : ∀ M, IsSolution I M ↔ IsSolution J M := fun M => same_cmp_sol I J hIJ M
      unfold Reports at hR ⊢
      simp only [Function.update_self]
      rcases hR with ⟨h0, hn⟩ | ⟨h0, h1, M, hM, hv⟩
      · left; exact ⟨h0, fun ⟨M, hM⟩ => hn ⟨M, (hsol M).1 hM⟩⟩
      · right; exact ⟨h0, h1, M, (hsol M).2 hM, hv⟩
end WSR
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR
open Light
def lookupB (L : List (ℕ × Stmt)) (i : ℕ) : Stmt :=
  ((L.find? (fun p => p.1 == i)).map Prod.snd).getD .skip
def buildP (L : List (ℕ × Stmt)) (K : ℕ) : Program := (List.range K).map (lookupB L)
theorem lookupB_of_mem {L : List (ℕ × Stmt)} (hnd : (L.map Prod.fst).Nodup) {p : ℕ × Stmt}
    (hp : p ∈ L) : lookupB L p.1 = p.2 := by
  induction L with
  | nil => simp at hp
  | cons q L ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    unfold lookupB
    rcases List.mem_cons.1 hp with rfl | hp'
    · simp
    · have hne : q.1 ≠ p.1 := by
        intro h; exact hnd.1 ⟨p, hp', h.symm⟩
      have := ih hnd.2 hp'
      unfold lookupB at this
      simp [List.find?_cons, hne, this]
theorem buildP_get {L : List (ℕ × Stmt)} {K : ℕ} (hnd : (L.map Prod.fst).Nodup)
    (hK : ∀ p ∈ L, p.1 < K) {p : ℕ × Stmt} (hp : p ∈ L) : (buildP L K)[p.1]? = some p.2 := by
  unfold buildP
  rw [List.getElem?_map, List.getElem?_range (hK p hp)]
  simp [lookupB_of_mem hnd hp]
theorem buildP_sub {L L' : List (ℕ × Stmt)} {K : ℕ} (hnd : (L.map Prod.fst).Nodup)
    (hK : ∀ p ∈ L, p.1 < K) (hsub : ∀ p ∈ L', p ∈ L) :
    ∀ p ∈ L', (buildP L K)[p.1]? = some p.2 :=
  fun p hp => buildP_get hnd hK (hsub p hp)
end WSR


