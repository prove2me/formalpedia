-- Prove2me | Definitions.hex_3d.hex_a7.Def_ZF209Chunk14b_g2u
-- name    : ZF209Chunk14b_g2u
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T06:54:31.287054+00:00
-- url     : https://prove2.me/theorems/3da708e3-ee3d-57bd-a1c6-f4ec01516f00
-- title:
--   ZF209Chunk14b_g2u
-- statement:
--   ZF209Chunk14b_g2u is a chunk in the ZF209 development, following the published ZF209Chunk13_g2u and ZF209Chunk14a_g2u chunks. It continues the model replay argument, importing only those published predecessor chunks.

module

public import Definitions.hex_fe.hex_cf.Def_ZF209Chunk13_g2u
public import Definitions.hex_e0.hex_47.Def_ZF209Chunk14a_g2u

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false
@[expose] public section

/-! unit: Foundation.FirstOrder.Arithmetic.Prenex (from Vendor/Foundation/FirstOrder/Arithmetic/Prenex.lean) -/


/-!
# Prenex normal form for the arithmetical hierarchy

For `𝗕𝚺 s ⪯ T`, every `ℬ[<, ℒₒᵣ].Hierarchy Γ s` formula `φ` is `T`-provably
equivalent to `φ₀.toPrenex Γ s` for some `φ₀ : ℬ[<, ℒₒᵣ].Semisentence (n + s)`.

## References

- [HP98]
-/

section

open FFL

namespace FFL.FirstOrder

namespace Arithmetic

private abbrev PrenexBase : ℕ → ArithmeticTheory
  | 0     => 𝗜𝚺₀
  | s + 1 => 𝗕𝚷 s

private lemma models_PrenexBase_of_models_CollectionOnPrenexHierarchy {V : Type*} [ORingStructure V]
    (Γ : Polarity) (s : ℕ) [h : V↓[ℒₒᵣ] ⊧* 𝗕 Γ s] : V↓[ℒₒᵣ] ⊧* PrenexBase s :=
  match s, h with
  | 0, h => models_of_ss h Set.subset_union_left
  | s + 1, h => models_CollectionOnPrenexHierarchy_of_lt (h := h) (Nat.lt_succ_self s)

end Arithmetic

namespace Bounding.Prenex

open Arithmetic

variable {Γ : Polarity} {s : ℕ} {ξ : Type*} {n : ℕ}
variable {V : Type*} [ORingStructure V] {f : ξ → V}

mutual

def ball : {Γ : Polarity} → {s n : ℕ} →
    ArithmeticSemiterm ξ n → ℬ[<, ℒₒᵣ].Prenex Γ s ξ (n + 1) → ℬ[<, ℒₒᵣ].Prenex Γ s ξ n
  | _, 0, _, u, φ => ⟨⟨_, .ball rfl (Rew.bShift_positive u) φ.matrix.bounded⟩⟩
  | 𝚺, _ + 1, _, u, φ =>
      (ball (Rew.bShift u)
        (bexs (Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 1), (Semiterm.numeral 1)]) (φ.sigmaInv.rew (Rew.subst (#0 :> #1 :> (#·.succ.succ.succ)))))).sigma
  | 𝚷, _ + 1, _, u, φ => ∼(bexs u (∼φ))
termination_by Γ s n _u _φ => (s, match Γ with | 𝚺 => 0 | 𝚷 => 1)

def bexs : {Γ : Polarity} → {s n : ℕ} →
    ArithmeticSemiterm ξ n → ℬ[<, ℒₒᵣ].Prenex Γ s ξ (n + 1) → ℬ[<, ℒₒᵣ].Prenex Γ s ξ n
  | _, 0, _, u, φ => ⟨⟨_, .bexs rfl (Rew.bShift_positive u) φ.matrix.bounded⟩⟩
  | 𝚺, _ + 1, _, u, φ =>
      (bexs (Rew.bShift u) (φ.sigmaInv.rew (Rew.subst (#1 :> #0 :> (#·.succ.succ))))).sigma
  | 𝚷, _ + 1, _, u, φ => ∼(ball u (∼φ))
termination_by Γ s n _u _φ => (s, match Γ with | 𝚺 => 0 | 𝚷 => 1)

end

local notation:64 "∀'[" u "] " φ => Prenex.ball u φ
local notation:64 "∃'[" u "] " φ => Prenex.bexs u φ

@[simp]
lemma ball_zero {u : ArithmeticSemiterm ξ n} {φ : ℬ[<, ℒₒᵣ].Prenex Γ 0 ξ (n + 1)} :
  (∀'[u] φ) = ⟨⟨_, .ball rfl (Rew.bShift_positive u) φ.matrix.bounded⟩⟩ := by
  simp [ball]

lemma ball_succ_sigma {u : ArithmeticSemiterm ξ n} {φ : ℬ[<, ℒₒᵣ].Prenex 𝚺 (s + 1) ξ (n + 1)} :
  (∀'[u] φ) =
    (∀'[Rew.bShift u]
      (∃'[(Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 1), (Semiterm.numeral 1)])] (φ.sigmaInv.rew (Rew.subst (#0 :> #1 :> (#·.succ.succ.succ)))))).sigma := by
  rw [ball]

lemma ball_succ_pi {u : ArithmeticSemiterm ξ n} {φ : ℬ[<, ℒₒᵣ].Prenex 𝚷 (s + 1) ξ (n + 1)} :
  (∀'[u] φ) = ∼(∃'[u] ∼φ) := by
  rw [ball]


@[simp]
lemma bexs_zero {u : ArithmeticSemiterm ξ n} {φ : ℬ[<, ℒₒᵣ].Prenex Γ 0 ξ (n + 1)} :
  (∃'[u] φ) = ⟨⟨_, .bexs rfl (Rew.bShift_positive u) φ.matrix.bounded⟩⟩ := by
  simp [bexs]

lemma bexs_succ_sigma {u : ArithmeticSemiterm ξ n} {φ : ℬ[<, ℒₒᵣ].Prenex 𝚺 (s + 1) ξ (n + 1)} :
  (∃'[u] φ) =
    (∃'[Rew.bShift u] (φ.sigmaInv.rew (Rew.subst (#1 :> #0 :> (#·.succ.succ))))).sigma := by
  rw [bexs]

lemma bexs_succ_pi {u : ArithmeticSemiterm ξ n} {φ : ℬ[<, ℒₒᵣ].Prenex 𝚷 (s + 1) ξ (n + 1)} :
  (∃'[u] φ) = ∼(∀'[u] ∼φ) := by
  rw [bexs]


mutual

def and : {Γ : Polarity} → {s n : ℕ} →
    ℬ[<, ℒₒᵣ].Prenex Γ s ξ n → ℬ[<, ℒₒᵣ].Prenex Γ s ξ n → ℬ[<, ℒₒᵣ].Prenex Γ s ξ n
  | _, 0, _, φ, ψ => ⟨⟨_, .and φ.matrix.bounded ψ.matrix.bounded⟩⟩
  | 𝚺, _ + 1, _, φ, ψ =>
      (and (∃'[(Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 0), (Semiterm.numeral 1)])] (φ.sigmaInv.rew (Rew.subst (#0 :> (#·.succ.succ)))))
           (∃'[(Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 0), (Semiterm.numeral 1)])] (ψ.sigmaInv.rew (Rew.subst (#0 :> (#·.succ.succ)))))).sigma
  | 𝚷, _ + 1, _, φ, ψ => ∼(or (∼φ) (∼ψ))
termination_by Γ s n φ ψ => (s, match Γ with | 𝚺 => 0 | 𝚷 => 1)

def or : {Γ : Polarity} → {s n : ℕ} →
    ℬ[<, ℒₒᵣ].Prenex Γ s ξ n → ℬ[<, ℒₒᵣ].Prenex Γ s ξ n → ℬ[<, ℒₒᵣ].Prenex Γ s ξ n
  | _, 0, _, φ, ψ => ⟨⟨_, .or φ.matrix.bounded ψ.matrix.bounded⟩⟩
  | 𝚺, _ + 1, _, φ, ψ => (or φ.sigmaInv ψ.sigmaInv).sigma
  | 𝚷, _ + 1, _, φ, ψ => ∼(and (∼φ) (∼ψ))
termination_by Γ s n φ ψ => (s, match Γ with | 𝚺 => 0 | 𝚷 => 1)

end

instance : HWedge (ℬ[<, ℒₒᵣ].Prenex Γ s ξ n) (ℬ[<, ℒₒᵣ].Prenex Γ s ξ n)
    (ℬ[<, ℒₒᵣ].Prenex Γ s ξ n) := ⟨and⟩
instance : HVee (ℬ[<, ℒₒᵣ].Prenex Γ s ξ n) (ℬ[<, ℒₒᵣ].Prenex Γ s ξ n)
    (ℬ[<, ℒₒᵣ].Prenex Γ s ξ n) := ⟨or⟩

@[simp]
lemma and_zero {φ ψ : ℬ[<, ℒₒᵣ].Prenex Γ 0 ξ n} :
    (φ ⋏ ψ) = ⟨⟨_, .and φ.matrix.bounded ψ.matrix.bounded⟩⟩ := by
  change and φ ψ = _
  simp [and]

lemma and_succ_sigma {φ ψ : ℬ[<, ℒₒᵣ].Prenex 𝚺 (s + 1) ξ n} :
  (φ ⋏ ψ) = ((∃'[(Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 0), (Semiterm.numeral 1)])] (φ.sigmaInv.rew (Rew.subst (#0 :> (#·.succ.succ))))) ⋏
    (∃'[(Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 0), (Semiterm.numeral 1)])] (ψ.sigmaInv.rew (Rew.subst (#0 :> (#·.succ.succ)))))).sigma := by
  change and φ ψ = _
  rw [and]; rfl

lemma and_succ_pi {φ ψ : ℬ[<, ℒₒᵣ].Prenex 𝚷 (s + 1) ξ n} : (φ ⋏ ψ) = ∼(∼φ ⋎ ∼ψ) := by
  change and φ ψ = _
  rw [and]; rfl


@[simp]
lemma or_zero {φ ψ : ℬ[<, ℒₒᵣ].Prenex Γ 0 ξ n} :
    (φ ⋎ ψ) = ⟨⟨_, .or φ.matrix.bounded ψ.matrix.bounded⟩⟩ := by
  change or φ ψ = _
  simp [or]

lemma or_succ_sigma {φ ψ : ℬ[<, ℒₒᵣ].Prenex 𝚺 (s + 1) ξ n} :
    (φ ⋎ ψ) = (φ.sigmaInv ⋎ ψ.sigmaInv).sigma := by
  change or φ ψ = _
  rw [or]; rfl

lemma or_succ_pi {φ ψ : ℬ[<, ℒₒᵣ].Prenex 𝚷 (s + 1) ξ n} : (φ ⋎ ψ) = ∼(∼φ ⋏ ∼ψ) := by
  change or φ ψ = _
  rw [or]; rfl

private lemma models_bexs_witness [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]
    (hb : ∀ {m : ℕ} (u : ArithmeticSemiterm ξ m) (φ : ℬ[<, ℒₒᵣ].Prenex 𝚷 s ξ (m + 1))
      (e : Fin m → V),
      Semiformula.Eval e f (∃'[u] φ).val ↔ ∃ x < u.val e f, Semiformula.Eval (x :> e) f φ.val)
    (φ : ℬ[<, ℒₒᵣ].Prenex 𝚺 (s + 1) ξ (n + 1)) (x w : V) (e : Fin n → V) :
    Semiformula.Eval (x :> w :> e) f
        (∃'[(Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 1), (Semiterm.numeral 1)])] (φ.sigmaInv.rew (Rew.subst (#0 :> #1 :> (#·.succ.succ.succ))))).val
      ↔ ∃ y ≤ w, Semiformula.Eval (y :> x :> e) f φ.sigmaInv.val := by
  simp [hb, Semiformula.eval_insert2, Arithmetic.lt_succ_iff_le, -Semiformula.eval_substs];

mutual

private theorem models_ball :
    {Γ : Polarity} → {s n : ℕ} → [V↓[ℒₒᵣ] ⊧* PrenexBase s] →
      (u : ArithmeticSemiterm ξ n) →
      (φ : ℬ[<, ℒₒᵣ].Prenex Γ s ξ (n + 1)) → (e : Fin n → V) →
    Semiformula.Eval e f (∀'[u] φ).val ↔ ∀ x < u.val e f, Semiformula.Eval (x :> e) f φ.val
  | _, 0, _, _, u, φ, e => by
    simp [ball_zero, Prenex.val, Semiformula.eval_ball];
  | 𝚺, s + 1, _, _, u, φ, e => by
    have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory (inferInstance : V↓[ℒₒᵣ] ⊧* 𝗕 𝚷 s);
    have : V↓[ℒₒᵣ] ⊧* PrenexBase s := models_PrenexBase_of_models_CollectionOnPrenexHierarchy 𝚷 s;
    have iha : ∀ {m : ℕ} (u : ArithmeticSemiterm ξ m) (φ : ℬ[<, ℒₒᵣ].Prenex 𝚷 s ξ (m + 1))
        (e : Fin m → V),
        Semiformula.Eval e f (∀'[u] φ).val ↔ ∀ x < u.val e f, Semiformula.Eval (x :> e) f φ.val :=
      fun u φ e => models_ball u φ e;
    have ihb : ∀ {m : ℕ} (u : ArithmeticSemiterm ξ m) (φ : ℬ[<, ℒₒᵣ].Prenex 𝚷 s ξ (m + 1))
        (e : Fin m → V),
        Semiformula.Eval e f (∃'[u] φ).val ↔ ∃ x < u.val e f, Semiformula.Eval (x :> e) f φ.val :=
      fun u φ e => models_bexs u φ e;
    rw [ball_succ_sigma (u := u) (φ := φ), models_sigma];
    simp only [iha (Rew.bShift u), Semiterm.val_bShift, models_bexs_witness ihb φ,
      models_sigmaInv φ];
    constructor;
    · rintro ⟨w, hw⟩ x hx;
      obtain ⟨y, -, hy⟩ := hw x hx;
      exact ⟨y, hy⟩;
    · intro h;
      exact (CollectionOnPrenexHierarchy.collection 𝚷 s
        (.of_prenexHierarchy φ.sigmaInv.val_prenexHierarchy e f) (u.val e f) h).imp
        fun b hb x hx ↦ (hb x hx).imp fun y hy ↦ ⟨le_of_lt hy.1, hy.2⟩;
  | 𝚷, s + 1, _, _, u, φ, e => by
    have ih : ∀ {m : ℕ} (u : ArithmeticSemiterm ξ m) (φ : ℬ[<, ℒₒᵣ].Prenex 𝚺 (s + 1) ξ (m + 1))
        (e : Fin m → V),
        Semiformula.Eval e f (∃'[u] φ).val ↔ ∃ x < u.val e f, Semiformula.Eval (x :> e) f φ.val :=
      fun u φ e => models_bexs u φ e;
    have hthis : Semiformula.Eval e f (∃'[u] ∼φ).val ↔
        ∃ x < u.val e f, Semiformula.Eval (x :> e) f (∼φ).val := ih u (∼φ) e;
    have hval : (∀'[u] φ).val = ∼(∃'[u] ∼φ).val := by
      rw [ball_succ_pi (u := u) (φ := φ)];
      exact val_neg (∃'[u] ∼φ);
    rw [hval];
    grind [val_neg, LogicalConnective.Prop.neg_eq];
termination_by Γ s _ _ _ _ _ => (s, match Γ with | 𝚺 => 0 | 𝚷 => 1)

private theorem models_bexs :
    {Γ : Polarity} → {s n : ℕ} → [V↓[ℒₒᵣ] ⊧* PrenexBase s] →
      (u : ArithmeticSemiterm ξ n) →
      (φ : ℬ[<, ℒₒᵣ].Prenex Γ s ξ (n + 1)) → (e : Fin n → V) →
    Semiformula.Eval e f (∃'[u] φ).val ↔ ∃ x < u.val e f, Semiformula.Eval (x :> e) f φ.val
  | _, 0, _, _, u, φ, e => by
    simp [bexs_zero, Prenex.val, Semiformula.eval_bexs];
  | 𝚺, s + 1, n, _, u, φ, e => by
    have : V↓[ℒₒᵣ] ⊧* PrenexBase s := models_PrenexBase_of_models_CollectionOnPrenexHierarchy 𝚷 s;
    have ih : ∀ {m : ℕ} (u : ArithmeticSemiterm ξ m) (φ : ℬ[<, ℒₒᵣ].Prenex 𝚷 s ξ (m + 1))
        (e : Fin m → V),
        Semiformula.Eval e f (∃'[u] φ).val ↔ ∃ x < u.val e f, Semiformula.Eval (x :> e) f φ.val :=
      fun u φ e => models_bexs u φ e;
    have hswap : ∀ x b : V,
        Semiformula.Eval (x :> b :> e) f
            (φ.sigmaInv.rew (Rew.subst (#1 :> #0 :> (#·.succ.succ)))).val ↔
          Semiformula.Eval (b :> x :> e) f φ.sigmaInv.val := by
      intro x b;
      rw [val_rew, Semiformula.eval_substs];
      congr!;
      exact Fin.funext_two (by simp) (by simp) fun i ↦ by simp;
    rw [bexs_succ_sigma (u := u) (φ := φ), models_sigma];
    simp only [ih, Semiterm.val_bShift, hswap, models_sigmaInv φ];
    grind;
  | 𝚷, s + 1, _, _, u, φ, e => by
    have ih : ∀ {m : ℕ} (u : ArithmeticSemiterm ξ m) (φ : ℬ[<, ℒₒᵣ].Prenex 𝚺 (s + 1) ξ (m + 1))
        (e : Fin m → V),
        Semiformula.Eval e f (∀'[u] φ).val ↔ ∀ x < u.val e f, Semiformula.Eval (x :> e) f φ.val :=
      fun u φ e => models_ball u φ e;
    have hthis : Semiformula.Eval e f (∀'[u] ∼φ).val ↔
        ∀ x < u.val e f, Semiformula.Eval (x :> e) f (∼φ).val := ih u (∼φ) e;
    have hval : (∃'[u] φ).val = ∼(∀'[u] ∼φ).val := by
      rw [bexs_succ_pi (u := u) (φ := φ)];
      exact val_neg (∀'[u] ∼φ);
    rw [hval];
    grind [val_neg, LogicalConnective.Prop.neg_eq];
termination_by Γ s _ _ _ _ _ => (s, match Γ with | 𝚺 => 0 | 𝚷 => 1)

end

mutual

private theorem models_and :
    {Γ : Polarity} → {s n : ℕ} → [V↓[ℒₒᵣ] ⊧* PrenexBase s] →
      (φ ψ : ℬ[<, ℒₒᵣ].Prenex Γ s ξ n) → (e : Fin n → V) →
    Semiformula.Eval e f (φ ⋏ ψ).val ↔ Semiformula.Eval e f φ.val ∧ Semiformula.Eval e f ψ.val
  | _, 0, _, _, φ, ψ, e => by
    simp [and_zero, Prenex.val];
  | 𝚺, s + 1, n, _, φ, ψ, e => by
    have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory (inferInstance : V↓[ℒₒᵣ] ⊧* 𝗕 𝚷 s);
    have : V↓[ℒₒᵣ] ⊧* PrenexBase s := models_PrenexBase_of_models_CollectionOnPrenexHierarchy 𝚷 s;
    have iha : ∀ {m : ℕ} (φ ψ : ℬ[<, ℒₒᵣ].Prenex 𝚷 s ξ m) (e : Fin m → V),
        Semiformula.Eval e f (φ ⋏ ψ).val ↔
          Semiformula.Eval e f φ.val ∧ Semiformula.Eval e f ψ.val :=
      fun φ ψ e => models_and φ ψ e;
    rw [and_succ_sigma (φ := φ) (ψ := ψ), models_sigma];
    have hbexs : ∀ (χ : ℬ[<, ℒₒᵣ].Prenex 𝚺 (s + 1) ξ n) (z : V),
        Semiformula.Eval (z :> e) f
            (∃'[(Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 0), (Semiterm.numeral 1)])] (χ.sigmaInv.rew (Rew.subst (#0 :> (#·.succ.succ))))).val ↔
          ∃ x ≤ z, Semiformula.Eval (x :> e) f χ.sigmaInv.val := by
      intro χ z;
      rw [models_bexs];
      simp [Semiformula.eval_insert1, Arithmetic.lt_succ_iff_le, -Semiformula.eval_substs];
    simp only [iha, models_sigmaInv φ, models_sigmaInv ψ, hbexs];
    constructor;
    · rintro ⟨z, ⟨x, -, hx⟩, ⟨y, -, hy⟩⟩;
      exact ⟨⟨x, hx⟩, ⟨y, hy⟩⟩;
    · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩;
      exact ⟨max x y, ⟨x, le_max_left x y, hx⟩, ⟨y, le_max_right x y, hy⟩⟩;
  | 𝚷, s + 1, _, _, φ, ψ, e => by
    have ih : ∀ {m : ℕ} (φ ψ : ℬ[<, ℒₒᵣ].Prenex 𝚺 (s + 1) ξ m) (e : Fin m → V),
        Semiformula.Eval e f (φ ⋎ ψ).val ↔
          Semiformula.Eval e f φ.val ∨ Semiformula.Eval e f ψ.val :=
      fun φ ψ e => models_or φ ψ e;
    have hthis : Semiformula.Eval e f (∼φ ⋎ ∼ψ).val ↔
        Semiformula.Eval e f (∼φ).val ∨ Semiformula.Eval e f (∼ψ).val := ih (∼φ) (∼ψ) e;
    have hval : (φ ⋏ ψ).val = ∼(∼φ ⋎ ∼ψ).val := by
      rw [and_succ_pi (φ := φ) (ψ := ψ)];
      exact val_neg (∼φ ⋎ ∼ψ);
    rw [hval];
    grind [val_neg, LogicalConnective.Prop.neg_eq];
termination_by Γ s _ _ _ _ _ => (s, match Γ with | 𝚺 => 0 | 𝚷 => 1)

private theorem models_or :
    {Γ : Polarity} → {s n : ℕ} → [V↓[ℒₒᵣ] ⊧* PrenexBase s] →
      (φ ψ : ℬ[<, ℒₒᵣ].Prenex Γ s ξ n) → (e : Fin n → V) →
    Semiformula.Eval e f (φ ⋎ ψ).val ↔ Semiformula.Eval e f φ.val ∨ Semiformula.Eval e f ψ.val
  | _, 0, _, _, φ, ψ, e => by
    simp [or_zero, Prenex.val];
  | 𝚺, s + 1, _, _, φ, ψ, e => by
    have : V↓[ℒₒᵣ] ⊧* PrenexBase s := models_PrenexBase_of_models_CollectionOnPrenexHierarchy 𝚷 s;
    have ih : ∀ {m : ℕ} (φ ψ : ℬ[<, ℒₒᵣ].Prenex 𝚷 s ξ m) (e : Fin m → V),
        Semiformula.Eval e f (φ ⋎ ψ).val ↔
          Semiformula.Eval e f φ.val ∨ Semiformula.Eval e f ψ.val :=
      fun φ ψ e => models_or φ ψ e;
    rw [or_succ_sigma (φ := φ) (ψ := ψ), models_sigma];
    simp only [ih, models_sigmaInv φ, models_sigmaInv ψ, exists_or];
  | 𝚷, s + 1, _, _, φ, ψ, e => by
    have ih : ∀ {m : ℕ} (φ ψ : ℬ[<, ℒₒᵣ].Prenex 𝚺 (s + 1) ξ m) (e : Fin m → V),
        Semiformula.Eval e f (φ ⋏ ψ).val ↔
          Semiformula.Eval e f φ.val ∧ Semiformula.Eval e f ψ.val :=
      fun φ ψ e => models_and φ ψ e;
    have hthis : Semiformula.Eval e f (∼φ ⋏ ∼ψ).val ↔
        Semiformula.Eval e f (∼φ).val ∧ Semiformula.Eval e f (∼ψ).val := ih (∼φ) (∼ψ) e;
    have hval : (φ ⋎ ψ).val = ∼(∼φ ⋏ ∼ψ).val := by
      rw [or_succ_pi (φ := φ) (ψ := ψ)];
      exact val_neg (∼φ ⋏ ∼ψ);
    rw [hval];
    grind [val_neg, LogicalConnective.Prop.neg_eq];
termination_by Γ s _ _ _ _ _ => (s, match Γ with | 𝚺 => 0 | 𝚷 => 1)

end

def exs (φ : ℬ[<, ℒₒᵣ].Prenex 𝚺 (s + 1) ξ (n + 1)) : ℬ[<, ℒₒᵣ].Prenex 𝚺 (s + 1) ξ n :=
  (∃'[(Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 0), (Semiterm.numeral 1)])] (∃'[(Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 1), (Semiterm.numeral 1)])] (φ.sigmaInv.rew (Rew.subst (#0 :> #1 :> (#·.succ.succ.succ)))))).sigma

def all (φ : ℬ[<, ℒₒᵣ].Prenex 𝚷 (s + 1) ξ (n + 1)) : ℬ[<, ℒₒᵣ].Prenex 𝚷 (s + 1) ξ n := ∼(exs (∼φ))

local prefix:64 "∃' " => Prenex.exs
local prefix:64 "∀' " => Prenex.all

private lemma models_exs [V↓[ℒₒᵣ] ⊧* 𝗕𝚷s] (φ : ℬ[<, ℒₒᵣ].Prenex 𝚺 (s + 1) ξ (n + 1))
    (e : Fin n → V) :
    Semiformula.Eval e f (∃' φ).val ↔ ∃ x, Semiformula.Eval (x :> e) f φ.val := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory (inferInstance : V↓[ℒₒᵣ] ⊧* 𝗕 𝚷 s);
  have : V↓[ℒₒᵣ] ⊧* PrenexBase s := models_PrenexBase_of_models_CollectionOnPrenexHierarchy 𝚷 s;
  rw [exs, models_sigma];
  have hβeval : ∀ z : V,
      Semiformula.Eval (z :> e) f
        (∃'[(Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 0), (Semiterm.numeral 1)])] (∃'[(Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 1), (Semiterm.numeral 1)])]
          (φ.sigmaInv.rew (Rew.subst (#0 :> #1 :> (#·.succ.succ.succ)))))).val ↔
        ∃ y ≤ z, Semiformula.Eval (y :> z :> e) f
          (∃'[(Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 1), (Semiterm.numeral 1)])] (φ.sigmaInv.rew (Rew.subst (#0 :> #1 :> (#·.succ.succ.succ))))).val := by
    intro z;
    rw [models_bexs];
    simp [Arithmetic.lt_succ_iff_le];
  simp only [hβeval, models_bexs_witness models_bexs φ, models_sigmaInv φ];
  constructor;
  · rintro ⟨z, y, -, x, -, hx⟩;
    exact ⟨y, x, hx⟩;
  · rintro ⟨y, x, hx⟩;
    exact ⟨max x y, y, le_max_right x y, x, le_max_left x y, hx⟩;

private lemma models_all [V↓[ℒₒᵣ] ⊧* 𝗕𝚷s] (φ : ℬ[<, ℒₒᵣ].Prenex 𝚷 (s + 1) ξ (n + 1))
    (e : Fin n → V) :
    Semiformula.Eval e f (∀' φ).val ↔ ∀ x, Semiformula.Eval (x :> e) f φ.val := by
  have hthis : Semiformula.Eval e f (∃' ∼φ).val ↔ ∃ x, Semiformula.Eval (x :> e) f (∼φ).val :=
    models_exs (∼φ) e;
  have hval : (∀' φ).val = ∼(∃' ∼φ).val := by
    unfold all;
    exact val_neg (∃' ∼φ);
  rw [hval];
  grind [val_neg, LogicalConnective.Prop.neg_eq];

theorem models_exists_prenex {Γ Γ' : Polarity} {s n : ℕ} {φ : ArithmeticSemiformula ξ n}
    (h : ℬ[<, ℒₒᵣ].Hierarchy Γ s φ) :
  ∃ φ' : ℬ[<, ℒₒᵣ].Prenex Γ s ξ n,
    ∀ (V : Type*) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗕 Γ' s],
      ∀ (e : Fin n → V) (f : ξ → V), Semiformula.Eval e f φ ↔ Semiformula.Eval e f φ'.val := by
  suffices h' : ∃ φ' : ℬ[<, ℒₒᵣ].Prenex Γ s ξ n,
      ∀ (V : Type _) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* PrenexBase s],
        ∀ (e : Fin n → V) (f : ξ → V), Semiformula.Eval e f φ ↔ Semiformula.Eval e f φ'.val by
    obtain ⟨φ', hφ'⟩ := h';
    use φ';
    intro V _ _ e f;
    have : V↓[ℒₒᵣ] ⊧* PrenexBase s := models_PrenexBase_of_models_CollectionOnPrenexHierarchy Γ' s;
    exact hφ' V e f;
  induction h with
  | @bounded Γ s n φ h =>
    use ofΔ₀ ⟨φ, h⟩ Γ s;
    intro V _ _ e f;
    exact (models_ofΔ₀ ⟨φ, h⟩ e).symm;
  | and _ _ ihφ ihψ =>
    obtain ⟨φ', hφ'⟩ := ihφ;
    obtain ⟨ψ', hψ'⟩ := ihψ;
    use φ' ⋏ ψ';
    intro V _ _ e f;
    grind [models_and φ' ψ' e, LogicalConnective.Prop.and_eq];
  | or _ _ ihφ ihψ =>
    obtain ⟨φ', hφ'⟩ := ihφ;
    obtain ⟨ψ', hψ'⟩ := ihψ;
    use φ' ⋎ ψ';
    intro V _ _ e f;
    grind [models_or φ' ψ' e, LogicalConnective.Prop.or_eq];
  | ball hR pos _ ih =>
    obtain rfl := Set.mem_singleton_iff.mp hR
    obtain ⟨u, rfl⟩ := Rew.positive_iff.mp pos;
    obtain ⟨φ', hφ'⟩ := ih;
    use ∀'[u] φ';
    intro V _ _ e f;
    rw [models_ball u φ' e, Semiformula.eval_ball];
    exact forall_congr' fun x => (imp_congr Iff.rfl (hφ' V (x :> e) f)).trans (by simp);
  | bexs hR pos _ ih =>
    obtain rfl := Set.mem_singleton_iff.mp hR
    obtain ⟨u, rfl⟩ := Rew.positive_iff.mp pos;
    obtain ⟨φ', hφ'⟩ := ih;
    use ∃'[u] φ';
    intro V _ _ e f;
    rw [models_bexs u φ' e, Semiformula.eval_bexs];
    exact exists_congr fun x => (and_congr Iff.rfl (hφ' V (x :> e) f)).trans (by simp);
  | @exs s n φ _ ih =>
    obtain ⟨φ', hφ'⟩ := ih;
    use ∃' φ';
    intro V _ _ e f;
    rw [models_exs φ' e, Semiformula.eval_ex];
    exact exists_congr fun x => hφ' V (x :> e) f;
  | @all s n φ _ ih =>
    obtain ⟨φ', hφ'⟩ := ih;
    use ∀' φ';
    intro V _ _ e f;
    rw [models_all φ' e, Semiformula.eval_all];
    exact forall_congr' fun x => hφ' V (x :> e) f;
  | @sigma s n φ _ ih =>
    obtain ⟨φ', hφ'⟩ := ih;
    use φ'.sigma;
    intro V _ _ e f;
    have : V↓[ℒₒᵣ] ⊧* PrenexBase s := models_PrenexBase_of_models_CollectionOnPrenexHierarchy 𝚷 s;
    rw [models_sigma φ' e, Semiformula.eval_ex];
    exact exists_congr fun x => hφ' V (x :> e) f;
  | @pi s n φ _ ih =>
    obtain ⟨φ', hφ'⟩ := ih;
    use φ'.pi;
    intro V _ _ e f;
    have : V↓[ℒₒᵣ] ⊧* PrenexBase s := models_PrenexBase_of_models_CollectionOnPrenexHierarchy 𝚷 s;
    rw [models_pi φ' e, Semiformula.eval_all];
    exact forall_congr' fun x => hφ' V (x :> e) f;
  | @dummy_sigma s n φ _ ih =>
    obtain ⟨φ', hφ'⟩ := ih;
    use (∀' φ').altUp;
    intro V _ _ e f;
    have : V↓[ℒₒᵣ] ⊧* PrenexBase (s + 1) :=
      models_PrenexBase_of_models_CollectionOnPrenexHierarchy 𝚷 (s + 1);
    exact Semiformula.eval_all.trans
      ((forall_congr' fun x => hφ' V (x :> e) f).trans
        ((models_all φ' e).symm.trans (models_altUp (∀' φ') e).symm));
  | @dummy_pi s n φ _ ih =>
    obtain ⟨φ', hφ'⟩ := ih;
    use (∃' φ').altUp;
    intro V _ _ e f;
    have : V↓[ℒₒᵣ] ⊧* PrenexBase (s + 1) :=
      models_PrenexBase_of_models_CollectionOnPrenexHierarchy 𝚷 (s + 1);
    exact Semiformula.eval_ex.trans
      ((exists_congr fun x => hφ' V (x :> e) f).trans
      ((models_exs φ' e).symm.trans (models_altUp (∃' φ') e).symm));

end Bounding.Prenex

namespace Bounding.Hierarchy

open Arithmetic

variable {Γ : Polarity} {s n : ℕ}

noncomputable def prenex {ξ : Type*} {φ : ArithmeticSemiformula ξ n}
    (h : ℬ[<, ℒₒᵣ].Hierarchy Γ s φ) : ℬ[<, ℒₒᵣ].Prenex Γ s ξ n :=
  (Prenex.models_exists_prenex.{_, 0} (Γ' := 𝚺) h).choose

lemma provable_prenex (T : ArithmeticTheory) [𝗕𝚺s ⪯ T] {φ : ArithmeticSemisentence n}
    (h : ℬ[<, ℒₒᵣ].Hierarchy Γ s φ) : T ⊢ ∀¹* (φ 🡘 h.prenex.val) := by
  have : 𝗘𝗤 ℒₒᵣ ⪯ T := eq_weakerThan_of_BSigma (s := s);
  apply provable_iff_of_models_iff.{0};
  intro V _ _ e;
  have : V↓[ℒₒᵣ] ⊧* 𝗕𝚺 s := models_of_subtheory (inferInstance : V↓[ℒₒᵣ] ⊧* T);
  exact (Prenex.models_exists_prenex (Γ' := 𝚺) h).choose_spec V e Empty.elim;

end Bounding.Hierarchy

namespace Arithmetic

section

variable {Γ : Polarity} {s : ℕ} (T : ArithmeticTheory) [𝗕𝚺s ⪯ T]
         {n : ℕ} {φ : ArithmeticSemisentence n}

theorem exists_prenex_of_hierarchy (h : ℬ[<, ℒₒᵣ].Hierarchy Γ s φ) :
  ∃ φ' : ℬ[<, ℒₒᵣ].Prenex Γ s Empty n, T ⊢ ∀¹* (φ 🡘 φ'.val) := ⟨_, h.provable_prenex T⟩

theorem exists_matrix_provable (h : ℬ[<, ℒₒᵣ].Hierarchy Γ s φ) :
  ∃ φ₀ : ℬ[<, ℒₒᵣ].Semisentence (n + s), T ⊢ ∀¹* (φ 🡘 φ₀.val.toPrenex Γ s) := by
  obtain ⟨_, hφ'⟩ := exists_prenex_of_hierarchy T h;
  exact ⟨_, by simpa [Bounding.Prenex.val] using hφ'⟩;

theorem exists_prenexHierarchy_of_hierarchy (h : ℬ[<, ℒₒᵣ].Hierarchy Γ s φ) :
  ∃ ψ : ArithmeticSemisentence n, ℬ[<, ℒₒᵣ].PrenexHierarchy Γ s ψ ∧ T ⊢ ∀¹* (φ 🡘 ψ) := by
  obtain ⟨φ', hφ'⟩ := exists_prenex_of_hierarchy T h;
  exact ⟨φ'.val, Bounding.Prenex.val_prenexHierarchy, hφ'⟩;

end

lemma PrenexDefinable.of_definable {V : Type*} [ORingStructure V] {Γ Γ' : Polarity} {s k : ℕ}
    [V↓[ℒₒᵣ] ⊧* 𝗕 Γ' s] {P : (Fin k → V) → Prop} (hP : Γᴬ_[s].Definable P) :
    PrenexDefinable Γ s P := by
  obtain ⟨φ, hφ⟩ := hP;
  obtain ⟨θ, hθ⟩ := Bounding.Prenex.models_exists_prenex (Γ' := Γ') φ.polarity_prop;
  exact ⟨θ.val, Bounding.Prenex.val_prenexHierarchy, fun v ↦ (hθ V v id).symm.trans hφ.iff⟩;

end Arithmetic

end FFL.FirstOrder
end

/-! unit: Foundation.FirstOrder.Arithmetic.Collection.Equiv (from Vendor/Foundation/FirstOrder/Arithmetic/Collection/Equiv.lean) -/


/-!
# Equivalences between the collection schemata

Collection for the definable relations of a model of `𝗕 Γ s`, the collapse `𝗕⁺ Γ s ≊ 𝗕 Γ s`, the
equivalence `𝗕𝚺 (s + 1) ≊ 𝗕𝚷 s`, and `𝗜𝚺⁺ s` from `𝗕𝚺 (s + 1)`.

## References

- [HP98]
- [Bus98]
-/

section

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Bounding FFL.FirstOrder.Arithmetic

open Bounding.HierarchySymbol

open _root_.FFL.Entailment

variable {V : Type*} [ORingStructure V] {s : ℕ} {k : ℕ}

section BroadHierarchy

/-! ### Collection for the broad hierarchy -/

lemma CollectionOnPrenexHierarchy.collection_of_definable {Γ : Polarity} [V↓[ℒₒᵣ] ⊧* 𝗕 Γ s]
    {R : V → V → Prop} (hR : Γᴬ_[s].DefinableRel R) (a : V) (h : ∀ x < a, ∃ y, R x y) :
    ∃ b, ∀ x < a, ∃ y < b, R x y :=
  CollectionOnPrenexHierarchy.collection Γ s (PrenexDefinable.of_definable (Γ' := Γ) hR) a h

instance CollectionOnPrenexHierarchy.models_CollectionOnHierarchy {Γ : Polarity}
    [V↓[ℒₒᵣ] ⊧* 𝗕 Γ s] : V↓[ℒₒᵣ] ⊧* 𝗕⁺ Γ s := by
  apply Semantics.ModelsSet.union_iff.mpr;
  and_intros;
  · exact models_of_ss (inferInstance : V↓[ℒₒᵣ] ⊧* 𝗕 Γ s) Set.subset_union_left;
  · exact CollectionScheme.models_of_collection CollectionOnPrenexHierarchy.collection_of_definable;

/-- - [Bus98, pp. 84-85] -/
theorem CollectionOnHierarchy_equiv_CollectionOnPrenexHierarchy {Γ : Polarity} {s : ℕ}
  : 𝗕⁺ Γ s ≊ 𝗕 Γ s := Equiv.antisymm ⟨
    weakerThan_of_models.{0} _ _ fun _ _ _ ↦ inferInstance,
    CollectionOnPrenexHierarchy_weakerThan_CollectionOnHierarchy Γ s
  ⟩

end BroadHierarchy

section BSigma_succ_BPi

/-! ### `𝗕𝚺 (s + 1)` and `𝗕𝚷 s` -/

private lemma definable_swap {ℌ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]}
    {Q : (Fin (k + 2) → V) → Prop}
    (hQ : ℌ.Definable Q) :
    ℌ.Definable fun u : Fin (k + 2) → V ↦
      Q (u (0 : Fin (k + 1)).succ :> u 0 :> fun i : Fin k ↦ u i.succ.succ) :=
  (hQ.retraction ((0 : Fin (k + 1)).succ :> 0 :> fun i : Fin k ↦ i.succ.succ)).of_iff fun u ↦
    Iff.of_eq <| congrArg Q <| funext fun i ↦ by
      cases i using Fin.cases with
      | zero => simp;
      | succ i => cases i using Fin.cases <;> simp;

private structure MonotoneWitness (P : (Fin k → V) → Prop)
    (Q : (Fin (k + 1) → V) → Prop) : Prop where
  monotone : ∀ e v v', v ≤ v' → Q (v :> e) → Q (v' :> e)
  iff : ∀ e, P e ↔ ∃ v, Q (v :> e)

variable [V↓[ℒₒᵣ] ⊧* 𝗕𝚷s]

private lemma exists_monotoneWitness {P : (Fin k → V) → Prop} (hP : 𝚺ᴬ_[s + 1].Definable P) :
  ∃ Q : (Fin (k + 1) → V) → Prop, 𝚷ᴬ_[s].Definable Q ∧ MonotoneWitness P Q := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory (inferInstance : V↓[ℒₒᵣ] ⊧* 𝗕 𝚷 s);
  induction k, P, hP using Definable.arithmetic_sigma_succ_induction with
  | @pi k P hP =>
    use fun w ↦ P (w ·.succ);
    and_intros;
    · exact hP.retraction Fin.succ;
    · constructor <;> simp;
  | @and k P₁ P₂ _ _ ih₁ ih₂ =>
    obtain ⟨Q₁, hQ₁, hM₁⟩ := ih₁;
    obtain ⟨Q₂, hQ₂, hM₂⟩ := ih₂;
    use fun w ↦ Q₁ w ∧ Q₂ w;
    and_intros;
    · exact .and hQ₁ hQ₂;
    · constructor;
      · intro e v v' hv h;
        exact ⟨hM₁.monotone e v v' hv h.1, hM₂.monotone e v v' hv h.2⟩;
      · intro e;
        constructor;
        · rintro ⟨h₁, h₂⟩;
          obtain ⟨v₁, hv₁⟩ := (hM₁.iff e).mp h₁;
          obtain ⟨v₂, hv₂⟩ := (hM₂.iff e).mp h₂;
          use max v₁ v₂;
          and_intros;
          · exact hM₁.monotone _ _ _ (by grind) hv₁;
          · exact hM₂.monotone _ _ _ (by grind) hv₂;
        · rintro ⟨v, h₁, h₂⟩;
          exact ⟨(hM₁.iff e).mpr ⟨v, h₁⟩, (hM₂.iff e).mpr ⟨v, h₂⟩⟩;
  | @or k P₁ P₂ _ _ ih₁ ih₂ =>
    obtain ⟨Q₁, hQ₁, hM₁⟩ := ih₁;
    obtain ⟨Q₂, hQ₂, hM₂⟩ := ih₂;
    use fun w ↦ Q₁ w ∨ Q₂ w;
    and_intros;
    · exact .or hQ₁ hQ₂;
    · constructor;
      · intro e v v' hv h;
        exact h.imp (hM₁.monotone e v v' hv) (hM₂.monotone e v v' hv);
      · intro e;
        simp only [hM₁.iff, hM₂.iff, exists_or];
  | @ball k P t _ ih =>
    obtain ⟨Q, hQ, hM⟩ := ih;
    use fun w : Fin (k + 1) → V ↦ ∀ x < t.val (w ·.succ) id, Q (w 0 :> x :> (w ·.succ));
    and_intros;
    · apply Definable.of_iff <|
        Definable.arithmetic_ball
        (P := fun (v : Fin (k + 1) → V) (x : V) ↦ Q (v 0 :> x :> (v ·.succ)))
        (definable_swap hQ) (Rew.bShift t);
      simp [Semiterm.val_bShift'];
    · constructor;
      · intro e v v' hv h x hx;
        exact hM.monotone (x :> e) v v' hv (h x hx);
      · intro e;
        constructor;
        · intro h;
          have hQe : 𝚷ᴬ_[s].DefinableRel fun x v : V ↦ Q (v :> x :> e) :=
            (Definable.retractiont (n := 2) hQ
              (#1 :> #0 :> fun i : Fin k ↦ (&(e i) : ArithmeticSemiterm V 2))).of_iff fun w ↦
              Iff.of_eq <| congrArg Q <| funext fun i ↦ by
                cases i using Fin.cases with
                | zero => simp;
                | succ i => cases i using Fin.cases <;> simp;
          obtain ⟨b, hb⟩ := CollectionOnPrenexHierarchy.collection_of_definable (Γ := 𝚷) hQe
            (t.val e id) fun x hx ↦ (hM.iff (x :> e)).mp (h x hx);
          use b;
          intro x hx;
          obtain ⟨v, hvb, hv⟩ := hb x hx;
          exact hM.monotone (x :> e) v b hvb.le hv;
        · rintro ⟨v, hv⟩ x hx;
          exact (hM.iff (x :> e)).mpr ⟨v, hv x hx⟩;
  | @bexs k P t _ ih =>
    obtain ⟨Q, hQ, hM⟩ := ih;
    use fun w : Fin (k + 1) → V ↦ ∃ x < t.val (w ·.succ) id, Q (w 0 :> x :> (w ·.succ));
    and_intros;
    · apply Definable.of_iff
        (Definable.arithmetic_bexs
          (P := fun (v : Fin (k + 1) → V) (x : V) ↦ Q (v 0 :> x :> (v ·.succ)))
          (definable_swap hQ) (Rew.bShift t));
      intro w;
      simp [Semiterm.val_bShift'];
    · constructor;
      · intro e v v' hv h;
        obtain ⟨x, hx, hxv⟩ := h;
        exact ⟨x, hx, hM.monotone (x :> e) v v' hv hxv⟩;
      · intro e;
        constructor;
        · rintro ⟨x, hx, hxe⟩;
          obtain ⟨v, hv⟩ := (hM.iff (x :> e)).mp hxe;
          exact ⟨v, x, hx, hv⟩;
        · rintro ⟨v, x, hx, hxv⟩;
          exact ⟨x, hx, (hM.iff (x :> e)).mpr ⟨v, hxv⟩⟩;
  | @exs k P _ ih =>
    obtain ⟨Q, hQ, hM⟩ := ih;
    use fun w : Fin (k + 1) → V ↦ ∃ x < w 0, Q (w 0 :> x :> (w ·.succ));
    and_intros;
    · apply Definable.of_iff
        (Definable.arithmetic_bexs
          (P := fun (v : Fin (k + 1) → V) (x : V) ↦ Q (v 0 :> x :> (v ·.succ)))
          (definable_swap hQ) #0);
      simp;
    · constructor;
      · intro e v v' hv h;
        obtain ⟨x, hx, hxv⟩ := h;
        use x;
        and_intros;
        · exact lt_of_lt_of_le hx hv;
        · exact hM.monotone (x :> e) v v' hv hxv;
      · intro e;
        constructor;
        · rintro ⟨x, hxe⟩;
          obtain ⟨v, hv⟩ := (hM.iff (x :> e)).mp hxe;
          use max (x + 1) v, x;
          and_intros;
          · exact lt_of_lt_of_le (lt_add_one x) (le_max_left _ _);
          · exact hM.monotone (x :> e) v _ (le_max_right _ _) hv;
        · rintro ⟨v, x, -, hxv⟩;
          exact ⟨x, (hM.iff (x :> e)).mpr ⟨v, hxv⟩⟩;

lemma BPi.collection_sigma_succ {R : V → V → Prop}
    (hR : 𝚺ᴬ_[s + 1].DefinableRel R) (a : V) (h : ∀ x < a, ∃ y, R x y) :
    ∃ b, ∀ x < a, ∃ y < b, R x y := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory (inferInstance : V↓[ℒₒᵣ] ⊧* 𝗕 𝚷 s);
  obtain ⟨Q, hQ, hM⟩ := exists_monotoneWitness hR;
  have hS : 𝚷ᴬ_[s].DefinableRel fun x v : V ↦ ∃ y < v, Q ![v, x, y] :=
    Definable.of_iff
    (Definable.arithmetic_bexs
      (P := fun (w : Fin 2 → V) (y : V) ↦ Q ![w 1, w 0, y])
      ((hQ.retraction ![2, 1, 0]).of_iff fun u ↦
        Iff.of_eq <| congrArg Q <| funext fun i ↦ by match i with | 0 | 1 | 2 => simp) #1)
    (by simp);
  obtain ⟨b, hb⟩ := CollectionOnPrenexHierarchy.collection_of_definable (Γ := 𝚷) hS a <| by
    intro x hx;
    obtain ⟨y, hy⟩ := h x hx;
    obtain ⟨v, hv⟩ := (hM.iff ![x, y]).mp (by simpa using hy);
    use max v (y + 1), y;
    and_intros;
    · exact lt_of_lt_of_le (lt_add_one y) (le_max_right v (y + 1));
    · exact hM.monotone ![x, y] v _ (le_max_left v (y + 1)) hv;
  use b;
  intro x hx;
  obtain ⟨v, hvb, y, hyv, hy⟩ := hb x hx;
  exact ⟨y, lt_trans hyv hvb, by simpa using (hM.iff ![x, y]).mpr ⟨v, hy⟩⟩;

instance BPi.models_BSigma_succ : V↓[ℒₒᵣ] ⊧* 𝗕𝚺 (s + 1) := by
  apply Semantics.ModelsSet.union_iff.mpr;
  and_intros;
  · exact models_of_ss (inferInstance : V↓[ℒₒᵣ] ⊧* 𝗕𝚷 s) Set.subset_union_left;
  · exact models_of_ss (CollectionScheme.models_of_collection (Γ := 𝚺) BPi.collection_sigma_succ)
      (CollectionScheme_subset (·.hierarchy));

lemma exists_pi_definableRel_iff {P : V → Prop} (hP : 𝚺ᴬ_[s + 1].DefinablePred P) :
  ∃ Q, 𝚷ᴬ_[s].DefinableRel Q ∧ ∀ x, P x ↔ ∃ w, Q x w := by
  obtain ⟨Q, hQ, hM⟩ := exists_monotoneWitness hP;
  use (fun x w ↦ Q ![w, x]);
  and_intros;
  · apply (hQ.retraction ![1, 0]).of_iff;
    intro;
    apply Iff.of_eq;
    apply congrArg Q;
    funext i;
    match i with | 0 | 1 => simp;
  · intro x;
    simpa using hM.iff ![x];

@[instance]
theorem BSigma_succ_weakerThan_BPi : 𝗕𝚺 (s + 1) ⪯ 𝗕𝚷 s :=
  weakerThan_of_models.{0} _ _ fun _ _ _ ↦ inferInstance

@[instance]
theorem BSigma_succ_equiv_BPi : 𝗕𝚺 (s + 1) ≊ 𝗕𝚷 s :=
  Equiv.antisymm ⟨inferInstance, CollectionOnPrenexHierarchy_weakerThan_BSigma_succ 𝚷 s⟩

end BSigma_succ_BPi

section ISigma_BSigma_succ

/-! ### `𝗜𝚺⁺ s` from `𝗕𝚺 (s + 1)` -/

variable {P : V → Prop} {Q R : V → V → Prop}

private lemma definablePred_lt_or_witness_below [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] (hQ : 𝚷ᴬ_[s].DefinableRel Q)
    (a b : V) : 𝚷ᴬ_[s].DefinablePred fun x ↦ a < x ∨ ∃ y < b, Q x y := by
  have h₁ : 𝚷ᴬ_[s].Definable fun v : Fin 1 → V ↦ a < v 0 :=
    .of_iff
      (Definable.retractiont (n := 1)
        (inferInstance : 𝚷ᴬ_[s].DefinableRel (LT.lt : V → V → Prop)) ![&a, #0])
      (by intro v; simp)
  have h₂ : 𝚷ᴬ_[s].Definable
      fun v : Fin 1 → V ↦ ∃ y < (&b : ArithmeticSemiterm V 1).val v id, Q (v 0) y := by
    apply Definable.arithmetic_bexs
    exact .of_iff (hQ.retraction ![1, 0]) (by intro w; simp)
  exact (h₁.or h₂).of_iff (by intro v; simp)

lemma succ_induction_of_exists_pi [V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺s] [V↓[ℒₒᵣ] ⊧* 𝗕𝚷(s + 1)]
    (hQ : 𝚷ᴬ_[s].DefinableRel Q) (hPQ : ∀ x, P x ↔ ∃ w, Q x w)
    (zero : P 0) (succ : ∀ x, P x → P (x + 1)) : ∀ x, P x := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory (inferInstance : V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺ s);
  intro a;
  have hstep : 𝚷ᴬ_[s + 1].DefinableRel fun x w ↦ (¬∃ z, Q x z) ∨ Q (x + 1) w := by
    have hex : 𝚺ᴬ_[s + 1].DefinablePred fun x ↦ ∃ z, Q x z :=
      Definable.exs <|
        .of_iff ((hQ.of_lt (s := s + 1) (Γ := 𝚺) (by simp)).retraction ![1, 0]) (by intro w; simp);
    apply Definable.or
    · exact .of_iff (hex.notSigma.retraction ![0]) (by intro v; simp)
    · exact .of_iff (Definable.retractiont (n := 2)
        (hQ.of_lt (s := s + 1) (Γ := 𝚷) (by simp)) ![(Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 0), (Semiterm.numeral 1)]), #1]) (by intro v; simp);
  obtain ⟨v, hv⟩ := CollectionOnPrenexHierarchy.collection_of_definable (Γ := 𝚷) hstep a <| by
      intro x _;
      by_cases hx : ∃ z, Q x z;
      · exact ((hPQ (x + 1)).mp (succ x ((hPQ x).mpr hx))).imp fun w hw ↦ by tauto;
      · exact ⟨0, by tauto⟩;
  obtain ⟨w₀, hw₀⟩ := (hPQ 0).mp zero;
  obtain ⟨b, hvb, hw₀b⟩ : ∃ b : V, v ≤ b ∧ w₀ < b :=
    ⟨max v (w₀ + 1), le_max_left _ _, lt_of_lt_of_le (lt_add_one w₀) (le_max_right _ _)⟩;
  have hbdd := definablePred_lt_or_witness_below hQ a b;
  have key : ∀ x, a < x ∨ ∃ y < b, Q x y := by
    apply InductionOnHierarchy.succ_induction 𝚷 s hbdd;
    · right;
      exact ⟨w₀, hw₀b, hw₀⟩;
    · rintro x (hx | ⟨y, -, hy⟩);
      · left;
        exact lt_trans hx (lt_add_one x);
      · rcases lt_or_ge x a with hxa | hxa;
        · obtain ⟨z, hzv, hz | hz⟩ := hv x hxa;
          · exact absurd ⟨y, hy⟩ hz;
          · right;
            exact ⟨z, lt_of_lt_of_le hzv hvb, hz⟩;
        · left;
          exact lt_of_le_of_lt hxa (lt_add_one x);
  obtain hy | ⟨y, -, hy⟩ := key a;
  · exact absurd hy (lt_irrefl a);
  · exact (hPQ a).mpr ⟨y, hy⟩;

lemma models_IBroadSigma_of_models_BSigma_succ [V↓[ℒₒᵣ] ⊧* 𝗕𝚺(s + 1)] : V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺ s := by
  rename_i hn;
  induction s generalizing hn with
  | zero =>
    exact models_of_ss (inferInstance : V↓[ℒₒᵣ] ⊧* 𝗕𝚺 1)
      (IBroadSigmaZero_subset_ISigmaZero.trans Set.subset_union_left);
  | succ s ih =>
    have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory hn;
    have : V↓[ℒₒᵣ] ⊧* 𝗕𝚺 (s + 1) := models_CollectionOnPrenexHierarchy_of_le (h := hn) (by omega);
    have : V↓[ℒₒᵣ] ⊧* 𝗕𝚷 s := models_CollectionOnPrenexHierarchy_of_lt (h := hn) (by omega);
    have : V↓[ℒₒᵣ] ⊧* 𝗕𝚷 (s + 1) := models_CollectionOnPrenexHierarchy_of_lt (h := hn) (by omega);
    suffices V↓[ℒₒᵣ] ⊧* InductionScheme ℒₒᵣ (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (s + 1)) by
      apply Semantics.ModelsSet.union_iff.mpr;
      simp_all;
    apply Semantics.ModelsSet.setOf_iff.mpr;
    rintro _ ⟨φ, hφ, rfl⟩;
    suffices ∀ f : ℕ → V, φ.Eval ![0] f → (∀ x, φ.Eval ![x] f → φ.Eval ![x + 1] f) →
        ∀ x, φ.Eval ![x] f by
      simpa [models_iff, Semiformula.eval_univCl, succInd, Semiformula.eval_substs,
        Matrix.constant_eq_singleton];
    intro f;
    obtain ⟨Q, hQ, hiff⟩ := exists_pi_definableRel_iff
      (Bounding.definablePred_of_hierarchy hφ f);
    exact succ_induction_of_exists_pi hQ hiff;

lemma succ_induction_of_complementary_exists_pi [V↓[ℒₒᵣ] ⊧* 𝗕𝚺(s + 1)]
    (hQ : 𝚷ᴬ_[s].DefinableRel Q) (hR : 𝚷ᴬ_[s].DefinableRel R) (hPQ : ∀ x, P x ↔ ∃ w, Q x w)
    (hPR : ∀ x, ¬P x ↔ ∃ w, R x w) (zero : P 0) (succ : ∀ x, P x → P (x + 1)) : ∀ x, P x := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory (inferInstance : V↓[ℒₒᵣ] ⊧* 𝗕𝚺(s + 1))
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺ s := models_IBroadSigma_of_models_BSigma_succ
  have : V↓[ℒₒᵣ] ⊧* 𝗕𝚷 s :=
    have : 𝗕𝚷 s ⪯ 𝗕𝚺 (s + 1) := CollectionOnPrenexHierarchy_weakerThan_BSigma_succ 𝚷 s
    models_of_subtheory (inferInstance : V↓[ℒₒᵣ] ⊧* 𝗕𝚺(s + 1))
  intro a
  by_contra ha
  have hQR : 𝚷ᴬ_[s].DefinableRel fun x y ↦ Q x y ∨ R x y := .of_iff (hQ.or hR) (by intro v; simp)
  obtain ⟨b, hb⟩ := CollectionOnPrenexHierarchy.collection_of_definable (Γ := 𝚷) hQR (a + 1) <| by
    intro x _
    by_cases hx : P x
    · exact ((hPQ x).mp hx).imp fun w hw ↦ Or.inl hw
    · exact ((hPR x).mp hx).imp fun w hw ↦ Or.inr hw
  have h : ∀ x < a + 1, P x → ∃ y < b, Q x y := by
    intro x hx hPx
    obtain ⟨y, hy, hQy | hRy⟩ := hb x hx
    · exact ⟨y, hy, hQy⟩
    · exact absurd hPx ((hPR x).mpr ⟨y, hRy⟩)
  have key : ∀ x, a < x ∨ ∃ y < b, Q x y := by
    apply InductionOnHierarchy.succ_induction 𝚷 s (definablePred_lt_or_witness_below hQ a b)
    · exact Or.inr (h 0 (lt_of_le_of_lt (by simp) (lt_add_one a)) zero)
    · rintro x (hx | ⟨y, -, hy⟩)
      · exact Or.inl (lt_trans hx (lt_add_one x))
      · rcases lt_or_ge a (x + 1) with hax | hax
        · exact Or.inl hax
        · exact Or.inr <|
            h (x + 1) (lt_of_le_of_lt hax (lt_add_one a)) (succ x ((hPQ x).mpr ⟨y, hy⟩))
  obtain hy | ⟨y, -, hy⟩ := key a
  · exact absurd hy (lt_irrefl a)
  · exact ha ((hPQ a).mpr ⟨y, hy⟩)

@[instance]
theorem IBroadSigma_weakerThan_BSigma_succ : 𝗜𝚺⁺ s ⪯ 𝗕𝚺 (s + 1) :=
  weakerThan_of_models.{0} _ _ fun _ _ _ ↦ models_IBroadSigma_of_models_BSigma_succ

end ISigma_BSigma_succ

end FFL.FirstOrder.Arithmetic
end

/-! unit: Foundation.FirstOrder.Arithmetic.LeastNumber.Basic (from Vendor/Foundation/FirstOrder/Arithmetic/LeastNumber/Basic.lean) -/


/-!
# Equivalence of the least number schemes `𝗟𝚺⁺`, `𝗟𝚷⁺` with `𝗜𝚺⁺`

## References

- [HP98, Theorem I.2.4, Lemma I.2.8, Lemma I.2.12]
-/

section
namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Bounding

open scoped FFL.FirstOrder.Arithmetic

open _root_.FFL.Entailment

section models

variable {V : Type*} [ORingStructure V]

namespace LeastNumberScheme

variable {C : ArithmeticSemiformula ℕ 1 → Prop} [V↓[ℒₒᵣ] ⊧* LeastNumberScheme C]

private lemma leastNumber_eval {φ : ArithmeticSemiformula ℕ 1} (hφ : C φ) (v : ℕ → V) :
    (∃ x, φ.Eval ![x] v) → ∃ z, φ.Eval ![z] v ∧ ∀ x < z, ¬φ.Eval ![x] v := by
  have : V↓[ℒₒᵣ] ⊧ .univCl (leastNumber φ) :=
    Theory.models (T := LeastNumberScheme C) V (by simpa using mem_LeastNumberScheme_of_mem hφ);
  revert v;
  simpa [models_iff, Semiformula.eval_univCl, leastNumber, Semiformula.eval_substs,
    Matrix.constant_eq_singleton] using this;

lemma least_number {P : V → Prop}
    (hP : ∃ e : ℕ → V, ∃ φ : ArithmeticSemiformula ℕ 1, C φ ∧ ∀ x, P x ↔ φ.Eval ![x] e)
    {x} (h : P x) : ∃ y, P y ∧ ∀ z < y, ¬P z := by
  rcases hP with ⟨e, φ, Cφ, hφ⟩;
  simpa [← hφ] using leastNumber_eval (V := V) Cφ e ⟨x, (hφ x).mp h⟩;

end LeastNumberScheme

namespace LeastNumberOnHierarchy

variable (Γ : Polarity) (s : ℕ) [V↓[ℒₒᵣ] ⊧* 𝗟⁺ Γ s]

instance : V↓[ℒₒᵣ] ⊧* LeastNumberScheme (ℬ[<, ℒₒᵣ].Hierarchy Γ s) :=
  models_of_subtheory ‹V↓[ℒₒᵣ] ⊧* 𝗟⁺ Γ s›

lemma least_number {P : V → Prop} (hP : Γᴬ_[s].DefinablePred P) {x} (h : P x) :
    ∃ y, P y ∧ ∀ z < y, ¬P z :=
  LeastNumberScheme.least_number (P := P) (C := ℬ[<, ℒₒᵣ].Hierarchy Γ s) (by
    classical
    rcases hP with ⟨φ, hp⟩;
    have : Inhabited V := Classical.inhabited_of_nonempty';
    use φ.val.enumerateFVar, (Rew.rewriteMap φ.val.idxOfFVar) ▹ φ.val;
    and_intros;
    · simp;
    · intro x;
      simp [Semiformula.eval_rewriteMap, hp.df.iff]
  ) h

lemma succ_induction {P : V → Prop} (hP : Γ.altᴬ_[s].DefinablePred P)
    (zero : P 0) (succ : ∀ x, P x → P (x + 1)) : ∀ x, P x := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory ‹V↓[ℒₒᵣ] ⊧* 𝗟⁺ Γ s›;
  have : V↓[ℒₒᵣ] ⊧* 𝗤 := models_of_subtheory this;
  by_contra! hcon;
  obtain ⟨a, ha⟩ := hcon;
  obtain ⟨y, hy, hmin⟩ := least_number Γ s (P := fun x ↦ ¬P x) (by
    apply Bounding.HierarchySymbol.Definable.not
    simpa [SigmaPiDelta.alt_coe];
  ) ha;
  push Not at hmin;
  obtain ⟨z, rfl⟩ := Arithmetic.exists_succ_of_ne_zero <|
    show y ≠ 0 by
    rintro rfl;
    contradiction;
  apply hy;
  apply succ;
  apply hmin;
  apply lt_succ_iff_le.mpr;
  apply le_rfl;

lemma models_alt : V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗⁺ Γ.alt s := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory ‹V↓[ℒₒᵣ] ⊧* 𝗟⁺ Γ s›;
  suffices V↓[ℒₒᵣ] ⊧* InductionScheme ℒₒᵣ (ℬ[<, ℒₒᵣ].Hierarchy Γ.alt s) by
    simpa [InductionOnHierarchy, Semantics.ModelsSet.union_iff] using ⟨‹_›, this⟩;
  simp only [InductionScheme];
  apply Semantics.ModelsSet.setOf_iff.mpr;
  rintro _ ⟨φ, hφ, rfl⟩;
  suffices ∀ v : ℕ → V, φ.Eval ![0] v → (∀ x, φ.Eval ![x] v → φ.Eval ![x + 1] v) →
      ∀ x, φ.Eval ![x] v by
    simpa [models_iff, Semiformula.eval_univCl, succInd, Semiformula.eval_substs,
      Matrix.constant_eq_singleton] using this;
  intro v;
  exact succ_induction Γ s (Bounding.definablePred_of_hierarchy hφ v);

end LeastNumberOnHierarchy

variable (s : ℕ)

lemma models_LeastNumberOnHierarchy_of_IBroadSigma (Γ : Polarity) (s : ℕ) [V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺s] :
    V↓[ℒₒᵣ] ⊧* 𝗟⁺ Γ s := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory ‹V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺ s›;
  suffices V↓[ℒₒᵣ] ⊧* LeastNumberScheme (ℬ[<, ℒₒᵣ].Hierarchy Γ s) by
    simpa [LeastNumberOnHierarchy, Semantics.ModelsSet.union_iff] using ⟨‹_›, this⟩;
  simp only [LeastNumberScheme];
  apply Semantics.ModelsSet.setOf_iff.mpr;
  rintro _ ⟨φ, hφ, rfl⟩;
  suffices ∀ v : ℕ → V, (∃ x, φ.Eval ![x] v) → ∃ z, φ.Eval ![z] v ∧ ∀ x < z, ¬φ.Eval ![x] v by
    simpa [models_iff, Semiformula.eval_univCl, leastNumber, Semiformula.eval_substs,
      Matrix.constant_eq_singleton] using this;
  intro v ⟨x, hx⟩;
  exact InductionOnHierarchy.least_number Γ s
    (Bounding.definablePred_of_hierarchy hφ v) hx;

instance models_LBroadSigma_of_IBroadSigma [V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺s] : V↓[ℒₒᵣ] ⊧* 𝗟𝚺⁺ s :=
  models_LeastNumberOnHierarchy_of_IBroadSigma 𝚺 s

instance models_LBroadPi_of_IBroadSigma [V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺s] : V↓[ℒₒᵣ] ⊧* 𝗟𝚷⁺ s :=
  models_LeastNumberOnHierarchy_of_IBroadSigma 𝚷 s

instance models_IBroadPi_of_LBroadSigma [V↓[ℒₒᵣ] ⊧* 𝗟𝚺⁺s] : V↓[ℒₒᵣ] ⊧* 𝗜𝚷⁺ s :=
  LeastNumberOnHierarchy.models_alt 𝚺 s

instance models_IBroadSigma_of_LBroadPi [V↓[ℒₒᵣ] ⊧* 𝗟𝚷⁺s] : V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺ s :=
  LeastNumberOnHierarchy.models_alt 𝚷 s

end models

section theorems

theorem IBroadSigma_equiv_IBroadPi (s : ℕ) : 𝗜𝚺⁺ s ≊ 𝗜𝚷⁺ s :=
  equiv_of_models.{0, 0} (fun _ _ _ ↦ inferInstance) (fun _ _ _ ↦ inferInstance)

theorem LBroadSigma_equiv_IBroadSigma (s : ℕ) : 𝗟𝚺⁺ s ≊ 𝗜𝚺⁺ s :=
  equiv_of_models.{0, 0} (fun _ _ _ ↦ inferInstance) (fun _ _ _ ↦ inferInstance)

theorem LBroadPi_equiv_IBroadSigma (s : ℕ) : 𝗟𝚷⁺ s ≊ 𝗜𝚺⁺ s :=
  equiv_of_models.{0, 0} (fun _ _ _ ↦ inferInstance) (fun _ _ _ ↦ inferInstance)

end theorems

end FFL.FirstOrder.Arithmetic
end

/-! unit: Foundation.FirstOrder.Arithmetic.Induction.Equiv (from Vendor/Foundation/FirstOrder/Arithmetic/Induction/Equiv.lean) -/


/-!
# Induction over prenex formulas and over the broad hierarchy agree

`𝗜𝗡𝗗 Γ s` and `𝗜𝗡𝗗⁺ Γ s` are the same theory, and so are the least number schemata `𝗟 Γ s` and
`𝗟⁺ Γ s`.

## References

- [HP98, Theorem I.2.4, Lemma I.2.9, Lemma I.2.11, Lemma I.2.12(2)]
-/

section

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Bounding

open scoped FFL.FirstOrder.Arithmetic

open _root_.FFL.Entailment

variable {V : Type*} [ORingStructure V] {Γ : Polarity} {s k : ℕ}
         {P : V → Prop} {Q R : V → V → Prop}

/-! ### Prenex definitions of definable relations -/

/-- - [HP98, Lemma I.2.9] -/
lemma prenexDefinableRel_of_models_IBroadSigma [V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺s]
    (hR : Γᴬ_[s].DefinableRel R) : PrenexDefinableRel Γ s R := by
  rcases s with _ | t;
  · obtain ⟨φ, hφ⟩ := hR;
    exact ⟨φ.val, Bounding.PrenexHierarchy.zero_iff.mpr
      (Bounding.Hierarchy.zero_iff (ℬ := ℬ[<, ℒₒᵣ]).mp φ.polarity_prop),
      fun v ↦ hφ.iff⟩;
  · have : V↓[ℒₒᵣ] ⊧* 𝗕𝚺 (t + 1) := IBroadSigma.models_BSigma_succ;
    exact PrenexDefinable.of_definable (Γ' := 𝚺) hR;

/-! ### Successor induction over prenex formulas -/

lemma succ_induction_forall_sigma [V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗 𝚷 (s + 1)] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺s]
    (hQ : 𝚺ᴬ_[s].DefinableRel Q) (hPQ : ∀ x, P x ↔ ∀ w, Q x w)
    (zero : P 0) (succ : ∀ x, P x → P (x + 1)) : ∀ x, P x := by
  obtain ⟨f, χ, hχ, hiff⟩ := (prenexDefinableRel_of_models_IBroadSigma (Γ := 𝚺) hQ).exists_eval_iff;
  have hP : ∀ x, P x ↔ (∀¹ (χ ⇜ ![#1, #0])).Eval ![x] f := by
    intro x;
    rw [hPQ x, Semiformula.eval_all];
    refine forall_congr' fun w ↦
      Iff.trans (show Q x w ↔ χ.Eval ![x, w] f by simpa using hiff ![x, w]) ?_;
    simp [Semiformula.eval_substs];
  exact InductionScheme.succ_induction (C := ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 (s + 1))
    ⟨f, _, (hχ.rew _).all, hP⟩ zero succ;

/-- - [HP98, Lemma I.2.12(2)] -/
private lemma neg_succ_induction [V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗 𝚷 (s + 1)] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺s]
    (hQ : 𝚺ᴬ_[s].DefinableRel Q) (hPQ : ∀ x, P x ↔ ∀ w, Q x w)
    (nzero : ¬P 0) (nsucc : ∀ x, ¬P x → ¬P (x + 1)) : ∀ x, ¬P x := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ :=
    models_of_ss (U := 𝗜𝗡𝗗 𝚷 (s + 1)) inferInstance Set.subset_union_left;
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀ := models_ISigmaZero_of_models_InductionOnPrenexHierarchy V 𝚷 (s + 1);
  have : 𝚺ᴬ_[s].DefinableRel Q := hQ;
  by_contra A;
  obtain ⟨a, ha⟩ : ∃ x, P x := by simpa using A;
  have key : ∀ x, x ≤ a → P (a - x) := by
    refine succ_induction_forall_sigma (s := s) (P := fun x ↦ x ≤ a → P (a - x))
      (Q := fun x w ↦ x ≤ a → Q (a - x) w) ?_ ?_ ?_ ?_;
    · apply Bounding.HierarchySymbol.Definable.imp
      · apply Bounding.HierarchySymbol.Definable.arithmetic_bounded_comp₂
          (by aesop (config := { terminal := true }) (rule_sets := [Definability])) (by aesop (config := { terminal := true }) (rule_sets := [Definability]))
      · apply Bounding.HierarchySymbol.Definable.arithmetic_bounded_comp₂
          (by aesop (config := { terminal := true }) (rule_sets := [Definability])) (by aesop (config := { terminal := true }) (rule_sets := [Definability]))
    · intro x
      rw [imp_congr_right fun _ ↦ hPQ (a - x)];
      exact imp_forall_iff;
    · intro _; simpa using ha;
    · intro x ih hx;
      have h : P (a - x) := ih (le_of_add_le_left hx);
      refine (not_imp_not.mp <| nsucc (a - (x + 1))) ?_;
      rw [← Arithmetic.sub_sub, sub_add_self_of_le];
      · exact h;
      · exact le_tsub_of_add_le_left hx;
  exact nzero (by simpa using key a le_rfl);

lemma succ_induction_exists_pi (Γ : Polarity) [V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗 Γ (s + 1)] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺s]
    (hQ : 𝚷ᴬ_[s].DefinableRel Q) (hPQ : ∀ x, P x ↔ ∃ w, Q x w)
    (zero : P 0) (succ : ∀ x, P x → P (x + 1)) : ∀ x, P x := by
  rcases Γ with _ | _;
  · obtain ⟨f, χ, hχ, hiff⟩ :=
      (prenexDefinableRel_of_models_IBroadSigma (Γ := 𝚷) hQ).exists_eval_iff;
    have hP : ∀ x, P x ↔ (∃¹ (χ ⇜ ![#1, #0])).Eval ![x] f := by
      intro x;
      rw [hPQ x, Semiformula.eval_ex];
      refine exists_congr fun w ↦
        Iff.trans (show Q x w ↔ χ.Eval ![x, w] f by simpa using hiff ![x, w]) ?_;
      simp [Semiformula.eval_substs];
    exact InductionScheme.succ_induction (C := ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 (s + 1))
      ⟨f, _, (hχ.rew _).exs, hP⟩ zero succ;
  · have h := neg_succ_induction (P := fun x ↦ ¬P x) (Q := fun x w ↦ ¬Q x w)
      (Bounding.HierarchySymbol.Definable.not (Γ := 𝚺) hQ) (fun x ↦ by simp [hPQ x])
      (by simpa using zero) (fun x hx ↦ by simpa using succ x (by simpa using hx));
    intro x;
    simpa using h x;

/-! ### Collection from induction over prenex formulas -/

/-- - [HP98, Lemma I.2.11] -/
lemma exists_bound_of_definable_pi (Γ : Polarity) [V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗 Γ (s + 1)] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺s]
    (hR : 𝚷ᴬ_[s].DefinableRel R) (a : V)
    (h : ∀ x < a, ∃ u, R x u) : ∃ w, ∀ x < a, ∃ u ≤ w, R x u := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ :=
    models_of_ss (U := 𝗜𝗡𝗗 Γ (s + 1)) inferInstance Set.subset_union_left;
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀ := models_ISigmaZero_of_models_InductionOnPrenexHierarchy V Γ (s + 1);
  have hbdd : 𝚷ᴬ_[s].DefinableRel fun y w ↦ ∀ x < y, x < a → ∃ u ≤ w, R x u := by
    have h₁ : 𝚷ᴬ_[s].Definable fun w : Fin 4 → V ↦ R (w 1) (w 0) := hR.retraction ![1, 0];
    have h₂ : 𝚷ᴬ_[s].Definable fun w : Fin 3 → V ↦ ∃ u ≤ w 2, R (w 0) u :=
      (Bounding.HierarchySymbol.Definable.arithmetic_bexs' (P := fun v u ↦ R (v 0) u) h₁
        (#2 : ArithmeticSemiterm V 3)).of_iff (by intro w; simp);
    have hlt : 𝚺ᴬ_[s].Definable fun w : Fin 3 → V ↦ w 0 < a :=
      Bounding.HierarchySymbol.Definable.of_iff
        (Bounding.HierarchySymbol.Definable.retractiont (n := 3)
          (inferInstance : 𝚺ᴬ_[s].DefinableRel (LT.lt : V → V → Prop)) ![#0, &a])
        (by intro w; simp);
    have h₃ : 𝚷ᴬ_[s].Definable fun w : Fin 3 → V ↦ w 0 < a → ∃ u ≤ w 2, R (w 0) u :=
      Bounding.HierarchySymbol.Definable.imp hlt h₂
    exact (Bounding.HierarchySymbol.Definable.arithmetic_ball
      (P := fun v x ↦ x < a → ∃ u ≤ v 1, R x u) h₃
      (#0 : ArithmeticSemiterm V 2)).of_iff (by intro v; simp);
  have key : ∀ y : V, ∃ w, ∀ x < y, x < a → ∃ u ≤ w, R x u := by
    refine succ_induction_exists_pi Γ hbdd (fun _ ↦ Iff.rfl) ⟨0, by simp⟩ ?_;
    rintro y ⟨w, hw⟩;
    rcases lt_or_ge y a with hya | hya;
    · obtain ⟨u₀, hu₀⟩ := h y hya;
      refine ⟨max w u₀, ?_⟩;
      intro x hx _;
      rcases le_iff_lt_or_eq.mp (Arithmetic.lt_succ_iff_le.mp hx) with hx | rfl;
      · obtain ⟨u, hu, hu'⟩ := hw x hx (lt_trans hx hya);
        exact ⟨u, le_trans hu (le_max_left w u₀), hu'⟩;
      · exact ⟨u₀, le_max_right w u₀, hu₀⟩;
    · refine ⟨w, ?_⟩;
      intro x hx hxa;
      rcases le_iff_lt_or_eq.mp (Arithmetic.lt_succ_iff_le.mp hx) with hx | rfl;
      · exact hw x hx hxa;
      · exact absurd hxa (not_lt.mpr hya);
  obtain ⟨w, hw⟩ := key (a + 1);
  exact ⟨w, fun x hx ↦ hw x (lt_trans hx (lt_add_one a)) hx⟩;

/-- - [HP98, Lemma I.2.11] -/
lemma models_BPi_of_models_InductionOnPrenexHierarchy (Γ : Polarity) [V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗 Γ (s + 1)]
    [V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺s] : V↓[ℒₒᵣ] ⊧* 𝗕𝚷 s := by
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀ := models_ISigmaZero_of_models_InductionOnPrenexHierarchy V Γ (s + 1);
  apply Semantics.ModelsSet.union_iff.mpr;
  and_intros;
  · assumption;
  · refine models_of_ss (CollectionScheme.models_of_collection (Γ := 𝚷) ?_)
      (CollectionScheme_subset (·.hierarchy));
    intro R hR a h;
    obtain ⟨w, hw⟩ := exists_bound_of_definable_pi Γ hR a h;
    exact ⟨w + 1, fun x hx ↦ (hw x hx).imp fun u hu ↦
      ⟨Arithmetic.lt_succ_iff_le.mpr hu.1, hu.2⟩⟩;

/-! ### The two induction schemes agree -/

/-- - [HP98, Theorem I.2.4] -/
private lemma models_IBroadSigma_succ_of_models_InductionOnPrenexHierarchy (Γ : Polarity)
    [V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗 Γ (s + 1)] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺s] : V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺ (s + 1) := by
  have hPA : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ :=
    models_of_ss (U := 𝗜𝗡𝗗 Γ (s + 1)) inferInstance Set.subset_union_left;
  have : V↓[ℒₒᵣ] ⊧* 𝗕𝚷 s := models_BPi_of_models_InductionOnPrenexHierarchy Γ;
  suffices V↓[ℒₒᵣ] ⊧* InductionScheme ℒₒᵣ (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (s + 1)) by
    simpa [InductionOnHierarchy, Semantics.ModelsSet.union_iff] using ⟨hPA, this⟩;
  simp only [InductionScheme];
  apply Semantics.ModelsSet.setOf_iff.mpr;
  rintro _ ⟨φ, hφ, rfl⟩;
  suffices ∀ f : ℕ → V, φ.Eval ![0] f → (∀ x, φ.Eval ![x] f → φ.Eval ![x + 1] f) →
      ∀ x, φ.Eval ![x] f by
    simpa [models_iff, Semiformula.eval_univCl, succInd, Semiformula.eval_substs,
      Matrix.constant_eq_singleton] using this;
  intro f;
  obtain ⟨Q, hQ, hiff⟩ := exists_pi_definableRel_iff
    (Bounding.definablePred_of_hierarchy hφ f);
  exact succ_induction_exists_pi Γ hQ hiff;

private lemma models_IBroadSigma_of_models_InductionOnPrenexHierarchy_sigma :
    ∀ (s : ℕ) (V : Type*) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗 𝚺 s], V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺s := by
  intro s;
  induction s with
  | zero => intro V _ _; exact models_of_ss inferInstance IBroadSigmaZero_subset_ISigmaZero;
  | succ t ih =>
    intro V _ _;
    have : V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗 𝚺 t := models_InductionOnPrenexHierarchy_of_le (s' := t + 1) (by omega);
    have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺t := ih V;
    exact models_IBroadSigma_succ_of_models_InductionOnPrenexHierarchy 𝚺;

/-- - [HP98, Theorem I.2.4] -/
lemma models_IBroadSigma_of_models_InductionOnPrenexHierarchy (Γ : Polarity) (s : ℕ) (V : Type*)
    [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗 Γ s] : V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺s := by
  rcases s with _ | t;
  · exact models_of_ss inferInstance
      (InductionOnPrenexHierarchy_zero_eq_InductionOnHierarchy_zero Γ 𝚺).ge;
  · have : V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗 𝚺 t :=
      models_InductionOnPrenexHierarchy_of_lt (Γ' := Γ) (s' := t + 1) (by omega);
    have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺t := models_IBroadSigma_of_models_InductionOnPrenexHierarchy_sigma t V;
    exact models_IBroadSigma_succ_of_models_InductionOnPrenexHierarchy Γ;

instance models_IBroadSigma_of_models_ISigma [V↓[ℒₒᵣ] ⊧* 𝗜𝚺s] : V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺s :=
  models_IBroadSigma_of_models_InductionOnPrenexHierarchy 𝚺 s V

instance models_ISigma_of_models_IBroadSigma [V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺s] : V↓[ℒₒᵣ] ⊧* 𝗜𝚺 s :=
  mod_ISigma_of_IBroadSigma

instance models_InductionOnHierarchy_of_models_InductionOnPrenexHierarchy
    [V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗 Γ s] : V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗⁺ Γ s :=
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺s := models_IBroadSigma_of_models_InductionOnPrenexHierarchy Γ s V
  inferInstance

/-- - [HP98, Theorem I.2.4] -/
@[instance]
theorem InductionOnHierarchy_weakerThan_InductionOnPrenexHierarchy (Γ : Polarity) (s : ℕ) :
    𝗜𝗡𝗗⁺ Γ s ⪯ 𝗜𝗡𝗗 Γ s :=
  weakerThan_of_models.{0} _ _ fun _ _ _ ↦ inferInstance

/-- - [HP98, Theorem I.2.4] -/
theorem InductionOnPrenexHierarchy_equiv_InductionOnHierarchy (Γ : Polarity) (s : ℕ) :
    𝗜𝗡𝗗 Γ s ≊ 𝗜𝗡𝗗⁺ Γ s :=
  Equiv.antisymm
    ⟨inferInstance, InductionOnHierarchy_weakerThan_InductionOnPrenexHierarchy Γ s⟩

theorem ISigma_equiv_IBroadSigma (s : ℕ) : 𝗜𝚺 s ≊ 𝗜𝚺⁺ s :=
  InductionOnPrenexHierarchy_equiv_InductionOnHierarchy 𝚺 s

theorem IPi_equiv_IBroadPi (s : ℕ) : 𝗜𝚷 s ≊ 𝗜𝚷⁺ s :=
  InductionOnPrenexHierarchy_equiv_InductionOnHierarchy 𝚷 s

theorem ISigma_equiv_IPi (s : ℕ) : 𝗜𝚺 s ≊ 𝗜𝚷 s :=
  ((ISigma_equiv_IBroadSigma s).trans (IBroadSigma_equiv_IBroadPi s)).trans
    (IPi_equiv_IBroadPi s).symm

instance models_InductionOnPrenexHierarchy_of_models_ISigma [V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗 𝚺 s] :
    V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗 Γ s :=
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺s := models_IBroadSigma_of_models_InductionOnPrenexHierarchy 𝚺 s V
  models_of_ss (inferInstance : V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗⁺ Γ s)
    InductionOnPrenexHierarchy_subset_InductionOnHierarchy

instance models_InductionOnPrenexHierarchy_of_models_IPi [V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗 𝚷 s] :
    V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗 Γ s :=
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺s := models_IBroadSigma_of_models_InductionOnPrenexHierarchy 𝚷 s V
  models_of_ss (inferInstance : V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗⁺ Γ s)
    InductionOnPrenexHierarchy_subset_InductionOnHierarchy

/-! ### Collection below the prenex induction schemata -/

@[instance]
theorem BSigma_weakerThan_ISigma : 𝗕𝚺 (s + 1) ⪯ 𝗜𝚺 (s + 1) :=
  WeakerThan.trans BSigma_weakerThan_IBroadSigma
    (InductionOnHierarchy_weakerThan_InductionOnPrenexHierarchy 𝚺 (s + 1))

@[instance]
theorem BSigma_weakerThan_ISigma_succ : 𝗕𝚺 s ⪯ 𝗜𝚺 (s + 1) :=
  WeakerThan.trans (CollectionOnPrenexHierarchy_weakerThan_of_le (Nat.le_succ s))
    BSigma_weakerThan_ISigma

@[instance]
theorem ISigma_weakerThan_BSigma_succ : 𝗜𝚺 s ⪯ 𝗕𝚺 (s + 1) :=
  WeakerThan.trans (InductionOnPrenexHierarchy_weakerThan_InductionOnHierarchy 𝚺 s)
    IBroadSigma_weakerThan_BSigma_succ

/-! ### The least number schemata over prenex formulas -/

section leastNumber

lemma LeastNumberOnPrenexHierarchy.succ_induction (Γ : Polarity) (s : ℕ) [V↓[ℒₒᵣ] ⊧* 𝗟 Γ s]
    {φ : ArithmeticSemiformula ℕ 1} (hφ : ℬ[<, ℒₒᵣ].PrenexHierarchy Γ.alt s φ) (f : ℕ → V)
    (zero : φ.Eval ![0] f) (succ : ∀ x, φ.Eval ![x] f → φ.Eval ![x + 1] f) :
    ∀ x, φ.Eval ![x] f := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_ss (U := 𝗟 Γ s) inferInstance Set.subset_union_left;
  have : V↓[ℒₒᵣ] ⊧* LeastNumberScheme (ℬ[<, ℒₒᵣ].PrenexHierarchy Γ s) :=
    models_of_ss (U := 𝗟 Γ s) inferInstance Set.subset_union_right;
  by_contra! hcon;
  obtain ⟨a, ha⟩ := hcon;
  obtain ⟨y, hy, hmin⟩ := LeastNumberScheme.least_number
    (C := ℬ[<, ℒₒᵣ].PrenexHierarchy Γ s) (P := fun x ↦ ¬φ.Eval ![x] f)
    ⟨f, ∼φ, by simpa using hφ, by simp⟩ ha;
  obtain ⟨z, rfl⟩ := Arithmetic.exists_succ_of_ne_zero <| show y ≠ 0 by rintro rfl; exact hy zero;
  exact hy (succ z (by simpa using hmin z (by simp)));

lemma models_InductionOnPrenexHierarchy_of_models_LeastNumberOnPrenexHierarchy (Γ : Polarity)
    (s : ℕ) [V↓[ℒₒᵣ] ⊧* 𝗟 Γ s] : V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗 Γ.alt s := by
  have hPA : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_ss (U := 𝗟 Γ s) inferInstance Set.subset_union_left;
  suffices V↓[ℒₒᵣ] ⊧* InductionScheme ℒₒᵣ (ℬ[<, ℒₒᵣ].PrenexHierarchy Γ.alt s) by
    simpa [InductionOnPrenexHierarchy, Semantics.ModelsSet.union_iff] using ⟨hPA, this⟩;
  simp only [InductionScheme];
  apply Semantics.ModelsSet.setOf_iff.mpr;
  rintro _ ⟨φ, hφ, rfl⟩;
  suffices ∀ f : ℕ → V, φ.Eval ![0] f → (∀ x, φ.Eval ![x] f → φ.Eval ![x + 1] f) →
      ∀ x, φ.Eval ![x] f by
    simpa [models_iff, Semiformula.eval_univCl, succInd, Semiformula.eval_substs,
      Matrix.constant_eq_singleton] using this;
  intro f;
  exact LeastNumberOnPrenexHierarchy.succ_induction Γ s hφ f;

lemma models_LeastNumberOnPrenexHierarchy_of_models_ISigma (V : Type*) [ORingStructure V]
    (Γ : Polarity) (s : ℕ) [V↓[ℒₒᵣ] ⊧* 𝗜𝚺s] : V↓[ℒₒᵣ] ⊧* 𝗟 Γ s :=
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺s := models_IBroadSigma_of_models_InductionOnPrenexHierarchy 𝚺 s V
  models_of_ss (models_LeastNumberOnHierarchy_of_IBroadSigma Γ s)
    (Set.union_subset_union_right _ (LeastNumberScheme_subset (·.hierarchy)))

/-- - [HP98, Theorem I.2.4] -/
theorem LSigma_equiv_ISigma (s : ℕ) : 𝗟𝚺 s ≊ 𝗜𝚺 s :=
  Equiv.antisymm
    ⟨weakerThan_of_models.{0} _ _ fun V _ _ ↦
        models_LeastNumberOnPrenexHierarchy_of_models_ISigma V 𝚺 s,
      weakerThan_of_models.{0} _ _ fun V _ _ ↦
        have : V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗 𝚷 s :=
          models_InductionOnPrenexHierarchy_of_models_LeastNumberOnPrenexHierarchy 𝚺 s
        have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺s := models_IBroadSigma_of_models_InductionOnPrenexHierarchy 𝚷 s V
        mod_ISigma_of_IBroadSigma⟩

theorem LPi_equiv_ISigma (s : ℕ) : 𝗟𝚷 s ≊ 𝗜𝚺 s :=
  Equiv.antisymm
    ⟨weakerThan_of_models.{0} _ _ fun V _ _ ↦
        models_LeastNumberOnPrenexHierarchy_of_models_ISigma V 𝚷 s,
      weakerThan_of_models.{0} _ _ fun _ _ _ ↦
        models_InductionOnPrenexHierarchy_of_models_LeastNumberOnPrenexHierarchy 𝚷 s⟩

theorem LSigma_equiv_LBroadSigma (s : ℕ) : 𝗟𝚺 s ≊ 𝗟𝚺⁺ s :=
  ((LSigma_equiv_ISigma s).trans (ISigma_equiv_IBroadSigma s)).trans
    (LBroadSigma_equiv_IBroadSigma s).symm

theorem LPi_equiv_LBroadPi (s : ℕ) : 𝗟𝚷 s ≊ 𝗟𝚷⁺ s :=
  ((LPi_equiv_ISigma s).trans (ISigma_equiv_IBroadSigma s)).trans
    (LBroadPi_equiv_IBroadSigma s).symm

end leastNumber

end FFL.FirstOrder.Arithmetic
end

/-! unit: Foundation.FirstOrder.Arithmetic.IOpen.Basic (from Vendor/Foundation/FirstOrder/Arithmetic/IOpen/Basic.lean) -/


section
set_option autoImplicit true
/-!
# Basic properties of theory $\mathsf{IOpen}$

-/

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Bounding FFL.FirstOrder.Arithmetic

variable {V : Type*} [ORingStructure V]

section IOpen

variable [V↓[ℒₒᵣ] ⊧* 𝗜𝗢𝗽𝗲𝗻]

instance : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ :=
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝗢𝗽𝗲𝗻 := inferInstance
  models_of_subtheory this

instance : V↓[ℒₒᵣ] ⊧* InductionScheme ℒₒᵣ Semiformula.Open :=
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝗢𝗽𝗲𝗻 := inferInstance
  models_of_subtheory this

@[elab_as_elim]
lemma succ_induction {P : V → Prop}
    (hP : ∃ φ : ArithmeticSemiformula V 1, φ.Open ∧ ∀ x, P x ↔ φ.Eval ![x] id)
    (zero : P 0) (succ : ∀ x, P x → P (x + 1)) : ∀ x, P x :=
  InductionScheme.succ_induction (C := Semiformula.Open) (by
    rcases hP with ⟨φ, hp, hhp⟩
    have : Inhabited V := Classical.inhabited_of_nonempty'
    refine ⟨φ.enumerateFVar, Rew.rewriteMap φ.idxOfFVar ▹ φ, by simp [hp], ?_⟩
    intro x
    simp only [hhp, Nat.succ_eq_add_one, Nat.reduceAdd, Semiformula.eval_rewriteMap]
    exact Semiformula.eval_iff_of_funEqOn φ (by
      intro z hz
      simp [Semiformula.enumerateFVar_idxOfFVar (Semiformula.mem_fvarList_iff_fvar?.mpr hz)]))
    zero succ

lemma least_number {P : V → Prop}
    (hP : ∃ φ : ArithmeticSemiformula V 1, φ.Open ∧ ∀ x, P x ↔ φ.Eval ![x] id)
    (zero : P 0) {a} (counterex : ¬P a) : ∃ x, P x ∧ ¬P (x + 1) := by
  by_contra A
  have : ∀ x, P x := by
    intro x; induction x using succ_induction
    · exact hP
    case zero => exact zero
    case succ n ih =>
      have : ∀ (x : V), P x → P (x + 1) := by simpa using A
      exact this n ih
  have : P a := this a
  contradiction

/-! ### Division -/

section div

lemma div_exists_unique_pos (a : V) {b} (pos : 0 < b) : ∃! u, b * u ≤ a ∧ a < b * (u + 1) := by
  have : ∃ u, b * u ≤ a ∧ a < b * (u + 1) := by
    have : a < b * (a + 1) → ∃ u, b * u ≤ a ∧ a < b * (u + 1) := by
      simpa using least_number (P := fun u ↦ b * u ≤ a)
        ⟨(Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LE.le ![(Semiterm.Operator.Mul.mul.operator ![(Semiterm.fvar b), (Semiterm.bvar 0)]), (Semiterm.fvar a)]), by simp, by intro x; simp⟩
    have hx : a < b * (a + 1) := by
      have : a + 0 < b * a + b :=
        add_lt_add_of_le_of_lt (le_mul_self_of_pos_left pos) pos
      simpa [mul_add] using this
    exact this hx
  rcases this with ⟨u, hu⟩
  exact ExistsUnique.intro u hu (by
    intro u' hu'
    by_contra ne
    wlog lt : u < u'
    · exact this a pos u' hu' u hu (Ne.symm ne) (Ne.lt_of_le ne <| by simpa using lt)
    have : a < a := by calc
      a < b * (u + 1) := hu.2
      _ ≤ b * u'      := (mul_le_mul_iff_right₀ pos).mpr (lt_iff_succ_le.mp lt)
      _ ≤ a           := hu'.1
    exact LT.lt.false this)

lemma div_exists_unique (a b : V) :
    ∃! u, (0 < b → b * u ≤ a ∧ a < b * (u + 1)) ∧ (b = 0 → u = 0) := by
  have : 0 ≤ b := by exact Arithmetic.zero_le b
  rcases this with (rfl | pos) <;> simp [*]
  · simpa [pos_iff_ne_zero.mp pos] using div_exists_unique_pos a pos

noncomputable scoped instance : Div V := ⟨fun a b ↦ Classical.choose! (div_exists_unique a b)⟩

lemma mul_div_le_pos (a : V) (h : 0 < b) : b * (a / b) ≤ a :=
  ((Classical.choose!_spec (div_exists_unique a b)).1 h).1

lemma lt_mul_div_succ (a : V) (h : 0 < b) : a < b * (a / b + 1) :=
  ((Classical.choose!_spec (div_exists_unique a b)).1 h).2

lemma eq_mul_div_add_of_pos (a : V) {b} (hb : 0 < b) : ∃ r < b, a = b * (a / b) + r := by
  let r := a - b * (a / b)
  have e : a = b * (a / b) + r := by simp [r, add_tsub_self_of_le (mul_div_le_pos a hb)]
  exact ⟨r, by
    by_contra A
    have hyv : b ≤ r := by simpa using A
    have : a < a := by calc
          a < b * (a / b + 1) := lt_mul_div_succ a hb
          _ ≤ b * (a / b) + r := by simpa [mul_add] using hyv
          _ = a               := e.symm
    simp at this, e⟩

@[simp] lemma div_spec_zero (a : V) : a / 0 = 0 :=
  (Classical.choose!_spec (div_exists_unique a 0)).2 (by simp)

lemma div_graph {a b c : V} :
    c = a / b ↔ ((0 < b → b * c ≤ a ∧ a < b * (c + 1)) ∧ (b = 0 → c = 0)) :=
  Classical.choose!_eq_iff_right _

def _root_.FFL.FirstOrder.Arithmetic.divDef : 𝚺ᴬ₀.Semisentence 3 :=
  .mkSigma (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HArrow.hArrow _ _ _ Arrow.instHArrow (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(Semiterm.numeral 0), (Semiterm.bvar 2)]) (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LE.le ![(Semiterm.Operator.Mul.mul.operator ![(Semiterm.bvar 2), (Semiterm.bvar 0)]), (Semiterm.bvar 1)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(Semiterm.bvar 1), (Semiterm.Operator.Mul.mul.operator ![(Semiterm.bvar 2), (Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 0), (Semiterm.numeral 1)])])]))) (@HArrow.hArrow _ _ _ Arrow.instHArrow (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 2), (Semiterm.numeral 0)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.numeral 0)])))

instance div_defined : 𝚺ᴬ₀-Function₂[V] HDiv.hDiv via divDef := .mk fun v ↦ by
  simp [div_graph, divDef]

lemma div_spec_of_pos' (a : V) (h : 0 < b) : ∃ v < b, a = (a / b) * b + v := by
  simpa [mul_comm] using eq_mul_div_add_of_pos a h

lemma div_eq_of {b : V} (hb : b * c ≤ a) (ha : a < b * (c + 1)) : a / b = c := by
  have pos : 0 < b := pos_of_mul_pos_left (pos_of_gt ha) (by simp)
  exact (div_exists_unique_pos a pos).unique ⟨mul_div_le_pos a pos, lt_mul_div_succ a pos⟩ ⟨hb, ha⟩

lemma div_mul_add (a b : V) {r} (hr : r < b) : (a * b + r) / b = a :=
  div_eq_of (by simp [mul_comm]) (by simp [mul_comm b a, mul_add, hr])

lemma div_mul_add' (a b : V) {r} (hr : r < b) : (b * a + r) / b = a := by
  simpa [mul_comm] using div_mul_add a b hr

@[simp] lemma zero_div (a : V) : 0 / a = 0 := by
  rcases Arithmetic.zero_le a with (rfl | pos)
  · simp
  · exact div_eq_of (by simp) (by simpa)

lemma div_mul (a b c : V) : a / (b * c) = a / b / c := by
  rcases Arithmetic.zero_le b with (rfl | hb)
  · simp
  rcases Arithmetic.zero_le c with (rfl | hc)
  · simp
  exact div_eq_of
    (by calc
          b * c * (a / b / c) ≤ b * (a / b) := by
            simpa [mul_assoc] using mul_le_mul_left (mul_div_le_pos (a / b) hc)
          _                   ≤ a := mul_div_le_pos a hb)
    (by calc
          a < b * (a / b + 1)         := lt_mul_div_succ a hb
          _ ≤ b * c * (a / b / c + 1) := by
            simpa [mul_assoc] using
              mul_le_mul_left (lt_iff_succ_le.mp <| lt_mul_div_succ (a / b) hc))

@[simp] lemma mul_div_le (a b : V) : b * (a / b) ≤ a := by
  have : 0 ≤ b := by exact Arithmetic.zero_le b
  rcases this with (rfl | pos)
  · simp
  · rcases eq_mul_div_add_of_pos a pos with ⟨v, _, e⟩
    simpa [← e] using show b * (a / b) ≤ b * (a / b) + v from le_self_add

@[simp] lemma div_le (a b : V) : a / b ≤ a := by
  have : 0 ≤ b := Arithmetic.zero_le b
  rcases this with (rfl | pos)
  · simp
  · have : 1 * (a / b) ≤ b * (a / b) :=
      mul_le_mul_of_nonneg_right (le_iff_lt_succ.mpr (by simp [pos])) (by simp)
    simpa using le_trans this (mul_div_le a b)

instance div_polybounded : Bounded₂ ((· / ·) : V → V → V) := ⟨#0, fun _ ↦ by simp⟩

instance div_definable : 𝚺ᴬ₀-Function₂ ((· / ·) : V → V → V) := div_defined.to_definable _

@[simp] lemma div_mul_le (a b : V) : a / b * b ≤ a := by rw [mul_comm]; exact mul_div_le _ _

lemma lt_mul_div (a : V) {b} (pos : 0 < b) : a < b * (a / b + 1) := by
  rcases eq_mul_div_add_of_pos a pos with ⟨v, hv, e⟩
  calc a = b * (a / b) + v := e
       _ < b * (a / b + 1) := by simp [mul_add, hv]

@[simp] lemma div_one (a : V) : a / 1 = a :=
  le_antisymm (by simp) (le_iff_lt_succ.mpr <| by simpa using lt_mul_div a one_pos)

lemma div_add_mul_self (a c : V) {b} (pos : 0 < b) : (a + c * b) / b = a / b + c := by
  rcases div_spec_of_pos' a pos with ⟨r, hr, ex⟩
  simpa [add_mul, add_right_comm, ← ex] using div_mul_add (a / b + c) _ hr

lemma div_add_mul_self' (a c : V) {b} (pos : 0 < b) : (a + b * c) / b = a / b + c := by
  simpa [mul_comm] using div_add_mul_self a c pos

lemma div_mul_add_self (a c : V) {b} (pos : 0 < b) : (a * b + c) / b = a + c / b := by
  simp [div_add_mul_self, pos, add_comm]

lemma div_mul_add_self' (a c : V) {b} (pos : 0 < b) : (b * a + c) / b = a + c / b := by
  simp [mul_comm b a, div_mul_add_self, pos]

@[simp] lemma div_mul_left (a : V) {b} (pos : 0 < b) : (a * b) / b = a := by
  simpa using div_mul_add a _ pos

@[simp] lemma div_mul_right (a : V) {b} (pos : 0 < b) : (b * a) / b = a := by
  simpa [mul_comm] using div_mul_add a _ pos

@[simp] lemma div_eq_zero_of_lt (b : V) {a} (h : a < b) : a / b = 0 := by
  simpa using div_mul_add 0 b h

@[simp] lemma div_sq (a : V) : a^2 / a = a := by
  rcases Arithmetic.zero_le a with (rfl | pos)
  · simp
  · simp [sq, pos]

@[simp] lemma div_self {a : V} (hx : 0 < a) : a / a = 1 := by
  simpa using div_mul_left 1 hx

@[simp] lemma div_mul' (a : V) {b} (pos : 0 < b) : (b * a) / b = a := by simp [mul_comm, pos]

@[simp] lemma div_add_self_left {a} (pos : 0 < a) (b : V) : (a + b) / a = 1 + b / a := by
  simpa using div_mul_add_self 1 b pos

@[simp] lemma div_add_self_right (a : V) {b} (pos : 0 < b) : (a + b) / b = a / b + 1 := by
  simpa using div_add_mul_self a 1 pos

lemma mul_div_self_of_dvd {a b : V} : a * (b / a) = b ↔ a ∣ b := by
  rcases Arithmetic.zero_le a with (rfl | pos)
  · simp [eq_comm]
  · constructor
    · intro e; rw [←e]; simp
    · rintro ⟨r, rfl⟩; simp [pos]

lemma div_lt_of_pos_of_one_lt {a b : V} (ha : 0 < a) (hb : 1 < b) : a / b < a := by
  rcases Arithmetic.zero_le (a / b) with (e | lt)
  · simp [←e, ha]
  · exact lt_of_lt_of_le (lt_mul_of_one_lt_left lt hb) (mul_div_le a b)

lemma le_two_mul_div_two_add_one (a : V) : a ≤ 2 * (a / 2) + 1 := by
  have : a < 2 * (a / 2 + 1) := lt_mul_div_succ a (show 0 < 2 from by simp)
  exact le_iff_lt_succ.mpr (by simpa [add_assoc, one_add_one_eq_two, mul_add] using this)

lemma div_monotone {a b : V} (h : a ≤ b) (c : V) : a / c ≤ b / c := by
  rcases Arithmetic.zero_le c with (rfl | pos)
  · simp
  by_contra A
  have : b / c + 1 ≤ a / c := succ_le_iff_lt.mpr (by simpa using A)
  have : a < a := calc
    a ≤ b               := h
    _ < c * (b / c + 1) := lt_mul_div b pos
    _ ≤ c * (a / c)     := mul_le_mul_left this
    _ ≤ a               := mul_div_le a c
  simp_all

lemma div_lt_of_lt_mul {a b c : V} (h : a < b * c) : a / c < b := by
  by_contra hb
  have : a < a := calc
    a < b * c     := h
    _ ≤ a / c * c := mul_le_mul_right (by simpa using hb)
    _ ≤ a         := by simp
  simp_all

lemma div_cancel_left {c} (pos : 0 < c) (a b : V) : (c * a) / (c * b) = a / b := by
  simp [div_mul, pos]

lemma div_cancel_right {c} (pos : 0 < c) (a b : V) : (a * c) / (b * c) = a / b := by
  simp [mul_comm _ c, div_cancel_left pos]

@[simp] lemma two_mul_add_one_div_two (a : V) : (2 * a + 1) / 2 = a := by simp [div_mul_add_self']

end div

/-! ### Remainder -/

section mod

noncomputable def rem (a b : V) : V := a - b * (a / b)

noncomputable scoped instance : Mod V := ⟨rem⟩

lemma mod_def (a b : V) : a % b = a - b * (a / b) := rfl

def _root_.FFL.FirstOrder.Arithmetic.remDef : 𝚺ᴬ₀.Semisentence 3 :=
  .mkSigma (Semiformula.bexsLTSucc (Semiterm.bvar 1) (@HWedge.hWedge _ _ _ Wedge.instHWedge (divDef.val ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 3) :> (![]))))) (subDef.val ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 2) :> ((Semiterm.Operator.Mul.mul.operator ![(Semiterm.bvar 3), (Semiterm.bvar 0)]) :> (![])))))))

lemma rem_graph (a b c : V) : a = b % c ↔ ∃ x ≤ b, (x = b / c ∧ a = b - c * x) := by
  simp [mod_def]

instance rem_defined : 𝚺ᴬ₀-Function₂[V] HMod.hMod via remDef := .mk fun v ↦ by
  simp [remDef, rem_graph, Semiformula.eval_substs, le_iff_lt_succ]

instance rem_definable : 𝚺ᴬ₀-Function₂[V] HMod.hMod := rem_defined.to_definable _

lemma div_add_mod (a b : V) : b * (a / b) + (a % b) = a :=
  add_tsub_self_of_le (mul_div_le a b)

@[simp] lemma mod_zero (a : V) : a % 0 = a := by simp [mod_def]

@[simp] lemma zero_mod (a : V) : 0 % a = 0 := by simp [mod_def]

@[simp] lemma mod_self (a : V) : a % a = 0 := by
  rcases Arithmetic.zero_le a with (rfl | h)
  · simp
  · simp [mod_def, h]

lemma mod_mul_add_of_lt (a b : V) {r} (hr : r < b) : (a * b + r) % b = r := by
  simp [mod_def, div_mul_add a b hr, mul_comm]

@[simp] lemma mod_mul_add (a c : V) (pos : 0 < b) : (a * b + c) % b = c % b := by
  simp [mod_def, div_mul_add_self, pos, mul_add, ←Arithmetic.sub_sub,
    show b * a = a * b from mul_comm _ _]

@[simp] lemma mod_add_mul (a b : V) (pos : 0 < c) : (a + b * c) % c = a % c := by
  simp [add_comm a (b * c), pos]

@[simp] lemma mod_add_mul' (a b : V) (pos : 0 < c) : (a + c * b) % c = a % c := by
  simp [mul_comm c b, pos]

@[simp] lemma mod_mul_add' (a c : V) (pos : 0 < b) : (b * a + c) % b = c % b := by
  simp [mul_comm b a, pos]

@[simp] lemma mod_mul_self_left (a b : V) : (a * b) % b = 0 := by
  rcases Arithmetic.zero_le b with (rfl | h)
  · simp
  · simpa using mod_mul_add_of_lt a b h

@[simp] lemma mod_mul_self_right (a b : V) : (b * a) % b = 0 := by
  simp [mul_comm]

@[simp] lemma mod_eq_self_of_lt {a b : V} (h : a < b) : a % b = a := by
  simpa using mod_mul_add_of_lt 0 b h

@[simp] lemma mod_lt (a : V) {b} (pos : 0 < b) : a % b < b := by
  rcases div_spec_of_pos' a pos with ⟨r, hr, ha⟩
  have : ((a / b) * b + r) % b = r := mod_mul_add_of_lt _ _ hr
  have : a % b = r := by simpa [←ha] using this
  simp [this, hr]

@[simp] lemma mod_le (a b : V) : a % b ≤ a := by
  simp [mod_def]

instance mod_polybounded : Bounded₂ ((· % ·) : V → V → V) := ⟨#0, by intro v; simp⟩

lemma mod_eq_zero_iff_dvd {a b : V} : b % a = 0 ↔ a ∣ b := by
  simp only [mod_def, sub_eq_zero_iff_le]
  constructor
  · intro H; exact mul_div_self_of_dvd.mp (le_antisymm (mul_div_le b a) H)
  · intro H; simp [mul_div_self_of_dvd.mpr H]

@[simp] lemma mod_add_remove_right {a b : V} (pos : 0 < b) : (a + b) % b = a % b := by
  simpa using mod_add_mul a 1 pos

lemma mod_add_remove_right_of_dvd {a b m : V} (h : m ∣ b) (pos : 0 < m) : (a + b) % m = a % m := by
  rcases h with ⟨b, rfl⟩; simp [pos]

@[simp] lemma mod_add_remove_left {a b : V} (pos : 0 < a) : (a + b) % a = b % a := by
  simpa using mod_mul_add 1 b pos

lemma mod_add_remove_left_of_dvd {a b m : V} (h : m ∣ a) (pos : 0 < m) : (a + b) % m = b % m := by
  rcases h with ⟨b, rfl⟩; simp [pos]

lemma mod_add {a b m : V} (pos : 0 < m) : (a + b) % m = (a % m + b % m) % m := calc
  (a + b) % m = ((m * (a / m) + a % m) + (m * (b / m) + b % m)) % m := by simp [div_add_mod]
  _           = (m * (a / m) + m * (b / m) + (a % m) + (b % m)) % m := by
    simp [←add_assoc, add_right_comm]
  _           = (a % m + b % m) % m                                 := by simp [add_assoc, pos]

lemma mod_mul {a b m : V} (pos : 0 < m) : (a * b) % m = ((a % m) * (b % m)) % m := calc
  (a * b) % m = ((m * (a / m) + (a % m)) * (m * (b / m) + b % m)) % m := by simp [div_add_mod]
  _           = ((a % m) * (b % m)) % m                               := by
    simp [add_mul, mul_add, pos, mul_left_comm _ m, add_assoc, mul_assoc]

@[simp] lemma mod_div (a b : V) : a % b / b = 0 := by
  rcases Arithmetic.zero_le b with (rfl | pos)
  · simp
  · exact div_eq_zero_of_lt b (by simp [pos])

@[simp] lemma mod_one (a : V) : a % 1 = 0 := lt_one_iff_eq_zero.mp <| mod_lt a (by simp)

lemma mod_two (a : V) : a % 2 = 0 ∨ a % 2 = 1 :=
  le_one_iff_eq_zero_or_one.mp <| lt_two_iff_le_one.mp <| mod_lt a (b := 2) (by simp)

@[simp] lemma mod_two_not_zero_iff {a : V} : ¬a % 2 = 0 ↔ a % 2 = 1 := by
  rcases mod_two a with (h | h) <;> simp [*]

@[simp] lemma mod_two_not_one_iff {a : V} : ¬a % 2 = 1 ↔ a % 2 = 0 := by
  rcases mod_two a with (h | h) <;> simp [*]

end mod

lemma two_dvd_mul {a b : V} : 2 ∣ a * b → 2 ∣ a ∨ 2 ∣ b := by
  intro H; by_contra A
  have A : ¬2 ∣ a ∧ ¬2 ∣ b := by simpa using A
  have ha : a % 2 = 1 := by
    have : a % 2 = 0 ∨ a % 2 = 1 := mod_two a
    simpa [show a % 2 ≠ 0 from by simpa [←mod_eq_zero_iff_dvd] using A.1] using this
  have hb : b % 2 = 1 := by
    have : b % 2 = 0 ∨ b % 2 = 1 :=
      le_one_iff_eq_zero_or_one.mp <| lt_two_iff_le_one.mp <| mod_lt b (b := 2) (by simp)
    simpa [show b % 2 ≠ 0 from by simpa [←mod_eq_zero_iff_dvd] using A.2] using this
  have : a * b % 2 = 1 := by simp [mod_mul, ha, hb]
  have : ¬2 ∣ a * b := by simp [←mod_eq_zero_iff_dvd, this]
  contradiction

lemma even_or_odd (a : V) : ∃ x, a = 2 * x ∨ a = 2 * x + 1 :=
  ⟨a / 2, by
    have : 2 * (a / 2) + (a % 2) = a := div_add_mod a 2
    rcases mod_two a with (e | e) <;> { simp [e] at this; simp [this] }⟩

lemma even_or_odd' (a : V) : a = 2 * (a / 2) ∨ a = 2 * (a / 2) + 1 := by
  have : 2 * (a / 2) + (a % 2) = a := div_add_mod a 2
  rcases mod_two a with (e | e) <;>  simp [e] at this <;> simp [*]

lemma two_prime : Prime (2 : V) := ⟨by simp, by simp, by intro a b h; exact two_dvd_mul h⟩

/-! ### Square root -/

section sqrt

lemma sqrt_exists_unique (a : V) : ∃! x, x * x ≤ a ∧ a < (x + 1) * (x + 1) := by
  have : ∃ x, x * x ≤ a ∧ a < (x + 1) * (x + 1) := by
    have : a < (a + 1) * (a + 1) → ∃ x, x * x ≤ a ∧ a < (x + 1) * (x + 1) := by
      simpa using least_number (P := fun x ↦ x * x ≤ a) ⟨(Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LE.le ![(Semiterm.Operator.Mul.mul.operator ![(Semiterm.bvar 0), (Semiterm.bvar 0)]), (Semiterm.fvar a)]), by simp, by simp⟩
    have hn : a < (a + 1) * (a + 1) := calc
      a ≤ a * a             := le_mul_self a
      _ < a * a + 1         := lt_add_one (a * a)
      _ ≤ (a + 1) * (a + 1) := by simp [add_mul_self_eq]
    exact this hn
  rcases this with ⟨x, hx⟩
  exact ExistsUnique.intro x hx (by
    intro y hy
    by_contra ne
    wlog lt : x < y
    · exact this a y hy x hx (Ne.symm ne) (Ne.lt_of_le ne <| by simpa using lt)
    have : a < a := calc
      a < (x + 1) * (x + 1) := hx.2
      _ ≤ y * y             := mul_self_le_mul_self (by simp) (lt_iff_succ_le.mp lt)
      _ ≤ a                 := hy.1
    simp at this)

noncomputable def sqrt (a : V) : V := Classical.choose! (sqrt_exists_unique a)

prefix:75 "√" => sqrt

@[simp] lemma sqrt_spec_le (a : V) : √a * √a ≤ a :=
  (Classical.choose!_spec (sqrt_exists_unique a)).1

@[simp] lemma sqrt_spec_lt (a : V) : a < (√a + 1) * (√a + 1) :=
  (Classical.choose!_spec (sqrt_exists_unique a)).2

lemma sqrt_graph {a b : V} : b = √a ↔ b * b ≤ a ∧ a < (b + 1) * (b + 1) :=
  Classical.choose!_eq_iff_right _

def _root_.FFL.FirstOrder.Arithmetic.sqrtDef : 𝚺ᴬ₀.Semisentence 2 :=
  .mkSigma (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LE.le ![(Semiterm.Operator.Mul.mul.operator ![(Semiterm.bvar 0), (Semiterm.bvar 0)]), (Semiterm.bvar 1)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(Semiterm.bvar 1), (Semiterm.Operator.Mul.mul.operator ![(Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 0), (Semiterm.numeral 1)]), (Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 0), (Semiterm.numeral 1)])])]))

instance sqrt_defined : 𝚺ᴬ₀-Function₁[V] sqrt via sqrtDef := .mk fun v ↦ by
  simp [sqrt_graph, sqrtDef]

instance sqrt_definable : 𝚺ᴬ₀-Function₁[V] sqrt := sqrt_defined.to_definable

lemma eq_sqrt (x a : V) : x * x ≤ a ∧ a < (x + 1) * (x + 1) → x = √a :=
  Classical.choose_uniq (sqrt_exists_unique a)

lemma sqrt_eq_of_le_of_lt {x a : V} (le : x * x ≤ a) (lt : a < (x + 1) * (x + 1)) : √a = x :=
  Eq.symm <| eq_sqrt x a ⟨le, lt⟩

lemma sqrt_eq_of_le_of_le {x a : V} (le : x * x ≤ a) (h : a ≤ x * x + 2 * x) : √a = x :=
  sqrt_eq_of_le_of_lt le <| by simpa [add_mul_self_eq] using le_iff_lt_succ.mp h

@[simp] lemma sq_sqrt_le (a : V) : (√a) ^ 2 ≤ a := by simp [sq]

@[simp] lemma sqrt_lt_sq (a : V) : a < (√a + 1) ^ 2 := by simp [sq]

@[simp] lemma sqrt_mul_self (a : V) : √(a * a) = a :=
  Eq.symm <| eq_sqrt a (a * a) <| by simpa using mul_self_lt_mul_self (by simp) (by simp)

@[simp] lemma sqrt_sq (a : V) : √(a^2) = a := by simp [sq]

@[simp] lemma sqrt_zero : √(0 : V) = 0 := by simpa using sqrt_mul_self (0 : V)

@[simp] lemma sqrt_one : √(1 : V) = 1 := by simpa using sqrt_mul_self (1 : V)

lemma sqrt_two : √(2 : V) = 1 :=
  Eq.symm <| eq_sqrt 1 2 (by simp [one_add_one_eq_two])

lemma sqrt_three : √(3 : V) = 1 :=
  Eq.symm <| eq_sqrt 1 3 <| by
    simp [one_add_one_eq_two, two_mul_two_eq_four, ←three_add_one_eq_four]

@[simp] lemma sqrt_four : √(4 : V) = 2 := by
  simp [←two_mul_two_eq_four]

@[simp] lemma two_ne_square (a : V) : 2 ≠ a^2 := by
  intro h
  rcases show a = √2 from by rw [h]; simp with rfl
  simp [sqrt_two] at h

@[simp] lemma sqrt_le_add (a : V) : a ≤ √a * √a + 2 * √a :=
  le_iff_lt_succ.mpr (by have := sqrt_spec_lt a; rw [add_mul_self_eq] at this; simpa using this)

@[simp] lemma sqrt_le_self (a : V) : √a ≤ a := by
  by_contra A
  have : a < a := calc
    a ≤ a^2    := le_sq a
    _ < (√a)^2 := by simpa [sq] using mul_self_lt_mul_self (by simp) (by simpa using A)
    _ ≤ a      := sq_sqrt_le a
  simp_all

instance : Bounded₁ ((√·) : V → V) := ⟨#0, by intro v; simp⟩

lemma sqrt_lt_self_of_one_lt {a : V} (h : 1 < a) : √a < a := by
  by_contra A
  have : a * a ≤ √a * √a := mul_self_le_mul_self (by simp) (by simpa using A)
  have : a * a ≤ a := le_trans this (sqrt_spec_le a)
  exact not_lt.mpr this (lt_mul_self h)

lemma sqrt_le_of_le_sq {a b : V} : a ≤ b^2 → √a ≤ b := by
  intro h; by_contra A
  have : a < a := calc
    a ≤ b^2    := h
    _ < (√a)^2 := sq_lt_sq.mpr (by simpa using A)
    _ ≤ a      := by simp
  simp_all

lemma sq_lt_of_lt_sqrt {a b : V} : a < √b → a^2 < b := by
  intro h; by_contra A
  exact not_le.mpr h (sqrt_le_of_le_sq <| show b ≤ a^2 from by simpa using A)

end sqrt

/-! ### Pairing -/

section pair

-- https://github.com/leanprover-community/mathlib4/blob/b075cdd0e6ad8b5a3295e7484b2ae59e9b2ec2a7/Mathlib/Data/Nat/Pairing.lean#L37
open scoped Classical in
noncomputable def pair (a b : V) : V := if a < b then b * b + a else a * a + a + b

--notation "(pair (" a ") " b ")" => pair a b

/-- `!(pair (x) (pair (y) (pair (z) ...)))` notation for `Seq` -/
lemma pair_graph {a b c : V} :
    c = (pair (a) b) ↔ (a < b ∧ c = b * b + a) ∨ (b ≤ a ∧ c = a * a + a + b) := by
  simp [pair]
  by_cases h : a < b
  · simp [h, show ¬b ≤ a from by simpa using h]
  · simp [h, show b ≤ a from by simpa using h]

def _root_.FFL.FirstOrder.Arithmetic.pairDef : 𝚺ᴬ₀.Semisentence 3 :=
  .mkSigma (@HVee.hVee _ _ _ Vee.instHVee (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(Semiterm.bvar 1), (Semiterm.bvar 2)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.Operator.Add.add.operator ![(Semiterm.Operator.Mul.mul.operator ![(Semiterm.bvar 2), (Semiterm.bvar 2)]), (Semiterm.bvar 1)])])) (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LE.le ![(Semiterm.bvar 2), (Semiterm.bvar 1)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.Operator.Add.add.operator ![(Semiterm.Operator.Add.add.operator ![(Semiterm.Operator.Mul.mul.operator ![(Semiterm.bvar 1), (Semiterm.bvar 1)]), (Semiterm.bvar 1)]), (Semiterm.bvar 2)])])))

instance pair_defined : 𝚺ᴬ₀-Function₂[V] pair via pairDef := .mk fun v ↦ by
  simp [pair_graph, pairDef]

instance pair_definable : 𝚺ᴬ₀-Function₂[V] pair := pair_defined.to_definable

instance : Bounded₂ (pair : V → V → V) :=
  ⟨(Semiterm.Operator.Add.add.operator ![(Semiterm.Operator.Add.add.operator ![(Semiterm.Operator.Mul.mul.operator ![(Semiterm.bvar 1), (Semiterm.bvar 1)]), (Semiterm.bvar 0)]), (Semiterm.Operator.Add.add.operator ![(Semiterm.Operator.Add.add.operator ![(Semiterm.Operator.Mul.mul.operator ![(Semiterm.bvar 0), (Semiterm.bvar 0)]), (Semiterm.bvar 0)]), (Semiterm.bvar 1)])]), by intro v; simp [pair]; split_ifs <;> try simp [*]⟩

open scoped Classical in
noncomputable def unpair (a : V) : V × V :=
  if a - √a * √a < √a then (a - √a * √a, √a) else (√a, a - √a * √a - √a)

noncomputable abbrev pi₁ (a : V) : V := (unpair a).1

noncomputable abbrev pi₂ (a : V) : V := (unpair a).2

prefix: 80 "π₁" => pi₁

prefix: 80 "π₂" => pi₂

@[simp, grind =] lemma pair_unpair (a : V) : (pair (π₁ a) (π₂ a)) = a := by
  simp only [pi₁, unpair, pi₂]
  split_ifs with h
  · simp [pair, h]
  · suffices √a * √a + √a + (a - √a * √a - √a) = a by
      simpa [pair, not_lt.mpr (show a - √a * √a - √a ≤ √a by simp [add_comm (2 * √a), ←two_mul])]
    have : √a ≤ a - √a * √a := by simpa using h
    calc
      √a * √a + √a + (a - √a * √a - √a) = √a * √a + (√a + (a - √a * √a - √a)) := by simp [add_assoc]
      _                                 = √a * √a + (a - √a * √a)             := by
        simp [add_tsub_self_of_le this]
      _                                 = a := add_tsub_self_of_le (by simp)

@[simp, grind =] lemma unpair_pair (a b : V) : unpair (pair (a) b) = (a, b) := by
  simp only [pair]; split_ifs with h
  · have : √(b * b + a) = b :=
      sqrt_eq_of_le_of_le (by simp) (by simpa using le_trans (le_of_lt h) (by simp))
    simp [unpair, this, show ¬b ≤ a from by simpa using h]
  · have : √(a * a + (a + b)) = a :=
      sqrt_eq_of_le_of_le (by simp) (by simp [two_mul, show b ≤ a from by simpa using h])
    simp [unpair, this, add_assoc]

@[simp, grind =] lemma pi₁_pair (a b : V) : π₁ (pair (a) b) = a := by simp [pi₁]

@[simp, grind =] lemma pi₂_pair (a b : V) : π₂ (pair (a) b) = b := by simp [pi₂]

noncomputable def pairEquiv : V × V ≃ V :=
  ⟨Function.uncurry pair, unpair, fun ⟨a, b⟩ => unpair_pair a b, pair_unpair⟩

@[simp] lemma pi₁_le_self (a : V) : π₁ a ≤ a := by simp [pi₁, unpair]; split_ifs <;> simp

@[simp] lemma pi₂_le_self (a : V) : π₂ a ≤ a := by
  simp [pi₂, unpair]; split_ifs <;> simp [add_assoc]

@[simp] lemma le_pair_left (a b : V) : a ≤ (pair (a) b) := by simpa using pi₁_le_self (pair (a) b)

@[simp] lemma le_pair_right (a b : V) : b ≤ (pair (a) b) := by simpa using pi₂_le_self (pair (a) b)

@[simp] lemma lt_pair_left_of_pos {a} (pos : 0 < a) (b : V) : a < (pair (a) b) := by
  simp only [pair]; split_ifs
  · simpa using pos_iff_ne_zero.mp <| pos_of_gt (by assumption)
  · calc
      a < a * a + a     := lt_add_of_pos_left a (by simpa using (pos_iff_ne_zero.mp pos))
      _ ≤ a * a + a + b := by simp

instance : Bounded₁ (pi₁ : V → V) := ⟨#0, by intro v; simp⟩

instance : Bounded₁ (pi₂ : V → V) := ⟨#0, by intro v; simp⟩

def _root_.FFL.FirstOrder.Arithmetic.pi₁Def : 𝚺ᴬ₀.Semisentence 2 :=
  .mkSigma (Semiformula.bexsLTSucc (Semiterm.bvar 1) (pairDef ⇜ ((Semiterm.bvar 2) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 0) :> (![]))))))

def _root_.FFL.FirstOrder.Arithmetic.pi₂Def : 𝚺ᴬ₀.Semisentence 2 :=
  .mkSigma (Semiformula.bexsLTSucc (Semiterm.bvar 1) (pairDef ⇜ ((Semiterm.bvar 2) :> ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> (![]))))))

set_option linter.flexible false in
instance pi₁_defined : 𝚺ᴬ₀-Function₁[V] pi₁ via pi₁Def := .mk fun v ↦ by
  simp [pi₁Def]
  constructor
  · rintro ⟨a, _, e⟩; simp [show v 1 = (pair (v 0) a) from e]
  · intro h; exact ⟨π₂ v 1, by simp,  by simp [h]⟩

instance pi₁_definable : 𝚺ᴬ₀-Function₁[V] pi₁ := pi₁_defined.to_definable₀

set_option linter.flexible false in
instance pi₂_defined : 𝚺ᴬ₀-Function₁ (pi₂ : V → V) via pi₂Def := .mk fun v ↦ by
  simp [pi₂Def]
  constructor
  · rintro ⟨a, _, e⟩; simp [show v 1 = (pair a (v 0)) from e]
  · intro h; exact ⟨π₁ v 1, by simp, by simp [h]⟩

instance pi₂_definable : 𝚺ᴬ₀-Function₁ (pi₂ : V → V) := pi₂_defined.to_definable₀

lemma pair_lt_pair_left {a₁ a₂ : V} (h : a₁ < a₂) (b) : (pair (a₁) b) < (pair (a₂) b) := by
  by_cases h₁ : a₁ < b
  · simp only [pair, h₁, ↓reduceIte]
    by_cases h₂ : a₂ < b
    · simp [h₂, h]
    · suffices b * b + a₁ < a₂ * a₂ + a₂ + b by simpa [pair, h₂, h]
      calc
        b * b + a₁ < b * b + b        := by simpa using h₁
        _          ≤ a₂ * a₂ + a₂     :=
          add_le_add (mul_le_mul (by simpa using h₂) (by simpa using h₂) (by simp) (by simp))
            (by simpa using h₂)
        _          ≤ a₂ * a₂ + a₂ + b := by simp
  · simp [pair, h₁]
    simpa [show ¬a₂ < b by simpa using le_trans (by simpa using h₁) (le_of_lt h)]
    using _root_.add_lt_add (by simpa [←sq] using h) h

lemma pair_le_pair_left {a₁ a₂ : V} (h : a₁ ≤ a₂) (b) : (pair (a₁) b) ≤ (pair (a₂) b) := by
  rcases h with (rfl | lt)
  · simp
  · exact le_of_lt (pair_lt_pair_left lt b)

lemma pair_lt_pair_right (a : V) {b₁ b₂} (h : b₁ < b₂) : (pair (a) b₁) < (pair (a) b₂) := by
  by_cases h₁ : a < b₁
  · simpa [pair, h₁, lt_trans h₁ h, ←sq] using h
  · by_cases h₂ : a < b₂
    · suffices a * a + a + b₁ < b₂ * b₂ + a by simpa [pair, h₁, h₂, h]
      calc
        a * a + a + b₁ < (a + 1) * (a + 1) + b₁ := by
          simpa [add_mul_self_eq] using lt_succ_iff_le.mpr (by simp)
        _              ≤ b₂ * b₂ + b₁           := by simpa [←sq, succ_le_iff_lt] using h₂
        _              ≤ b₂ * b₂ + a            := by simpa using h₁
    · simp [pair, h₁, h₂, h]

lemma pair_le_pair_right (a : V) {b₁ b₂} (h : b₁ ≤ b₂) : (pair (a) b₁) ≤ (pair (a) b₂) := by
  rcases h with (rfl | lt)
  · simp
  · exact le_of_lt (pair_lt_pair_right a lt)

lemma pair_le_pair {a₁ a₂ b₁ b₂ : V} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) : (pair (a₁) b₁) ≤ (pair (a₂) b₂) :=
  calc
    (pair (a₁) b₁) ≤ (pair (a₂) b₁) := pair_le_pair_left ha b₁
    _        ≤ (pair (a₂) b₂) := pair_le_pair_right a₂ hb

lemma pair_lt_pair {a₁ a₂ b₁ b₂ : V} (ha : a₁ < a₂) (hb : b₁ < b₂) : (pair (a₁) b₁) < (pair (a₂) b₂) :=
  calc
    (pair (a₁) b₁) < (pair (a₂) b₁) := pair_lt_pair_left ha b₁
    _        < (pair (a₂) b₂) := pair_lt_pair_right a₂ hb

@[simp] lemma pair_polybound (a b : V) : (pair (a) b) ≤ (a + b + 1) ^ 2 := by
  by_cases h : a < b <;> simp [pair, h, sq, add_mul_self_eq, two_mul]
  · simp [←add_assoc, add_right_comm _ a]; simp [add_right_comm _ (b * b)]
  · simp [←add_assoc, add_right_comm _ b]; simp [add_right_comm _ a]; simp [add_assoc]

@[simp, grind =>] lemma pair_ext_iff {a₁ a₂ b₁ b₂ : V} : (pair (a₁) b₁) = (pair (a₂) b₂) ↔ a₁ = a₂ ∧ b₁ = b₂ :=
  ⟨fun e ↦ ⟨by simpa using congr_arg (π₁ ·) e, by simpa using congr_arg (π₂ ·) e⟩,
    by rintro ⟨rfl, rfl⟩; simp⟩

section

def _root_.FFL.FirstOrder.Arithmetic.pair₃Def : 𝚺ᴬ₀.Semisentence 4 :=
  .mkSigma (Semiformula.bexsLTSucc (Semiterm.bvar 0) (@HWedge.hWedge _ _ _ Wedge.instHWedge (pairDef ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 0) :> (![]))))) (pairDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 4) :> (![])))))))

def _root_.FFL.FirstOrder.Arithmetic.pair₄Def : 𝚺ᴬ₀.Semisentence 5 :=
  .mkSigma (Semiformula.bexsLTSucc (Semiterm.bvar 0) (Semiformula.bexsLTSucc (Semiterm.bvar 0) (@HWedge.hWedge _ _ _ Wedge.instHWedge (pairDef ⇜ ((Semiterm.bvar 2) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 1) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (pairDef ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 4) :> ((Semiterm.bvar 0) :> (![]))))) (pairDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 5) :> ((Semiterm.bvar 6) :> (![])))))))))

def _root_.FFL.FirstOrder.Arithmetic.pair₅Def : 𝚺ᴬ₀.Semisentence 6 :=
  .mkSigma (Semiformula.bexsLTSucc (Semiterm.bvar 0) (Semiformula.bexsLTSucc (Semiterm.bvar 0) (Semiformula.bexsLTSucc (Semiterm.bvar 0) (@HWedge.hWedge _ _ _ Wedge.instHWedge (pairDef ⇜ ((Semiterm.bvar 3) :> ((Semiterm.bvar 4) :> ((Semiterm.bvar 2) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (pairDef ⇜ ((Semiterm.bvar 2) :> ((Semiterm.bvar 5) :> ((Semiterm.bvar 1) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (pairDef ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 6) :> ((Semiterm.bvar 0) :> (![]))))) (pairDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 7) :> ((Semiterm.bvar 8) :> (![])))))))))))

def _root_.FFL.FirstOrder.Arithmetic.pair₆Def : 𝚺ᴬ₀.Semisentence 7 :=
  .mkSigma (Semiformula.bexsLTSucc (Semiterm.bvar 0) (@HWedge.hWedge _ _ _ Wedge.instHWedge (pair₅Def ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 4) :> ((Semiterm.bvar 5) :> ((Semiterm.bvar 6) :> ((Semiterm.bvar 7) :> (![])))))))) (pairDef ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 0) :> (![])))))))

theorem fin2 (v : Fin 4 → ℕ) : v (0 : Fin (Nat.succ 1)).succ.succ = v 2 := by {
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two] }

theorem fin4 {n} : (2 : Fin (n + 3)).succ = 3 := rfl

@[simp] theorem Fin.succ_zero_eq_one'' {n} : (0 : Fin (n + 1)).succ = 1 := rfl

@[simp] theorem Fin.succ_two_eq_three {n} : (2 : Fin (n + 3)).succ = 3 := rfl

example (v : Fin 4 → ℕ) : v (2 : Fin 3).succ = v 3 := by simp

theorem ss (v : Fin 4 → ℕ) : v (Fin.succ (0 : Fin (Nat.succ 1))).succ = v 2 := by {
  simp [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two] }

set_option linter.flexible false in
instance pair₃_defined : 𝚺ᴬ₀-Function₃[V] (fun a b c => pair a (pair b c)) via pair₃Def := .mk fun v ↦ by
  simp [pair₃Def]; intro h; simp [h]

set_option linter.flexible false in
instance pair₄_defined : 𝚺ᴬ₀-Function₄[V] (fun a b c d => pair a (pair b (pair c d))) via pair₄Def := .mk fun v ↦ by
  simp [pair₄Def]; intro e; simp [e]

set_option linter.flexible false in
instance pair₅_defined :
    𝚺ᴬ₀.DefinedFunction (fun v : Fin 5 → V ↦ (pair (v 0) (pair (v 1) (pair (v 2) (pair (v 3) (v 4)))))) pair₅Def := .mk fun v ↦ by
  simp [pair₅Def]; intro e; simp [e]

set_option linter.flexible false in
instance pair₆_defined :
    𝚺ᴬ₀.DefinedFunction (fun v : Fin 6 → V ↦ (pair (v 0) (pair (v 1) (pair (v 2) (pair (v 3) (pair (v 4) (v 5))))))) pair₆Def :=
  .mk fun v ↦ by
  simp [pair₆Def]; intro e; simp [e]

end

noncomputable def npair : {n : ℕ} → (v : Fin n → V) → V
  |     0, _ => 0
  | _ + 1, v => (pair (v 0) (npair (v ·.succ)))

@[simp] lemma npair_zero (v : Fin 0 → V) : npair v = 0 := by simp [npair]

lemma npair_succ (x) (v : Fin n → V) : npair (x :> v) = (pair x (npair v)) := by simp [npair]

noncomputable def unNpair : {n : ℕ} → Fin n → V → V
  |     0, i, _ => i.elim0
  | _ + 1, i, x => Fin.cases (π₁ x) (fun i ↦ unNpair i (π₂ x)) i

@[simp] lemma unNpair_npair {n} (i : Fin n) (v : Fin n → V) : unNpair i (npair v) = v i := by
  induction n with
  | zero => simpa [npair, unNpair] using i.elim0
  | succ n ih => cases i using Fin.cases <;> simp [npair, unNpair, *]

section

def _root_.FFL.FirstOrder.Arithmetic.unNpairDef : {n : ℕ} → (i : Fin n) → 𝚺ᴬ₀.Semisentence 2
  | 0,     i => i.elim0
  | n + 1, i =>
    Fin.cases pi₁Def (fun i ↦ .mkSigma (Semiformula.bexsLTSucc (Semiterm.bvar 1) (@HWedge.hWedge _ _ _ Wedge.instHWedge (pi₂Def ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> (![])))) ((unNpairDef i) ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 0) :> (![]))))))) i

instance unNpair_defined {n} (i : Fin n) : 𝚺ᴬ₀-Function₁[V] unNpair i via unNpairDef i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine ⟨?_⟩
    intro v
    cases i using Fin.cases with
    | zero => simp [unNpairDef, unNpair]
    | succ i => simp [unNpairDef, unNpair, (ih i).iff]

@[aesop 10 (rule_sets := [Definability]) safe, simp] instance unNpair_definable {n} (i : Fin n)
    (Γ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]) :
    Γ-Function₁ (unNpair i : V → V) :=
  (unNpair_defined i).to_definable₀

end

lemma nat_cast_pair (n m : ℕ) : ((pair (n) m) : ℕ) = (pair ((↑n : V)) (↑m : V)) := by simp [pair]

lemma nat_pair_eq (m n : ℕ) : (pair (n) m) = Nat.pair n m := by simp [pair, Nat.pair]

lemma coe_pair_eq_pair_coe (n m : ℕ) : (Nat.pair n m : V) = (pair ((↑n : V)) (↑m : V)) := by
  simp [←nat_pair_eq, nat_cast_pair]

end pair

end IOpen

/-! ### Polynomial induction -/

@[elab_as_elim]
lemma polynomial_induction [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] (Γ m) [V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗 Γ m]
    {P : V → Prop} (hP : Γᴬ_[m]-Predicate P)
    (zero : P 0) (even : ∀ x > 0, P x → P (2 * x)) (odd : ∀ x, P x → P (2 * x + 1)) : ∀ x, P x := by
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗 Γ m := inferInstance
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝗢𝗽𝗲𝗻 := models_of_subtheory this
  intro x; induction x using InductionOnHierarchy.order_induction
  · exact Γ
  · exact m
  · exact hP
  case inst => exact inferInstance
  case ind x IH =>
    rcases Arithmetic.zero_le x with (rfl | pos)
    · exact zero
    · have : x / 2 < x := div_lt_of_pos_of_one_lt pos one_lt_two
      rcases even_or_odd' x with (hx | hx)
      · simpa [←hx] using even (x / 2)
          (by by_contra A; simp at A; simp [show x = 0 from by simpa [A] using hx] at pos)
          (IH (x / 2) this)
      · simpa [←hx] using odd (x / 2) (IH (x / 2) this)

@[elab_as_elim] lemma sigma0_polynomial_induction [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] {P : V → Prop}
    (hP : 𝚺ᴬ₀-Predicate P)
    (zero : P 0) (even : ∀ x > 0, P x → P (2 * x)) (odd : ∀ x, P x → P (2 * x + 1)) : ∀ x, P x :=
  polynomial_induction 𝚺 0 (P := P) hP zero even odd

@[elab_as_elim] lemma sigma1_polynomial_induction [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {P : V → Prop}
    (hP : 𝚺ᴬ₁-Predicate P)
    (zero : P 0) (even : ∀ x > 0, P x → P (2 * x)) (odd : ∀ x, P x → P (2 * x + 1)) : ∀ x, P x :=
  polynomial_induction 𝚺 1 (P := P) hP zero even odd

@[elab_as_elim] lemma pi1_polynomial_induction [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    {P : V → Prop} (hP : 𝚷ᴬ₁-Predicate P)
    (zero : P 0) (even : ∀ x > 0, P x → P (2 * x)) (odd : ∀ x, P x → P (2 * x + 1)) : ∀ x, P x :=
  polynomial_induction 𝚷 1 (P := P) hP zero even odd

end FFL.FirstOrder.Arithmetic
end


