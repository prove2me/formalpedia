-- Prove2me | Definitions.hex_10.hex_00.Def_ZF209Chunk06_g2u
-- name    : ZF209Chunk06_g2u
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T04:05:24.995614+00:00
-- url     : https://prove2.me/theorems/1000880d-0c99-561c-9add-109c3574a267
-- title:
--   ZF209Chunk06_g2u
-- statement:
--   ZF209Chunk06_g2u is the sixth chunk in the ZF209 development, following the published ZF209Chunk05_g2t chunk and the ZF209AesopInit prior definition. It continues the argument, importing only the published predecessor chunks.

module

public import Definitions.hex_16.hex_8f.Def_ZF209Chunk05_g2t
public import Definitions.hex_7e.hex_d6.Def_ZF209AesopInit
public import Mathlib.Data.ENat.Basic
public import Aesop
public import Aesop.Frontend.Command
public import Mathlib.Logic.Function.Defs

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
@[expose] public section

section
/-! unit: Foundation.FirstOrder.Syntax.Classical.BoundingHierarchy (from Vendor/Foundation/FirstOrder/Syntax/Classical/BoundingHierarchy.lean) -/


/-!
# Hierarchies over a bounding

`ℬ.Hierarchy Γ s` is the `s`th level of the `Γ` side of the hierarchy using `ℬ` to bound
quantifiers, and `ℬ.PrenexHierarchy Γ s` is its subclass of formulas in prenex normal form.

We may insert bounded quantifiers wherever we like in a `ℬ.Hierarchy Γ s` formula, however
this is not allowed for `ℬ.PrenexHierarchy Γ s` formulas.

## References

- [HP98]
-/

section

namespace FFL.FirstOrder

variable {L : Language}
variable {ξ : Type*} {n m s : ℕ} {Γ Γ' : Polarity}

namespace Bounding

inductive Hierarchy (ℬ : Bounding L) : Polarity → ℕ → {n : ℕ} → Semiformula L ξ n → Prop
  | bounded (Γ : Polarity) (s n : ℕ) {φ : Semiformula L ξ n} :
    ℬ.Closure φ → ℬ.Hierarchy Γ s φ
  | and {Γ : Polarity} {s n : ℕ} {φ ψ : Semiformula L ξ n} :
    ℬ.Hierarchy Γ s φ → ℬ.Hierarchy Γ s ψ → ℬ.Hierarchy Γ s (φ ⋏ ψ)
  | or {Γ : Polarity} {s n : ℕ} {φ ψ : Semiformula L ξ n} :
    ℬ.Hierarchy Γ s φ → ℬ.Hierarchy Γ s ψ → ℬ.Hierarchy Γ s (φ ⋎ ψ)
  | ball {Γ : Polarity} {s n : ℕ} {R : Semiformula.Operator L 2} {φ : Semiformula L ξ (n + 1)}
    {t : Semiterm L ξ (n + 1)} :
    R ∈ ℬ → t.Positive → ℬ.Hierarchy Γ s φ → ℬ.Hierarchy Γ s (∀¹[R.operator ![#0, t]] φ)
  | bexs {Γ : Polarity} {s n : ℕ} {R : Semiformula.Operator L 2} {φ : Semiformula L ξ (n + 1)}
    {t : Semiterm L ξ (n + 1)} :
    R ∈ ℬ → t.Positive → ℬ.Hierarchy Γ s φ → ℬ.Hierarchy Γ s (∃¹[R.operator ![#0, t]] φ)
  | exs {s n : ℕ} {φ : Semiformula L ξ (n + 1)} :
    ℬ.Hierarchy 𝚺 (s + 1) φ → ℬ.Hierarchy 𝚺 (s + 1) (∃¹ φ)
  | all {s n : ℕ} {φ : Semiformula L ξ (n + 1)} :
    ℬ.Hierarchy 𝚷 (s + 1) φ → ℬ.Hierarchy 𝚷 (s + 1) (∀¹ φ)
  | sigma {s n : ℕ} {φ : Semiformula L ξ (n + 1)} :
    ℬ.Hierarchy 𝚷 s φ → ℬ.Hierarchy 𝚺 (s + 1) (∃¹ φ)
  | pi {s n : ℕ} {φ : Semiformula L ξ (n + 1)} :
    ℬ.Hierarchy 𝚺 s φ → ℬ.Hierarchy 𝚷 (s + 1) (∀¹ φ)
  | dummy_sigma {s n : ℕ} {φ : Semiformula L ξ (n + 1)} :
    ℬ.Hierarchy 𝚷 (s + 1) φ → ℬ.Hierarchy 𝚺 (s + 1 + 1) (∀¹ φ)
  | dummy_pi {s n : ℕ} {φ : Semiformula L ξ (n + 1)} :
    ℬ.Hierarchy 𝚺 (s + 1) φ → ℬ.Hierarchy 𝚷 (s + 1 + 1) (∃¹ φ)

namespace Hierarchy

variable {ℬ : Bounding L}

@[simp] lemma verum (Γ s n) : ℬ.Hierarchy Γ s (⊤ : Semiformula L ξ n) :=
  .bounded Γ s n (.verum n)

@[simp] lemma falsum (Γ s n) : ℬ.Hierarchy Γ s (⊥ : Semiformula L ξ n) :=
  .bounded Γ s n (.falsum n)

@[simp] lemma rel (Γ s) {n k} (r : L.Rel k) (v : Fin k → Semiterm L ξ n) :
    ℬ.Hierarchy Γ s (Semiformula.rel r v) :=
  .bounded Γ s n (.rel r v)

@[simp] lemma nrel (Γ s) {n k} (r : L.Rel k) (v : Fin k → Semiterm L ξ n) :
    ℬ.Hierarchy Γ s (Semiformula.nrel r v) :=
  .bounded Γ s n (.nrel r v)

@[simp] lemma and_iff {φ ψ : Semiformula L ξ n} :
    ℬ.Hierarchy Γ s (φ ⋏ ψ) ↔ ℬ.Hierarchy Γ s φ ∧ ℬ.Hierarchy Γ s ψ :=
  ⟨fun
    | .bounded _ _ _ h =>
      ⟨.bounded _ _ _ ((FFL.FirstOrder.Bounding.Closure.and_iff (ℬ := ℬ)).mp h).1,
        .bounded _ _ _ ((FFL.FirstOrder.Bounding.Closure.and_iff (ℬ := ℬ)).mp h).2⟩
    | .and hp hq => ⟨hp, hq⟩,
    fun ⟨hp, hq⟩ => .and hp hq⟩

@[simp] lemma or_iff {φ ψ : Semiformula L ξ n} :
    ℬ.Hierarchy Γ s (φ ⋎ ψ) ↔ ℬ.Hierarchy Γ s φ ∧ ℬ.Hierarchy Γ s ψ :=
  ⟨fun
    | .bounded _ _ _ h =>
      ⟨.bounded _ _ _ ((FFL.FirstOrder.Bounding.Closure.or_iff (ℬ := ℬ)).mp h).1,
        .bounded _ _ _ ((FFL.FirstOrder.Bounding.Closure.or_iff (ℬ := ℬ)).mp h).2⟩
    | .or hp hq => ⟨hp, hq⟩,
    fun ⟨hp, hq⟩ => .or hp hq⟩

@[simp] lemma conj_iff {φ : Fin m → Semiformula L ξ n} :
    ℬ.Hierarchy Γ s (Matrix.conj φ) ↔ ∀ i, ℬ.Hierarchy Γ s (φ i) := by
  induction m <;> simp [Matrix.conj, Matrix.vecTail, Fin.forall_fin_succ, *];

lemma zero_eq_alt {φ : Semiformula L ξ n} :
    ℬ.Hierarchy Γ 0 φ → ℬ.Hierarchy Γ.alt 0 φ := by
  generalize hz : 0 = z;
  rw [eq_comm] at hz;
  intro h;
  induction h <;> try (solve | simp at hz ⊢);
  case bounded h => exact .bounded _ _ _ h;
  case and _ _ ihp ihq => exact .and (ihp hz) (ihq hz);
  case or _ _ ihp ihq => exact .or (ihp hz) (ihq hz);
  case ball hR pos _ ih => exact ball hR pos (ih hz);
  case bexs hR pos _ ih => exact bexs hR pos (ih hz);

lemma pi_zero_iff_sigma_zero {φ : Semiformula L ξ n} :
    ℬ.Hierarchy 𝚷 0 φ ↔ ℬ.Hierarchy 𝚺 0 φ :=
  ⟨zero_eq_alt, zero_eq_alt⟩

lemma zero_iff {Γ Γ'} {φ : Semiformula L ξ n} :
    ℬ.Hierarchy Γ 0 φ ↔ ℬ.Hierarchy Γ' 0 φ := by
  rcases Γ <;> rcases Γ' <;> simp [pi_zero_iff_sigma_zero]

lemma zero_iff_bounded {Γ} {φ : Semiformula L ξ n} :
    ℬ.Hierarchy Γ 0 φ ↔ ℬ.Closure φ :=
  ⟨go, bounded Γ 0 n⟩
where
  go {Γ n} {φ : Semiformula L ξ n} : ℬ.Hierarchy Γ 0 φ → ℬ.Closure φ
    | .bounded _ _ _ h => h
    | .and hp hq => .and (go hp) (go hq)
    | .or hp hq => .or (go hp) (go hq)
    | .ball hR ht hp => .ball hR ht (go hp)
    | .bexs hR ht hp => .bexs hR ht (go hp)

@[simp] lemma alt_zero_iff_zero {φ : Semiformula L ξ n} :
    ℬ.Hierarchy Γ.alt 0 φ ↔ ℬ.Hierarchy Γ 0 φ := by
  rcases Γ <;> simp [pi_zero_iff_sigma_zero]

lemma accum {Γ} {s : ℕ} :
    ∀ {n : ℕ} {φ : Semiformula L ξ n},
      ℬ.Hierarchy Γ s φ → ∀ Γ', ℬ.Hierarchy Γ' (s + 1) φ
  | _, _, bounded _ _ _ h, Γ => bounded Γ _ _ h
  | _, _,      and hp hq, _ => and (hp.accum _) (hq.accum _)
  | _, _,       or hp hq, _ => or (hp.accum _) (hq.accum _)
  | _, _, ball hR pos hp, _ => ball hR pos (hp.accum _)
  | _, _, bexs hR pos hp, _ => bexs hR pos (hp.accum _)
  | _, _,         all hp, Γ => by
    cases Γ
    · exact hp.dummy_sigma
    · exact (hp.accum 𝚷).all
  | _, _,          exs hp, Γ => by
    cases Γ
    · exact (hp.accum 𝚺).exs
    · exact hp.dummy_pi
  | _, _,       sigma hp, Γ => by
    cases Γ
    · exact ((hp.accum 𝚺).accum 𝚺).exs
    · exact (hp.accum 𝚺).dummy_pi
  | _, _,          pi hp, Γ => by
    cases Γ
    · exact (hp.accum 𝚷).dummy_sigma
    · exact ((hp.accum 𝚷).accum 𝚷).all
  | _, _, dummy_sigma hp, Γ => by
    cases Γ
    · exact (hp.accum 𝚷).dummy_sigma
    · exact ((hp.accum 𝚷).accum 𝚷).all
  | _, _,    dummy_pi hp, Γ => by
    cases Γ
    · exact ((hp.accum 𝚺).accum 𝚺).exs
    · exact (hp.accum 𝚺).dummy_pi

lemma strict_mono {Γ s} {φ : Semiformula L ξ n}
    (hp : ℬ.Hierarchy Γ s φ) (Γ') {s'} (h : s < s') : ℬ.Hierarchy Γ' s' φ := by
  have : ∀ d, ℬ.Hierarchy Γ' (s + d + 1) φ := by
    intro d
    induction d with
    | zero => simpa using hp.accum Γ'
    | succ d ih => simpa only [Nat.add_succ, add_zero] using ih.accum _
  simpa [show s + (s' - s.succ) + 1 = s' from by
    simpa [Nat.succ_add] using Nat.add_sub_of_le h] using this (s' - s.succ)

lemma mono {Γ} {s s' : ℕ} {φ : Semiformula L ξ n}
    (hp : ℬ.Hierarchy Γ s φ) (h : s ≤ s') : ℬ.Hierarchy Γ s' φ := by
  rcases Nat.lt_or_eq_of_le h with (lt | rfl)
  · exact hp.strict_mono Γ lt
  · assumption

lemma of_zero {Γ Γ'} {s : ℕ} {φ : Semiformula L ξ n}
    (hp : ℬ.Hierarchy Γ 0 φ) : ℬ.Hierarchy Γ' s φ := by
  rcases Nat.eq_or_lt_of_le (Nat.zero_le s) with (rfl | pos)
  · exact zero_iff.mp hp
  · exact strict_mono hp Γ' pos

lemma neg {φ : Semiformula L ξ n} :
    ℬ.Hierarchy Γ s φ → ℬ.Hierarchy Γ.alt s (∼φ) := by
  intro h;
  induction h <;> try (solve | simp [*]);
  case bounded h => exact .bounded _ _ _ h.neg;
  case bexs hR pos _ ih => simpa only [Semiformula.neg_bexs] using ball hR pos ih;
  case ball hR pos _ ih => simpa only [Semiformula.neg_ball] using bexs hR pos ih;
  case exs ih => exact all ih;
  case all ih => exact exs ih;
  case sigma ih => exact pi ih;
  case pi ih => exact sigma ih;
  case dummy_pi ih => exact dummy_sigma ih;
  case dummy_sigma ih => exact dummy_pi ih;

@[simp] lemma neg_iff {φ : Semiformula L ξ n} :
    ℬ.Hierarchy Γ s (∼φ) ↔ ℬ.Hierarchy Γ.alt s φ := by
  constructor
  · intro h
    simpa using neg h
  · intro h
    simpa using neg h

@[simp] lemma imp_iff {φ ψ : Semiformula L ξ n} :
    ℬ.Hierarchy Γ s (φ 🡒 ψ) ↔
      (ℬ.Hierarchy Γ.alt s φ ∧ ℬ.Hierarchy Γ s ψ) := by
  simp [Semiformula.imp_eq]

@[simp] lemma ball_iff {Γ s n} {R : Semiformula.Operator L 2} {φ : Semiformula L ξ (n + 1)}
    {t : Semiterm L ξ (n + 1)} (hR : R ∈ ℬ) (ht : t.Positive) :
    ℬ.Hierarchy Γ s (∀¹[R.operator ![#0, t]] φ) ↔ ℬ.Hierarchy Γ s φ := by
  constructor;
  · generalize hq : (∀¹[R.operator ![#0, t]] φ) = ψ;
    intro H;
    induction H <;> simp only [FFL.FirstOrder.ball, FFL.FirstOrder.bexs,
      Semiformula.all_inj, Semiformula.imp_inj, reduceCtorEq] at hq;
    case bounded h =>
      rcases hq with rfl;
      exact .bounded _ _ _ ((FFL.FirstOrder.Bounding.Closure.ball_iff (ℬ := ℬ) hR ht).mp h);
    case ball hR' φ t pt hp ih =>
      rcases hq with ⟨_, rfl⟩;
      assumption;
    case all hp ih =>
      rcases hq with rfl;
      exact (imp_iff.mp hp).2;
    case pi s _ _ hp ih =>
      rcases hq with rfl;
      exact (imp_iff.mp hp).2.accum _;
    case dummy_sigma hp _ =>
      rcases hq with rfl;
      exact (imp_iff.mp hp).2.accum _;
  · intro hp
    exact hp.ball hR ht;

@[simp] lemma bexs_iff {Γ s n} {R : Semiformula.Operator L 2} {φ : Semiformula L ξ (n + 1)}
    {t : Semiterm L ξ (n + 1)} (hR : R ∈ ℬ) (ht : t.Positive) :
    ℬ.Hierarchy Γ s (∃¹[R.operator ![#0, t]] φ) ↔ ℬ.Hierarchy Γ s φ := by
  constructor;
  · generalize hq : (∃¹[R.operator ![#0, t]] φ) = ψ;
    intro H;
    induction H <;> simp only [FFL.FirstOrder.ball, FFL.FirstOrder.bexs,
      Semiformula.exs_inj, Semiformula.and_inj, reduceCtorEq] at hq;
    case bounded h =>
      rcases hq with rfl;
      exact .bounded _ _ _ ((FFL.FirstOrder.Bounding.Closure.bexs_iff (ℬ := ℬ) hR ht).mp h);
    case bexs hR' φ t pt hp ih =>
      rcases hq with ⟨_, rfl⟩;
      assumption;
    case exs hp ih =>
      rcases hq with rfl;
      exact (and_iff.mp hp).2;
    case sigma s _ _ hp ih =>
      rcases hq with rfl;
      exact (and_iff.mp hp).2.accum _;
    case dummy_pi hp _ =>
      rcases hq with rfl;
      exact (and_iff.mp hp).2.accum _;
  · intro hp
    exact hp.bexs hR ht;

/-- A formalization-specific induction principle separating the preceding Π level. -/
lemma sigma_succ_induction {s : ℕ} {P : (n : ℕ) → Semiformula L ξ n → Prop}
    (hPi : ∀ n φ, ℬ.Hierarchy 𝚷 s φ → P n φ)
    (hAnd : ∀ n φ ψ,
      ℬ.Hierarchy 𝚺 (s + 1) φ → ℬ.Hierarchy 𝚺 (s + 1) ψ →
      P n φ → P n ψ → P n (φ ⋏ ψ))
    (hOr : ∀ n φ ψ,
      ℬ.Hierarchy 𝚺 (s + 1) φ → ℬ.Hierarchy 𝚺 (s + 1) ψ →
      P n φ → P n ψ → P n (φ ⋎ ψ))
    (hBall : ∀ R ∈ ℬ, ∀ n t φ,
      ℬ.Hierarchy 𝚺 (s + 1) φ → P (n + 1) φ →
      P n (∀¹[R.operator ![#0, Rew.bShift t]] φ))
    (hBexs : ∀ R ∈ ℬ, ∀ n t φ,
      ℬ.Hierarchy 𝚺 (s + 1) φ → P (n + 1) φ →
      P n (∃¹[R.operator ![#0, Rew.bShift t]] φ))
    (hExs : ∀ n φ, ℬ.Hierarchy 𝚺 (s + 1) φ → P (n + 1) φ → P n (∃¹ φ))
    (n φ) : ℬ.Hierarchy 𝚺 (s + 1) φ → P n φ := by
  generalize hΓ : (𝚺 : Polarity) = Γ
  generalize hs : s + 1 = S
  intro h
  induction h with
  | bounded _ _ _ h => exact hPi _ _ (bounded _ _ _ h)
  | ball hR pos hp ih =>
    rcases hΓ with rfl
    rcases hs with rfl
    rcases Rew.positive_iff.mp pos with ⟨t, rfl⟩
    exact hBall _ hR _ t _ hp (ih rfl rfl)
  | bexs hR pos hp ih =>
    rcases hΓ with rfl
    rcases hs with rfl
    rcases Rew.positive_iff.mp pos with ⟨t, rfl⟩
    exact hBexs _ hR _ t _ hp (ih rfl rfl)
  | sigma hp _ =>
    injection hs with hs
    subst hs
    exact hExs _ _ (hp.accum _) (hPi _ _ hp)
  | dummy_sigma hp _ =>
    injection hs with hs
    subst hs
    exact hPi _ _ hp.all
  | and | or | exs => grind
  | all | pi | dummy_pi => simp at hΓ

/-- An auxiliary condition requiring every selected bounding operator to lie in every
  hierarchy level. -/
class Small (ℬ : Bounding L) (ξ : Type*) : Prop where
  operator {R : Semiformula.Operator L 2} (hR : R ∈ ℬ) {n : ℕ} {Γ : Polarity} {s : ℕ}
    (v : Fin 2 → Semiterm L ξ n) : ℬ.Hierarchy Γ s (R.operator v)

attribute [simp] Small.operator

instance smallLT [L.LT] (ξ : Type*) :
    Small ℬ[<, L] ξ where
  operator {R} hR v := by
    change R ∈ ({Semiformula.Operator.LT.lt} : Set (Semiformula.Operator L 2)) at hR
    rcases Set.mem_singleton_iff.mp hR with rfl
    simp [Semiformula.Operator.operator, Semiformula.Operator.LT.sentence_eq]

instance smallMem [L.Mem] (ξ : Type*) :
    Small ℬ[∈, L] ξ where
  operator {R} hR v := by
    change R ∈ ({Semiformula.Operator.Mem.mem} : Set (Semiformula.Operator L 2)) at hR
    rcases Set.mem_singleton_iff.mp hR with rfl
    simp [Semiformula.Operator.operator, Semiformula.Operator.Mem.sentence_eq]

lemma pi_of_pi_all [Small ℬ ξ] {φ : Semiformula L ξ (n + 1)} :
    ℬ.Hierarchy 𝚷 s (∀¹ φ) → ℬ.Hierarchy 𝚷 s φ := by
  intro h;
  cases h;
  case bounded h =>
    cases h;
    case ball R φ t hR ht hp => exact imp_iff.mpr ⟨Small.operator φ _, .bounded _ _ _ hp⟩;
  case ball R φ t hR pt hp => exact imp_iff.mpr ⟨Small.operator φ _, hp⟩;
  case all => assumption;
  case pi hp => exact hp.accum _;

@[simp] lemma all_iff [Small ℬ ξ] {φ : Semiformula L ξ (n + 1)} :
    ℬ.Hierarchy 𝚷 (s + 1) (∀¹ φ) ↔ ℬ.Hierarchy 𝚷 (s + 1) φ :=
  ⟨pi_of_pi_all, all⟩

@[simp] lemma allItr_iff [Small ℬ ξ] {k : ℕ} {φ : Semiformula L ξ (n + k)} :
    ℬ.Hierarchy 𝚷 (s + 1) (∀¹^[k] φ) ↔ ℬ.Hierarchy 𝚷 (s + 1) φ := by
  induction k <;> simp [allItr_succ, *]

lemma sigma_of_sigma_ex [Small ℬ ξ] {φ : Semiformula L ξ (n + 1)} :
    ℬ.Hierarchy 𝚺 s (∃¹ φ) → ℬ.Hierarchy 𝚺 s φ := by
  intro h;
  cases h;
  case bounded h =>
    cases h;
    case bexs R φ t hR ht hp => exact and_iff.mpr ⟨Small.operator φ _, .bounded _ _ _ hp⟩;
  case bexs R φ t hR pt hp => exact and_iff.mpr ⟨Small.operator φ _, hp⟩;
  case exs => assumption;
  case sigma hp => exact hp.accum _;

@[simp] lemma sigma_iff [Small ℬ ξ] {φ : Semiformula L ξ (n + 1)} :
    ℬ.Hierarchy 𝚺 (s + 1) (∃¹ φ) ↔ ℬ.Hierarchy 𝚺 (s + 1) φ :=
  ⟨sigma_of_sigma_ex, exs⟩

@[simp] lemma equal [L.Eq] {t u : Semiterm L ξ n} :
    ℬ.Hierarchy Γ s (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(t), (u)]) := by
  simp [Semiformula.Operator.operator, Matrix.fun_eq_vec_two,
    Semiformula.Operator.Eq.sentence_eq]

@[simp] lemma lt [L.LT] {t u : Semiterm L ξ n} :
    ℬ.Hierarchy Γ s (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(t), (u)]) := by
  simp [Semiformula.Operator.operator, Matrix.fun_eq_vec_two,
    Semiformula.Operator.LT.sentence_eq]

@[simp] lemma le [L.Eq] [L.LT] {t u : Semiterm L ξ n} :
    ℬ.Hierarchy Γ s (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LE.le ![(t), (u)]) := by
  simp [Semiformula.Operator.operator, Matrix.fun_eq_vec_two,
    Semiformula.Operator.Eq.sentence_eq, Semiformula.Operator.LT.sentence_eq,
    Semiformula.Operator.LE.sentence_eq]

@[simp] lemma exsItr_iff [Small ℬ ξ] {k : ℕ} {φ : Semiformula L ξ (n + k)} :
    ℬ.Hierarchy 𝚺 (s + 1) (∃¹^[k] φ) ↔ ℬ.Hierarchy 𝚺 (s + 1) φ := by
  induction k <;> simp [exsItr_succ, *]

lemma rew {ξ₁ ξ₂ : Type*} {n₁ n₂ : ℕ} (ω : Rew L ξ₁ n₁ ξ₂ n₂)
    {φ : Semiformula L ξ₁ n₁} :
    ℬ.Hierarchy Γ s φ → ℬ.Hierarchy Γ s (ω ▹ φ) := by
  intro h;
  induction h generalizing n₂ <;> try (solve | simp [*]);
  case bounded h => exact .bounded _ _ _ (FFL.FirstOrder.Bounding.Closure.rew (ℬ := ℬ) ω h);
  case exs ih => exact (ih ω.q).exs;
  case all ih => exact (ih ω.q).all;
  case sigma ih => exact (ih ω.q).sigma;
  case pi ih => exact (ih ω.q).pi;
  case dummy_pi ih => exact (ih ω.q).dummy_pi;
  case dummy_sigma ih => exact (ih ω.q).dummy_sigma;

@[simp] lemma rew_iff {ξ₁ ξ₂ : Type*} {n₁ n₂ : ℕ} [SymbolLike ℬ ξ₁ ξ₂]
    {ω : Rew L ξ₁ n₁ ξ₂ n₂} {φ : Semiformula L ξ₁ n₁} :
    ℬ.Hierarchy Γ s (ω ▹ φ) ↔ ℬ.Hierarchy Γ s φ := by
  constructor;
  · generalize eq : ω ▹ φ = ψ;
    intro hq;
    induction hq generalizing φ n₁
      <;> try simp only [Semiformula.eq_ball_iff,
        Semiformula.eq_bexs_iff, Semiformula.eq_all_iff,
        Semiformula.eq_exs_iff, Semiformula.eq_and_iff, Semiformula.eq_or_iff,
        exists_and_left] at eq;
    case bounded h =>
      exact .bounded _ _ _ ((FFL.FirstOrder.Bounding.Closure.rew_iff (ℬ := ℬ)).mp (eq.symm ▸ h));
    case and ihp ihq =>
      rcases eq with ⟨φ₁, rfl, φ₂, rfl, rfl⟩;
      simpa using ⟨ihp rfl, ihq rfl⟩;
    case or ihp ihq =>
      rcases eq with ⟨φ₁, rfl, φ₂, rfl, rfl⟩;
      simpa using ⟨ihp rfl, ihq rfl⟩;
    case ball t hR pos _ ih =>
      rcases eq with ⟨χ, hχ, φ, hφ, rfl⟩;
      obtain ⟨u, rfl, hu⟩ := FFL.FirstOrder.Bounding.Closure.operator_preimage (ℬ := ℬ) hR hχ pos;
      exact Hierarchy.ball hR hu (ih hφ);
    case bexs t hR pos _ ih =>
      rcases eq with ⟨χ, hχ, φ, hφ, rfl⟩;
      obtain ⟨u, rfl, hu⟩ := FFL.FirstOrder.Bounding.Closure.operator_preimage (ℬ := ℬ) hR hχ pos;
      exact Hierarchy.bexs hR hu (ih hφ);
    case all ih => rcases eq with ⟨φ, rfl, rfl⟩; exact Hierarchy.all (ih rfl);
    case exs ih => rcases eq with ⟨φ, rfl, rfl⟩; exact Hierarchy.exs (ih rfl);
    case pi ih => rcases eq with ⟨φ, rfl, rfl⟩; exact Hierarchy.pi (ih rfl);
    case sigma ih => rcases eq with ⟨φ, rfl, rfl⟩; exact Hierarchy.sigma (ih rfl);
    case dummy_sigma ih => rcases eq with ⟨φ, rfl, rfl⟩; exact Hierarchy.dummy_sigma (ih rfl);
    case dummy_pi ih => rcases eq with ⟨φ, rfl, rfl⟩; exact Hierarchy.dummy_pi (ih rfl);
  · exact Hierarchy.rew _

lemma exsClosure : {n : ℕ} → {φ : Semiformula L ξ n} →
    ℬ.Hierarchy 𝚺 (s + 1) φ → ℬ.Hierarchy 𝚺 (s + 1) (exsClosure φ)
  | 0, _, hp => hp
  | _ + 1, φ, hp => exsClosure (φ := ∃¹ φ) hp.exs

instance {k : ℕ} : LogicalConnective.AndOrClosed (ℬ.Hierarchy Γ s : Semiformula L ξ k → Prop) where
  verum := verum _ _ _
  falsum := falsum _ _ _
  and := and
  or := or

instance {k : ℕ} : LogicalConnective.Closed (ℬ.Hierarchy Γ 0 : Semiformula L ξ k → Prop) where
  not := by simp
  imply := by simp [Semiformula.imp_eq]; tauto

lemma of_open {φ : Semiformula L ξ n} : φ.Open → ℬ.Hierarchy Γ s φ := by
  induction φ using Semiformula.rec' <;> simp_all;

lemma iff_iff {φ ψ : Semiformula L ξ n} :
    ℬ.Hierarchy Γ s (φ 🡘 ψ) ↔
      (ℬ.Hierarchy Γ s φ ∧ ℬ.Hierarchy Γ.alt s φ ∧
        ℬ.Hierarchy Γ s ψ ∧ ℬ.Hierarchy Γ.alt s ψ) := by
  simp [Semiformula.iff_eq]; tauto

@[simp] lemma iff_iff₀ {φ ψ : Semiformula L ξ n} :
    ℬ.Hierarchy Γ 0 (φ 🡘 ψ) ↔
      (ℬ.Hierarchy Γ 0 φ ∧ ℬ.Hierarchy Γ 0 ψ) := by
  simp [Semiformula.iff_eq]; tauto

lemma remove_forall [Small ℬ ξ] {φ : Semiformula L ξ (n + 1)} :
    ℬ.Hierarchy Γ s (∀¹ φ) → ℬ.Hierarchy Γ s φ := by
  intro h
  rcases h
  case bounded h =>
    cases h;
    case ball R φ t hR ht hp => exact imp_iff.mpr ⟨Small.operator φ _, .bounded _ _ _ hp⟩;
  case ball R φ t hR pt hp =>
    exact imp_iff.mpr ⟨Small.operator φ _, hp⟩
  case all => assumption
  case pi h => exact h.accum _
  case dummy_sigma h => exact h.accum _

lemma remove_exists [Small ℬ ξ] {φ : Semiformula L ξ (n + 1)} :
    ℬ.Hierarchy Γ s (∃¹ φ) → ℬ.Hierarchy Γ s φ := by
  intro h
  rcases h
  case bounded h =>
    cases h;
    case bexs R φ t hR ht hp => exact and_iff.mpr ⟨Small.operator φ _, .bounded _ _ _ hp⟩;
  case bexs R φ t hR pt hp =>
    exact and_iff.mpr ⟨Small.operator φ _, hp⟩
  case exs => assumption
  case sigma h => exact h.accum _
  case dummy_pi h => exact h.accum _

@[simp] lemma padding_iff {Γ s n k} {φ : Semiformula L ξ n} :
    ℬ.Hierarchy Γ s (φ.padding k) ↔ ℬ.Hierarchy Γ s φ := by
  simp only [Semiformula.padding, and_iff, and_iff_left_iff_imp]
  intro h
  induction k <;> simp [List.replicate_succ, *]

@[simp] lemma list_conj₂_iff {Γ s n} {l : List (Semiformula L ξ n)} :
    ℬ.Hierarchy Γ s (⋀l) ↔ ∀ φ ∈ l, ℬ.Hierarchy Γ s φ := by
  match l with
  |          [] => simp
  |         [_] => simp
  | ψ :: χ :: l => simp [list_conj₂_iff (l := χ :: l)]

@[simp] lemma list_disj₂_iff {Γ s n} {l : List (Semiformula L ξ n)} :
    ℬ.Hierarchy Γ s (⋁l) ↔ ∀ φ ∈ l, ℬ.Hierarchy Γ s φ := by
  match l with
  |          [] => simp
  |         [_] => simp
  | ψ :: χ :: l => simp [list_disj₂_iff (l := χ :: l)]

@[simp] lemma list_conj'_iff {Γ s n} {ι : Type*} {l : List ι}
    {φ : ι → Semiformula L ξ n} :
    ℬ.Hierarchy Γ s (l.conj' φ) ↔ ∀ i ∈ l, ℬ.Hierarchy Γ s (φ i) := by
  simp [List.conj']

@[simp] lemma list_disj'_iff {Γ s n} {ι : Type*} {l : List ι}
    {φ : ι → Semiformula L ξ n} :
    ℬ.Hierarchy Γ s (l.disj' φ) ↔ ∀ i ∈ l, ℬ.Hierarchy Γ s (φ i) := by
  simp [List.disj']

@[simp] lemma finset_conj'_iff {Γ s n} {ι : Type*} {t : Finset ι}
    {φ : ι → Semiformula L ξ n} :
    ℬ.Hierarchy Γ s (t.conj' φ) ↔ ∀ i ∈ t, ℬ.Hierarchy Γ s (φ i) := by
  simp [Finset.conj']

@[simp] lemma finset_disj'_iff {Γ s n} {ι : Type*} {t : Finset ι}
    {φ : ι → Semiformula L ξ n} :
    ℬ.Hierarchy Γ s (t.disj' φ) ↔ ∀ i ∈ t, ℬ.Hierarchy Γ s (φ i) := by
  simp [Finset.disj']

@[simp] lemma finset_uconj_iff {Γ s n} {ι : Type*} [Fintype ι]
    {φ : ι → Semiformula L ξ n} :
    ℬ.Hierarchy Γ s (Finset.uconj φ) ↔ ∀ i, ℬ.Hierarchy Γ s (φ i) := by
  simp [Finset.uconj]

@[simp] lemma finset_udisj_iff {Γ s n} {ι : Type*} [Fintype ι]
    {φ : ι → Semiformula L ξ n} :
    ℬ.Hierarchy Γ s (Finset.udisj φ) ↔ ∀ i, ℬ.Hierarchy Γ s (φ i) := by
  simp [Finset.udisj]

lemma sigma₁_induction [Small ℬ ξ]
    {P : (n : ℕ) → Semiformula L ξ n → Prop}
    (hVerum : ∀ n, P n ⊤)
    (hFalsum : ∀ n, P n ⊥)
    (hRel : ∀ n k (r : L.Rel k) (v : Fin k → Semiterm L ξ n), P n (.rel r v))
    (hNRel : ∀ n k (r : L.Rel k) (v : Fin k → Semiterm L ξ n), P n (.nrel r v))
    (hAnd : ∀ n φ ψ, ℬ.Hierarchy 𝚺 1 φ → ℬ.Hierarchy 𝚺 1 ψ → P n φ → P n ψ → P n (φ ⋏ ψ))
    (hOr : ∀ n φ ψ, ℬ.Hierarchy 𝚺 1 φ → ℬ.Hierarchy 𝚺 1 ψ → P n φ → P n ψ → P n (φ ⋎ ψ))
    (hBall : ∀ R (_hR : R ∈ ℬ) n t φ, ℬ.Hierarchy 𝚺 1 φ → P (n + 1) φ →
      P n (∀¹[R.operator ![#0, Rew.bShift t]] φ))
    (hExs : ∀ n φ, ℬ.Hierarchy 𝚺 1 φ → P (n + 1) φ → P n (∃¹ φ))
    (hOperator : ∀ R (_hR : R ∈ ℬ) n t, P (n + 1) (R.operator ![#0, Rew.bShift t]))
    (n φ) : ℬ.Hierarchy 𝚺 1 φ → P n φ
  | Hierarchy.bounded _ _ _ h => by
    rename_i φ₀;
    clear φ₀;
    induction h with
    | verum n => exact hVerum n;
    | falsum n => exact hFalsum n;
    | rel r v => exact hRel _ _ r v;
    | nrel r v => exact hNRel _ _ r v;
    | and hp hq ihp ihq =>
      exact hAnd _ _ _ (.bounded _ _ _ hp) (.bounded _ _ _ hq) ihp ihq;
    | or hp hq ihp ihq =>
      exact hOr _ _ _ (.bounded _ _ _ hp) (.bounded _ _ _ hq) ihp ihq;
    | ball hR ht hp ih =>
      obtain ⟨t, rfl⟩ := Rew.positive_iff.mp ht;
      exact hBall _ hR _ t _ (.bounded _ _ _ hp) ih;
    | bexs hR ht hp ih =>
      obtain ⟨t, rfl⟩ := Rew.positive_iff.mp ht;
      exact hExs _ _ (and_iff.mpr ⟨Small.operator hR _, .bounded _ _ _ hp⟩)
        (hAnd _ _ _ (Small.operator hR _) (.bounded _ _ _ hp) (hOperator _ hR _ t) ih);
  |                 Hierarchy.and hp hq =>
    hAnd _ _ _ hp hq
      (sigma₁_induction hVerum hFalsum hRel hNRel hAnd hOr hBall hExs hOperator _ _ hp)
      (sigma₁_induction hVerum hFalsum hRel hNRel hAnd hOr hBall hExs hOperator _ _ hq)
  |                  Hierarchy.or hp hq =>
    hOr _ _ _ hp hq
      (sigma₁_induction hVerum hFalsum hRel hNRel hAnd hOr hBall hExs hOperator _ _ hp)
      (sigma₁_induction hVerum hFalsum hRel hNRel hAnd hOr hBall hExs hOperator _ _ hq)
  |                Hierarchy.ball hR pt hp => by
    rcases Rew.positive_iff.mp pt with ⟨t, rfl⟩
    exact hBall _ hR _ t _ hp
      (sigma₁_induction hVerum hFalsum hRel hNRel hAnd hOr hBall hExs hOperator _ _ hp)
  |                 Hierarchy.bexs hR pt hp => by
    apply hExs
    · exact and_iff.mpr ⟨Small.operator hR _, hp⟩
    · rcases Rew.positive_iff.mp pt with ⟨t, rfl⟩
      apply hAnd _ _ _ (Small.operator hR _) hp (hOperator _ hR _ t)
        (sigma₁_induction hVerum hFalsum hRel hNRel hAnd hOr hBall hExs hOperator _ _ hp)
  |         Hierarchy.sigma (φ := φ) hp =>
    have : ℬ.Hierarchy 𝚺 1 φ := hp.accum _
    hExs _ _ this
      (sigma₁_induction hVerum hFalsum hRel hNRel hAnd hOr hBall hExs hOperator _ _ this)
  |                    Hierarchy.exs hp =>
    hExs _ _ hp
      (sigma₁_induction hVerum hFalsum hRel hNRel hAnd hOr hBall hExs hOperator _ _ hp)

lemma toPrenex {j : ℕ} {φ : Semiformula L ξ (n + s)}
    (h : ℬ.Hierarchy (Γ.altItr s) j φ) :
    ℬ.Hierarchy Γ (j + s) (φ.toPrenex Γ s) := by
  induction s generalizing n j with
  | zero => simpa using h
  | succ s ih =>
    rw [Polarity.altItr_succ] at h
    change ℬ.Hierarchy Γ (j + (s + 1)) (Polarity.quantItr Γ (s + 1) φ)
    rw [Polarity.quantItr_succ', (show j + (s + 1) = (j + 1) + s by omega)]
    rcases hΓ : Γ.altItr s with _ | _
    · apply ih
      rw [hΓ] at h ⊢
      exact h.sigma
    · apply ih
      rw [hΓ] at h ⊢
      exact h.pi

end Hierarchy

@[simp] lemma Semiformula.hierarchy {ℬ : Bounding L} (φ : ℬ.Semiformula ξ n) :
    ℬ.Hierarchy Γ s φ.val :=
  .bounded Γ s n φ.bounded

/-- A `Γ`-prenex formula of level `s` with a `ℬ`-bounded matrix. -/
structure Prenex (ℬ : Bounding L) (Γ : Polarity) (s : ℕ) (ξ : Type*) (n : ℕ) where
  matrix : ℬ.Semiformula ξ (n + s)

namespace Prenex

variable {ℬ : Bounding L} {ξ₁ ξ₂ : Type*} {n₁ n₂ : ℕ}

@[coe]
def val (φ : ℬ.Prenex Γ s ξ n) : Semiformula L ξ n := φ.matrix.val.toPrenex Γ s

instance : CoeTC (ℬ.Prenex Γ s ξ n) (Semiformula L ξ n) := ⟨val⟩

def neg (φ : ℬ.Prenex Γ s ξ n) : ℬ.Prenex Γ.alt s ξ n := ⟨⟨∼φ.matrix.val, φ.matrix.bounded.neg⟩⟩

instance : HTilde (ℬ.Prenex Γ s ξ n) (ℬ.Prenex Γ.alt s ξ n) := ⟨neg⟩

def rew (φ : ℬ.Prenex Γ s ξ₁ n₁) (ω : Rew L ξ₁ n₁ ξ₂ n₂) : ℬ.Prenex Γ s ξ₂ n₂ :=
  ⟨φ.matrix.rew (ω.qpow s)⟩

def sigma (φ : ℬ.Prenex 𝚷 s ξ (n + 1)) : ℬ.Prenex 𝚺 (s + 1) ξ n :=
  ⟨φ.matrix.rew (Rew.castLE (Nat.succ_add n s).le)⟩

def pi (φ : ℬ.Prenex 𝚺 s ξ (n + 1)) : ℬ.Prenex 𝚷 (s + 1) ξ n :=
  ⟨φ.matrix.rew (Rew.castLE (Nat.succ_add n s).le)⟩

def sigmaInv (φ : ℬ.Prenex 𝚺 (s + 1) ξ n) : ℬ.Prenex 𝚷 s ξ (n + 1) :=
  ⟨φ.matrix.rew (Rew.castLE (Nat.succ_add n s).ge)⟩

def piInv (φ : ℬ.Prenex 𝚷 (s + 1) ξ n) : ℬ.Prenex 𝚺 s ξ (n + 1) :=
  ⟨φ.matrix.rew (Rew.castLE (Nat.succ_add n s).ge)⟩

def altUp (φ : ℬ.Prenex Γ s ξ n) : ℬ.Prenex Γ.alt (s + 1) ξ n := by
  rcases Γ with _ | _;
  · exact (φ.rew Rew.bShift).pi;
  · exact (φ.rew Rew.bShift).sigma;

def ofΔ₀ (φ : ℬ.Semiformula ξ n) : (Γ : Polarity) → (s : ℕ) → ℬ.Prenex Γ s ξ n
  | Γ, 0     => ⟨φ⟩
  | Γ, s + 1 => by simpa using altUp (ofΔ₀ φ Γ.alt s)

def verum : ℬ.Prenex Γ s ξ n := ofΔ₀ ⟨⊤, .verum n⟩ Γ s

def falsum : ℬ.Prenex Γ s ξ n := ofΔ₀ ⟨⊥, .falsum n⟩ Γ s

def rel {k : ℕ} (r : L.Rel k) (v : Fin k → Semiterm L ξ n) : ℬ.Prenex Γ s ξ n :=
  ofΔ₀ ⟨.rel r v, .rel r v⟩ Γ s

def nrel {k : ℕ} (r : L.Rel k) (v : Fin k → Semiterm L ξ n) : ℬ.Prenex Γ s ξ n :=
  ofΔ₀ ⟨.nrel r v, .nrel r v⟩ Γ s

def succ : {Γ : Polarity} → {s n : ℕ} → ℬ.Prenex Γ s ξ n → ℬ.Prenex Γ (s + 1) ξ n
  | Γ, 0,     _, φ => ofΔ₀ φ.matrix Γ 1
  | 𝚺, _ + 1, _, φ => φ.sigmaInv.succ.sigma
  | 𝚷, _ + 1, _, φ => φ.piInv.succ.pi

@[simp, grind .]
lemma val_hierarchy {φ : ℬ.Prenex Γ s ξ n} : ℬ.Hierarchy Γ s φ.val := by
  simpa [val] using Hierarchy.toPrenex (Γ := Γ) (j := 0) φ.matrix.hierarchy;

@[simp, grind .]
lemma val_deltaZero {φ : ℬ.Prenex Γ 0 ξ n} : ℬ.Hierarchy 𝚺 0 φ.val := φ.matrix.hierarchy

@[simp, grind .]
lemma val_neg (φ : ℬ.Prenex Γ s ξ n) : (∼φ).val = ∼φ.val :=
  (Semiformula.neg_toPrenex ..).symm

@[simp, grind .]
lemma val_rew (φ : ℬ.Prenex Γ s ξ₁ n₁) (ω : Rew L ξ₁ n₁ ξ₂ n₂) :
    (φ.rew ω).val = ω ▹ φ.val := by
  simp [val, rew];

@[simp, grind .]
lemma val_sigma {φ : ℬ.Prenex 𝚷 s ξ (n + 1)} : φ.sigma.val = ∃¹ φ.val := by
  simp [val, sigma, Rewriting.quantItr_succ_smul_castLE];

@[simp, grind .]
lemma val_pi {φ : ℬ.Prenex 𝚺 s ξ (n + 1)} : φ.pi.val = ∀¹ φ.val := by
  simp [val, pi, Rewriting.quantItr_succ_smul_castLE];

@[simp, grind .]
lemma val_sigmaInv {φ : ℬ.Prenex 𝚺 (s + 1) ξ n} : φ.val = ∃¹ φ.sigmaInv.val := by
  unfold val sigmaInv;
  rw [Semiformula.val_rew, ← Polarity.quant_sigma, ← Polarity.alt_sigma,
    ← Rewriting.quantItr_succ_smul_castLE, ← TransitiveRewriting.comp_app];
  simp;

@[simp, grind .]
lemma val_piInv {φ : ℬ.Prenex 𝚷 (s + 1) ξ n} : φ.val = ∀¹ φ.piInv.val := by
  unfold val piInv;
  rw [Semiformula.val_rew, ← Polarity.quant_pi, ← Polarity.alt_pi,
    ← Rewriting.quantItr_succ_smul_castLE, ← TransitiveRewriting.comp_app];
  simp;

section models

variable {M : Type*} [Tarski.Structure L M] {f : ξ → M}

lemma models_sigmaInv (φ : ℬ.Prenex 𝚺 (s + 1) ξ n) (e : Fin n → M) :
    Semiformula.Eval e f φ.val ↔ ∃ x, Semiformula.Eval (x :> e) f φ.sigmaInv.val := by
  rw [val_sigmaInv, Semiformula.eval_ex];

lemma models_piInv (φ : ℬ.Prenex 𝚷 (s + 1) ξ n) (e : Fin n → M) :
    Semiformula.Eval e f φ.val ↔ ∀ x, Semiformula.Eval (x :> e) f φ.piInv.val := by
  rw [val_piInv, Semiformula.eval_all];

lemma models_sigma (φ : ℬ.Prenex 𝚷 s ξ (n + 1)) (e : Fin n → M) :
    Semiformula.Eval e f φ.sigma.val ↔ ∃ x, Semiformula.Eval (x :> e) f φ.val := by
  rw [val_sigma, Semiformula.eval_ex];

lemma models_pi (φ : ℬ.Prenex 𝚺 s ξ (n + 1)) (e : Fin n → M) :
    Semiformula.Eval e f φ.pi.val ↔ ∀ x, Semiformula.Eval (x :> e) f φ.val := by
  rw [val_pi, Semiformula.eval_all];

variable [Nonempty M]

lemma models_altUp (φ : ℬ.Prenex Γ s ξ n) (e : Fin n → M) :
    Semiformula.Eval e f φ.altUp.val ↔ Semiformula.Eval e f φ.val := by
  rcases Γ <;> simp [altUp, -val_piInv, -val_sigmaInv];

lemma models_ofΔ₀ (φ : ℬ.Semiformula ξ n) (e : Fin n → M) :
    Semiformula.Eval e f (ofΔ₀ φ Γ s).val ↔ Semiformula.Eval e f φ.val := by
  induction s generalizing Γ with
  | zero => rfl;
  | succ s ih =>
    rcases Γ with _ | _;
    · exact (models_altUp (ofΔ₀ φ 𝚷 s) e).trans ih;
    · exact (models_altUp (ofΔ₀ φ 𝚺 s) e).trans ih;

lemma models_verum (e : Fin n → M) :
    Semiformula.Eval e f (verum : ℬ.Prenex Γ s ξ n).val ↔
      Semiformula.Eval e f (⊤ : Semiformula L ξ n) :=
  models_ofΔ₀ ⟨⊤, .verum n⟩ e

lemma models_falsum (e : Fin n → M) :
    Semiformula.Eval e f (falsum : ℬ.Prenex Γ s ξ n).val ↔
      Semiformula.Eval e f (⊥ : Semiformula L ξ n) :=
  models_ofΔ₀ ⟨⊥, .falsum n⟩ e

lemma models_rel {k} (r : L.Rel k) (v : Fin k → Semiterm L ξ n) (e : Fin n → M) :
    Semiformula.Eval e f (rel r v : ℬ.Prenex Γ s ξ n).val ↔
      Semiformula.Eval e f (Semiformula.rel r v) :=
  models_ofΔ₀ ⟨.rel r v, .rel r v⟩ e

lemma models_nrel {k} (r : L.Rel k) (v : Fin k → Semiterm L ξ n) (e : Fin n → M) :
    Semiformula.Eval e f (nrel r v : ℬ.Prenex Γ s ξ n).val ↔
      Semiformula.Eval e f (Semiformula.nrel r v) :=
  models_ofΔ₀ ⟨.nrel r v, .nrel r v⟩ e

lemma models_succ (φ : ℬ.Prenex Γ s ξ n) (e : Fin n → M) :
    Semiformula.Eval e f φ.succ.val ↔ Semiformula.Eval e f φ.val := by
  induction s generalizing Γ n with
  | zero => exact models_ofΔ₀ φ.matrix e;
  | succ s ih =>
    rcases Γ with _ | _;
    · simp only [succ, models_sigma, ih, models_sigmaInv φ];
    · simp only [succ, models_pi, ih, models_piInv φ];

end models

lemma provable_iff_sigmaInv {T : Theory L} {φ : Semisentence L n} {φ' : ℬ.Prenex 𝚺 (s + 1) Empty n}
    (hφ' : T ⊢ ∀¹* (φ 🡘 φ'.val)) : T ⊢ ∀¹* (φ 🡘 ∃¹ φ'.sigmaInv.val) := φ'.val_sigmaInv ▸ hφ'

lemma provable_iff_piInv {T : Theory L} {φ : Semisentence L n} {φ' : ℬ.Prenex 𝚷 (s + 1) Empty n}
    (hφ' : T ⊢ ∀¹* (φ 🡘 φ'.val)) : T ⊢ ∀¹* (φ 🡘 ∀¹ φ'.piInv.val) := φ'.val_piInv ▸ hφ'

end Prenex

def PrenexHierarchy (ℬ : Bounding L) (Γ : Polarity) (s : ℕ) (φ : Semiformula L ξ n) : Prop :=
  ∃ ψ : ℬ.Prenex Γ s ξ n, φ = ψ.val

@[simp, grind .]
lemma Prenex.val_prenexHierarchy {ℬ : Bounding L} {φ : ℬ.Prenex Γ s ξ n} :
    ℬ.PrenexHierarchy Γ s φ.val := ⟨φ, rfl⟩

namespace PrenexHierarchy

variable {ℬ : Bounding L} {ξ₁ ξ₂ : Type*} {n₁ n₂ : ℕ}

section

variable {φ : Semiformula L ξ n}

lemma zero_iff_bounded : ℬ.PrenexHierarchy Γ 0 φ ↔ ℬ.Closure φ := by
  constructor;
  · rintro ⟨ψ, rfl⟩;
    exact ψ.matrix.bounded;
  · exact fun h ↦ ⟨⟨⟨φ, h⟩⟩, rfl⟩;

lemma zero_iff : ℬ.PrenexHierarchy Γ 0 φ ↔ ℬ.Hierarchy 𝚺 0 φ :=
  zero_iff_bounded.trans Hierarchy.zero_iff_bounded.symm

lemma sigma_succ_iff :
    ℬ.PrenexHierarchy 𝚺 (s + 1) φ ↔ ∃ ψ, ℬ.PrenexHierarchy 𝚷 s ψ ∧ φ = ∃¹ ψ := by
  constructor;
  · rintro ⟨χ, rfl⟩;
    exact ⟨_, χ.sigmaInv.val_prenexHierarchy, χ.val_sigmaInv⟩;
  · rintro ⟨_, ⟨χ, rfl⟩, rfl⟩;
    exact ⟨χ.sigma, χ.val_sigma.symm⟩;

lemma pi_succ_iff :
    ℬ.PrenexHierarchy 𝚷 (s + 1) φ ↔ ∃ ψ, ℬ.PrenexHierarchy 𝚺 s ψ ∧ φ = ∀¹ ψ := by
  constructor;
  · rintro ⟨χ, rfl⟩;
    exact ⟨_, χ.piInv.val_prenexHierarchy, χ.val_piInv⟩;
  · rintro ⟨_, ⟨χ, rfl⟩, rfl⟩;
    exact ⟨χ.pi, χ.val_pi.symm⟩;

lemma hierarchy (h : ℬ.PrenexHierarchy Γ s φ) : ℬ.Hierarchy Γ s φ := by
  obtain ⟨ψ, rfl⟩ := h;
  exact ψ.val_hierarchy;

lemma neg (h : ℬ.PrenexHierarchy Γ s φ) : ℬ.PrenexHierarchy Γ.alt s (∼φ) := by
  obtain ⟨ψ, rfl⟩ := h;
  exact ⟨∼ψ, (Prenex.val_neg ψ).symm⟩;

@[simp] lemma neg_iff : ℬ.PrenexHierarchy Γ s (∼φ) ↔ ℬ.PrenexHierarchy Γ.alt s φ :=
  ⟨fun h ↦ by simpa using h.neg, fun h ↦ by simpa using h.neg⟩

end

lemma exs {φ : Semiformula L ξ (n + 1)} (h : ℬ.PrenexHierarchy 𝚷 s φ) :
    ℬ.PrenexHierarchy 𝚺 (s + 1) (∃¹ φ) := sigma_succ_iff.mpr ⟨φ, h, rfl⟩

lemma all {φ : Semiformula L ξ (n + 1)} (h : ℬ.PrenexHierarchy 𝚺 s φ) :
    ℬ.PrenexHierarchy 𝚷 (s + 1) (∀¹ φ) := pi_succ_iff.mpr ⟨φ, h, rfl⟩

section

variable {φ : Semiformula L ξ₁ n₁}

lemma rew (ω : Rew L ξ₁ n₁ ξ₂ n₂) (h : ℬ.PrenexHierarchy Γ s φ) :
    ℬ.PrenexHierarchy Γ s (ω ▹ φ) := by
  obtain ⟨ψ, rfl⟩ := h;
  exact ⟨ψ.rew ω, (ψ.val_rew ω).symm⟩;

variable [ℬ.SymbolLike ξ₁ ξ₂]

lemma of_rew {ω : Rew L ξ₁ n₁ ξ₂ n₂} (h : ℬ.PrenexHierarchy Γ s (ω ▹ φ)) :
    ℬ.PrenexHierarchy Γ s φ := by
  induction s generalizing Γ n₁ n₂ with
  | zero => exact zero_iff_bounded.mpr (Closure.rew_iff.mp (zero_iff_bounded.mp h));
  | succ s ih =>
    rcases Γ with _ | _;
    · obtain ⟨ψ, hψ, e⟩ := sigma_succ_iff.mp h;
      obtain ⟨φ', rfl, rfl⟩ := (Semiformula.eq_exs_iff _).mp e;
      exact (ih hψ).exs;
    · obtain ⟨ψ, hψ, e⟩ := pi_succ_iff.mp h;
      obtain ⟨φ', rfl, rfl⟩ := (Semiformula.eq_all_iff _).mp e;
      exact (ih hψ).all;

@[simp] lemma rew_iff {ω : Rew L ξ₁ n₁ ξ₂ n₂} :
    ℬ.PrenexHierarchy Γ s (ω ▹ φ) ↔ ℬ.PrenexHierarchy Γ s φ := ⟨of_rew, rew ω⟩

end

section

variable {φ : Semiformula L ξ n}

lemma exists_eval_iff_of_le (h : ℬ.PrenexHierarchy Γ s φ) {s' : ℕ} (hs : s ≤ s') :
    ∃ ψ, ℬ.PrenexHierarchy Γ s' ψ ∧
      ∀ (M : Type*) [Tarski.Structure L M] [Nonempty M] (e : Fin n → M) (f : ξ → M),
        Semiformula.Eval e f φ ↔ Semiformula.Eval e f ψ := by
  induction s', hs using Nat.le_induction with
  | base => exact ⟨φ, h, fun _ _ _ _ _ ↦ Iff.rfl⟩;
  | succ s' _ ih =>
    obtain ⟨_, ⟨χ, rfl⟩, hχ⟩ := ih;
    exact ⟨χ.succ.val, χ.succ.val_prenexHierarchy,
      fun M _ _ e f ↦ (hχ M e f).trans (χ.models_succ e).symm⟩;

lemma exists_eval_iff_of_lt (h : ℬ.PrenexHierarchy Γ s φ) (Γ' : Polarity) {s' : ℕ}
    (hs : s < s') :
    ∃ ψ, ℬ.PrenexHierarchy Γ' s' ψ ∧
      ∀ (M : Type*) [Tarski.Structure L M] [Nonempty M] (e : Fin n → M) (f : ξ → M),
        Semiformula.Eval e f φ ↔ Semiformula.Eval e f ψ := by
  obtain rfl | rfl : Γ' = Γ ∨ Γ' = Γ.alt := by rcases Γ <;> rcases Γ' <;> simp;
  · exact h.exists_eval_iff_of_le hs.le;
  obtain ⟨t, rfl⟩ : ∃ t, s' = t + 1 := ⟨s' - 1, by omega⟩;
  obtain ⟨_, ⟨χ, rfl⟩, hχ⟩ := h.exists_eval_iff_of_le (Nat.le_of_lt_succ hs);
  exact ⟨χ.altUp.val, χ.altUp.val_prenexHierarchy,
    fun M _ _ e f ↦ (hχ M e f).trans (χ.models_altUp e).symm⟩;

lemma exists_eval_iff_of_deltaZero (h : ℬ.Hierarchy 𝚺 0 φ) (Γ : Polarity) (s : ℕ) :
    ∃ ψ, ℬ.PrenexHierarchy Γ s ψ ∧
      ∀ (M : Type*) [Tarski.Structure L M] [Nonempty M] (e : Fin n → M) (f : ξ → M),
        Semiformula.Eval e f φ ↔ Semiformula.Eval e f ψ := by
  have hφ : ℬ.Closure φ := Hierarchy.zero_iff_bounded.mp h;
  exact ⟨_, (Prenex.ofΔ₀ ⟨φ, hφ⟩ Γ s).val_prenexHierarchy,
    fun _ _ _ e _ ↦ (Prenex.models_ofΔ₀ ⟨φ, hφ⟩ e).symm⟩;

end

end PrenexHierarchy

end Bounding

end FFL.FirstOrder

end
end

section
/-! unit: Foundation.FirstOrder.Arithmetic.Basic.Hierarchy (from Vendor/Foundation/FirstOrder/Arithmetic/Basic/Hierarchy.lean) -/


section

namespace FFL.FirstOrder.Bounding.Hierarchy

open FFL.FirstOrder.Arithmetic

variable {L : Language} [L.LT] {ξ : Type*}

lemma arithmetic_ball {Γ s n} {φ : Semiformula L ξ (n + 1)}
    {t : Semiterm L ξ (n + 1)} :
    t.Positive → ℬ[<, L].Hierarchy Γ s φ →
      ℬ[<, L].Hierarchy Γ s (∀¹[(Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(Semiterm.bvar 0), (t)])] φ) :=
  Hierarchy.ball (R := Semiformula.Operator.LT.lt) (by rfl)

lemma arithmetic_bexs {Γ s n} {φ : Semiformula L ξ (n + 1)}
    {t : Semiterm L ξ (n + 1)} :
    t.Positive → ℬ[<, L].Hierarchy Γ s φ →
      ℬ[<, L].Hierarchy Γ s (∃¹[(Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(Semiterm.bvar 0), (t)])] φ) :=
  Hierarchy.bexs (R := Semiformula.Operator.LT.lt) (by rfl)

@[simp] lemma arithmetic_ball_iff {Γ s n} {φ : Semiformula L ξ (n + 1)}
    {t : Semiterm L ξ (n + 1)} (ht : t.Positive) :
    ℬ[<, L].Hierarchy Γ s (∀¹[(Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(Semiterm.bvar 0), (t)])] φ) ↔ ℬ[<, L].Hierarchy Γ s φ :=
  Hierarchy.ball_iff (R := Semiformula.Operator.LT.lt) (by rfl) ht

@[simp] lemma arithmetic_bexs_iff {Γ s n} {φ : Semiformula L ξ (n + 1)}
    {t : Semiterm L ξ (n + 1)} (ht : t.Positive) :
    ℬ[<, L].Hierarchy Γ s (∃¹[(Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(Semiterm.bvar 0), (t)])] φ) ↔ ℬ[<, L].Hierarchy Γ s φ :=
  Hierarchy.bexs_iff (R := Semiformula.Operator.LT.lt) (by rfl) ht

@[simp] lemma arithmetic_ballLT_iff {Γ s n} {φ : Semiformula L ξ (n + 1)}
    {t : Semiterm L ξ n} :
    ℬ[<, L].Hierarchy Γ s (φ.ballLT t) ↔ ℬ[<, L].Hierarchy Γ s φ := by
  simp [Semiformula.ballLT]

@[simp] lemma arithmetic_bexsLT_iff {Γ s n} {φ : Semiformula L ξ (n + 1)}
    {t : Semiterm L ξ n} :
    ℬ[<, L].Hierarchy Γ s (φ.bexsLT t) ↔ ℬ[<, L].Hierarchy Γ s φ := by
  simp [Semiformula.bexsLT]

@[simp] lemma arithmetic_ballLTSucc_iff [L.Zero] [L.One] [L.Add] {Γ s n}
    {φ : Semiformula L ξ (n + 1)} {t : Semiterm L ξ n} :
    ℬ[<, L].Hierarchy Γ s (φ.ballLTSucc t) ↔ ℬ[<, L].Hierarchy Γ s φ := by
  simp [Semiformula.ballLTSucc]

@[simp] lemma arithmetic_bexsLTSucc_iff [L.Zero] [L.One] [L.Add] {Γ s n}
    {φ : Semiformula L ξ (n + 1)} {t : Semiterm L ξ n} :
    ℬ[<, L].Hierarchy Γ s (φ.bexsLTSucc t) ↔ ℬ[<, L].Hierarchy Γ s φ := by
  simp [Semiformula.bexsLTSucc]

section LOR

lemma arithmetic_sigma₁_induction
    {P : (n : ℕ) → ArithmeticSemiformula ξ n → Prop}
    (hVerum : ∀ n, P n ⊤)
    (hFalsum : ∀ n, P n ⊥)
    (hEQ : ∀ n t₁ t₂, P n (.rel Language.Eq.eq ![t₁, t₂]))
    (hNEQ : ∀ n t₁ t₂, P n (.nrel Language.Eq.eq ![t₁, t₂]))
    (hLT : ∀ n t₁ t₂, P n (.rel Language.LT.lt ![t₁, t₂]))
    (hNLT : ∀ n t₁ t₂, P n (.nrel Language.LT.lt ![t₁, t₂]))
    (hAnd : ∀ n φ ψ,
      ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ → ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 ψ →
      P n φ → P n ψ → P n (φ ⋏ ψ))
    (hOr : ∀ n φ ψ,
      ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ → ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 ψ →
      P n φ → P n ψ → P n (φ ⋎ ψ))
    (hBall : ∀ n t φ, ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ → P (n + 1) φ →
      P n (∀¹[(Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(Semiterm.bvar 0), ((Rew.bShift t))])] φ))
    (hExs : ∀ n φ, ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ → P (n + 1) φ → P n (∃¹ φ))
    (n φ) : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ → P n φ :=
  Hierarchy.sigma₁_induction
    (ℬ := ℬ[<, ℒₒᵣ]) (P := P)
    hVerum hFalsum
    (by
      intro n k r v
      cases r
      · change P n (.rel Language.Eq.eq v)
        simpa [←Matrix.fun_eq_vec_two] using hEQ n (v 0) (v 1)
      · change P n (.rel Language.LT.lt v)
        simpa [←Matrix.fun_eq_vec_two] using hLT n (v 0) (v 1))
    (by
      intro n k r v
      cases r
      · change P n (.nrel Language.Eq.eq v)
        simpa [←Matrix.fun_eq_vec_two] using hNEQ n (v 0) (v 1)
      · change P n (.nrel Language.LT.lt v)
        simpa [←Matrix.fun_eq_vec_two] using hNLT n (v 0) (v 1))
    hAnd hOr
    (by
      intro R hR n t φ hφ hp
      obtain rfl := Set.mem_singleton_iff.mp hR
      simpa [Semiformula.Operator.lt_def] using hBall n t φ hφ hp)
    hExs
    (by
      intro R hR n t
      obtain rfl := Set.mem_singleton_iff.mp hR
      simpa [Semiformula.Operator.lt_def] using hLT (n + 1) #0 (Rew.bShift t))
    n φ

lemma arithmetic_sigma₁_induction' {n φ}
    (hp : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ)
    {P : (n : ℕ) → ArithmeticSemiformula ξ n → Prop}
    (hVerum : ∀ n, P n ⊤)
    (hFalsum : ∀ n, P n ⊥)
    (hEQ : ∀ n t₁ t₂, P n (.rel Language.Eq.eq ![t₁, t₂]))
    (hNEQ : ∀ n t₁ t₂, P n (.nrel Language.Eq.eq ![t₁, t₂]))
    (hLT : ∀ n t₁ t₂, P n (.rel Language.LT.lt ![t₁, t₂]))
    (hNLT : ∀ n t₁ t₂, P n (.nrel Language.LT.lt ![t₁, t₂]))
    (hAnd : ∀ n φ ψ,
      ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ → ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 ψ →
      P n φ → P n ψ → P n (φ ⋏ ψ))
    (hOr : ∀ n φ ψ,
      ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ → ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 ψ →
      P n φ → P n ψ → P n (φ ⋎ ψ))
    (hBall : ∀ n t φ, ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ → P (n + 1) φ →
      P n (∀¹[(Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(Semiterm.bvar 0), ((Rew.bShift t))])] φ))
    (hExs : ∀ n φ, ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ → P (n + 1) φ → P n (∃¹ φ)) :
    P n φ :=
  arithmetic_sigma₁_induction hVerum hFalsum hEQ hNEQ hLT hNLT hAnd hOr hBall hExs n φ hp

end LOR

end FFL.FirstOrder.Bounding.Hierarchy

namespace FFL.FirstOrder.Bounding.Closure

open FFL.FirstOrder.Arithmetic

section

variable {ξ : Type*}

lemma arithmetic_induction {P : (n : ℕ) → ArithmeticSemiformula ξ n → Prop}
    (hVerum : ∀ n, P n ⊤)
    (hFalsum : ∀ n, P n ⊥)
    (hEQ : ∀ n t₁ t₂, P n (.rel Language.Eq.eq ![t₁, t₂]))
    (hNEQ : ∀ n t₁ t₂, P n (.nrel Language.Eq.eq ![t₁, t₂]))
    (hLT : ∀ n t₁ t₂, P n (.rel Language.LT.lt ![t₁, t₂]))
    (hNLT : ∀ n t₁ t₂, P n (.nrel Language.LT.lt ![t₁, t₂]))
    (hAnd : ∀ n φ ψ, ℬ[<, ℒₒᵣ].Closure φ → ℬ[<, ℒₒᵣ].Closure ψ →
      P n φ → P n ψ → P n (φ ⋏ ψ))
    (hOr : ∀ n φ ψ, ℬ[<, ℒₒᵣ].Closure φ → ℬ[<, ℒₒᵣ].Closure ψ →
      P n φ → P n ψ → P n (φ ⋎ ψ))
    (hBall : ∀ n t φ, ℬ[<, ℒₒᵣ].Closure φ → P (n + 1) φ →
      P n (∀¹[(Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(Semiterm.bvar 0), ((Rew.bShift t))])] φ))
    (hBex : ∀ n t φ, ℬ[<, ℒₒᵣ].Closure φ → P (n + 1) φ →
      P n (∃¹[(Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(Semiterm.bvar 0), ((Rew.bShift t))])] φ))
    (n φ) : ℬ[<, ℒₒᵣ].Closure φ → P n φ := by
  intro h;
  induction h with
  | verum n => exact hVerum n;
  | falsum n => exact hFalsum n;
  | rel r v =>
    cases r <;> rw [Matrix.fun_eq_vec_two v];
    exacts [hEQ _ _ _, hLT _ _ _];
  | nrel r v =>
    cases r <;> rw [Matrix.fun_eq_vec_two v];
    exacts [hNEQ _ _ _, hNLT _ _ _];
  | and hp hq ihp ihq => exact hAnd _ _ _ hp hq ihp ihq;
  | or hp hq ihp ihq => exact hOr _ _ _ hp hq ihp ihq;
  | ball hR ht hp ih =>
    obtain rfl := Set.mem_singleton_iff.mp hR;
    obtain ⟨t, rfl⟩ := Rew.positive_iff.mp ht;
    exact hBall _ t _ hp ih;
  | bexs hR ht hp ih =>
    obtain rfl := Set.mem_singleton_iff.mp hR;
    obtain ⟨t, rfl⟩ := Rew.positive_iff.mp ht;
    exact hBex _ t _ hp ih;

end

end FFL.FirstOrder.Bounding.Closure

namespace FFL.FirstOrder

abbrev ArithmeticTheory.SoundOnHierarchy (T : ArithmeticTheory) (Γ : Polarity) (k : ℕ) :=
  T.SoundOn (ℬ[<, ℒₒᵣ].Hierarchy Γ k)

lemma ArithmeticTheory.soundOnHierarchy (T : ArithmeticTheory) (Γ : Polarity) (k : ℕ)
    [T.SoundOnHierarchy Γ k] {σ : ArithmeticSentence} :
    T ⊢ σ → ℬ[<, ℒₒᵣ].Hierarchy Γ k σ → ℕ↓[ℒₒᵣ] ⊧ σ := SoundOn.sound

instance (T : ArithmeticTheory) [T.SoundOnHierarchy 𝚺 1] : Entailment.Consistent T :=
  T.consistent_of_sound (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) (by simp)

instance (T : ArithmeticTheory) [T.SoundOnHierarchy 𝚷 2] : Entailment.Consistent T :=
  T.consistent_of_sound (ℬ[<, ℒₒᵣ].Hierarchy 𝚷 2) (by simp)

end FFL.FirstOrder
end

section
/-! unit: Foundation.FirstOrder.Arithmetic.Basic (from Vendor/Foundation/FirstOrder/Arithmetic/Basic.lean) -/

end

section
/-! unit: Foundation.FirstOrder.Arithmetic.R0.Basic (from Vendor/Foundation/FirstOrder/Arithmetic/R0/Basic.lean) -/


section
/-!
# Cobham's theory $\mathsf{R_0}$

-/

noncomputable section

namespace FFL.FirstOrder.Arithmetic

inductive R0 : ArithmeticTheory
  | equal : ∀ φ ∈ 𝗘𝗤 ℒₒᵣ, R0 φ
  | Ω₁ (n m : ℕ) : R0 (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.Operator.Add.add.operator ![(Semiterm.numeral n), (Semiterm.numeral m)]), (Semiterm.numeral (n + m))])
  | Ω₂ (n m : ℕ) : R0 (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.Operator.Mul.mul.operator ![(Semiterm.numeral n), (Semiterm.numeral m)]), (Semiterm.numeral (n * m))])
  | Ω₃ (n : ℕ) : R0 (∀¹ ((Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(Semiterm.bvar 0), (Semiterm.numeral n)]) 🡘 (disjLt (fun i ↦ (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.numeral i)])) n)))

notation "𝗥₀" => R0

namespace R0

instance : 𝗘𝗤 ℒₒᵣ ⪯ 𝗥₀ := Entailment.WeakerThan.ofSubset <| fun φ hp ↦ R0.equal φ hp

instance : ℕ↓[ℒₒᵣ] ⊧* 𝗥₀ := ⟨by
  intro σ h
  rcases h <;> try { simp [models_iff]; done }
  case equal h =>
    have : ℕ↓[ℒₒᵣ] ⊧* (𝗘𝗤 ℒₒᵣ : ArithmeticTheory) := inferInstance
    simpa [models_iff] using models_theory_iff.mp this _ h⟩

end R0

section model

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗥₀]

open Language ORingStructure

lemma numeral_add_numeral (n m : ℕ) : (numeral n : M) + numeral m = numeral (n + m) := by
  simpa [models_iff] using Theory.models M _ (R0.Ω₁ n m)

lemma numeral_mul_numeral (n m : ℕ) : (numeral n : M) * numeral m = numeral (n * m) := by
  simpa [models_iff] using Theory.models M _ (R0.Ω₂ n m)

lemma lt_numeral_iff {x : M} {n : ℕ} : x < numeral n ↔ ∃ i : Fin n, x = numeral i := by
  have := by simpa [models_iff] using Theory.models M _ (R0.Ω₃ n)
  constructor
  · intro hx
    rcases (this x).mp hx with ⟨i, hi, rfl⟩
    exact ⟨⟨i, hi⟩, by simp⟩
  · rintro ⟨i, rfl⟩
    exact (this (numeral i)).mpr ⟨i, by simp, rfl⟩

lemma not_numeral_lt_self (n : ℕ) : ¬(numeral n : M) < numeral n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro h
    rcases lt_numeral_iff.mp h with ⟨i, hi⟩
    exact ih i i.isLt (hi ▸ h)

lemma numeral_ne_numeral_of_ne {n m : ℕ} (h : n ≠ m) : (numeral n : M) ≠ numeral m := by
  rcases Nat.lt_or_gt_of_ne h with hnm | hnm
  · intro he
    exact not_numeral_lt_self n (he ▸ lt_numeral_iff.mpr ⟨⟨n, hnm⟩, by simp⟩)
  · intro he
    exact not_numeral_lt_self m (he ▸ lt_numeral_iff.mpr ⟨⟨m, hnm⟩, by simp⟩)

@[simp] lemma numeral_inj_iff {n m : ℕ} : (numeral n : M) = numeral m ↔ n = m :=
  ⟨by contrapose; exact numeral_ne_numeral_of_ne, by rintro rfl; rfl⟩

@[simp] lemma numeral_lt_numeral_iff {n m : ℕ} : (numeral n : M) < numeral m ↔ n < m :=
  ⟨by contrapose
      intro h H
      rcases lt_numeral_iff.mp H with ⟨i, hi⟩
      rcases numeral_inj_iff.mp hi
      exact (lt_self_iff_false m).mp (lt_of_le_of_lt (Nat.le_of_not_gt h) i.prop),
   fun h ↦ lt_numeral_iff.mpr ⟨⟨n, h⟩, by simp⟩⟩

lemma val_numeral {n : ℕ} {ξ : Type*} (bv : Fin n → ℕ) (fv : ξ → ℕ) (t : ArithmeticSemiterm ξ n) :
    t.val (M := M) (numeral ∘ bv) (numeral ∘ fv) = numeral (t.val bv fv) :=
  match t with
  |                         #_ => by simp
  |                         &_ => by simp
  | .func Language.Zero.zero _ => by simp [Matrix.empty_eq]
  |   .func Language.One.one _ => by simp [Matrix.empty_eq]
  |   .func Language.Add.add v => by
      simp [Semiterm.val_func, val_numeral _ _ (v 0), val_numeral _ _ (v 1), numeral_add_numeral]
  |   .func Language.Mul.mul v => by
      simp [Semiterm.val_func, val_numeral _ _ (v 0), val_numeral _ _ (v 1), numeral_mul_numeral]

lemma bold_sigma_one_completeness {ξ : Type*} {n : ℕ} {φ : ArithmeticSemiformula ξ n}
    (hp : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ) {bv : Fin n → ℕ} {fv : ξ → ℕ} :
    φ.Eval bv fv → φ.Eval (M := M) (numeral ∘ bv) (numeral ∘ fv) := by
  revert bv
  apply Bounding.Hierarchy.arithmetic_sigma₁_induction' hp
  case hVerum => simp
  case hFalsum => simp
  case hEQ => intro n t₁ t₂ e; simp [val_numeral]
  case hNEQ => intro n t₁ t₂ e; simp [val_numeral]
  case hLT => intro n t₁ t₂ e; simp [val_numeral]
  case hNLT => intro n t₁ t₂ e; simp [val_numeral]
  case hAnd => simp; grind
  case hOr => simp; grind
  case hBall =>
    intro n t φ _ ihp bv
    suffices
      (∀ x < t.val bv fv, (φ.Eval (x :> bv) fv)) →
       ∀ x < numeral (t.val bv fv), (φ.Eval (x :> numeral ∘ bv) (numeral ∘ fv)) by
      simpa [val_numeral]
    intro hp x hx
    rcases lt_numeral_iff.mp hx with ⟨x, rfl⟩
    simpa [Matrix.comp_vecCons''] using ihp (hp x (by simp))
  case hExs =>
    simp only [Semiformula.eval_ex, Nat.succ_eq_add_one, forall_exists_index]
    intro n φ _ ihp e x hp
    exact ⟨numeral x, by simpa [Matrix.comp_vecCons''] using ihp hp⟩

lemma R0.model_complete {σ : ArithmeticSentence} (hσ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 σ) :
    ℕ↓[ℒₒᵣ] ⊧ σ → M↓[ℒₒᵣ] ⊧ σ := by
  suffices σ.Evalb (M := ℕ) ![] → σ.Evalb (M := M) ![] by simpa [models_iff]
  intro h
  simpa [Matrix.empty_eq, Empty.eq_elim] using bold_sigma_one_completeness hσ h

variable (M)

lemma nat_extention_sigmaOne {σ : ArithmeticSentence} (hσ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 σ) :
    ℕ↓[ℒₒᵣ] ⊧ σ → M↓[ℒₒᵣ] ⊧ σ := fun h ↦ by
  simpa [Matrix.empty_eq] using R0.model_complete (M := M) hσ h

lemma nat_extention_piOne {σ : ArithmeticSentence} (hσ : ℬ[<, ℒₒᵣ].Hierarchy 𝚷 1 σ) :
    M↓[ℒₒᵣ] ⊧ σ → ℕ↓[ℒₒᵣ] ⊧ σ := by
  contrapose
  simpa using nat_extention_sigmaOne M (σ := ∼σ) (by simpa using hσ)

variable {M}

lemma bold_sigma_one_completeness' {n} {σ : ArithmeticSemisentence n}
    (hσ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 σ) {bv} :
    σ.Evalb (M := ℕ) bv → σ.Evalb (M := M) (numeral ∘ bv) := fun h ↦ by
  simpa [Empty.eq_elim] using
    bold_sigma_one_completeness (M := M) (φ := σ) hσ (fv := Empty.elim) (bv := bv) h

instance consistent : Entailment.Consistent 𝗥₀ :=
  let : ℕ↓[ℒₒᵣ] ⊧* 𝗥₀ := inferInstance
  Sound.consistent_of_satisfiable ⟨_, this⟩

end model

variable {T : ArithmeticTheory} [𝗥₀ ⪯ T]

theorem sigma_one_completeness {σ : ArithmeticSentence}
    (hσ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 σ) :
    ℕ↓[ℒₒᵣ] ⊧ σ → T ⊢ σ := fun H =>
  haveI : 𝗘𝗤 _ ⪯ T := Entailment.WeakerThan.trans (𝓣 := 𝗥₀) inferInstance inferInstance
  complete.{0} _ _ <| fun M _ _ ↦ by
    have : M↓[ℒₒᵣ] ⊧* 𝗥₀ := ModelsTheory.of_provably_subtheory M 𝗥₀ T inferInstance
    exact R0.model_complete hσ H

open Classical in
theorem sigma_one_completeness_iff [T.SoundOnHierarchy 𝚺 1] {σ : ArithmeticSentence}
    (hσ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 σ) :
    ℕ↓[ℒₒᵣ] ⊧ σ ↔ T ⊢ σ :=
  haveI : 𝗥₀ ⪯ T := Entailment.WeakerThan.trans (𝓣 := T) inferInstance inferInstance
  ⟨fun h ↦ sigma_one_completeness hσ h, fun h ↦ T.soundOnHierarchy 𝚺 1 h (by simp [hσ])⟩

/-!
## Unprovable theorems of $\mathsf{R}_0$

$\omega + 1$ (the structure of order type $\omega + 1$) is a models of $\mathsf{R}_0$.
-/

/-! ω + 1 models 𝗥₀ -/
namespace R0.Countermodel

def OmegaAddOne := Option ℕ

namespace OmegaAddOne

instance : NatCast OmegaAddOne := ⟨fun i ↦ .some i⟩

instance (n : ℕ) : OfNat OmegaAddOne n := ⟨.some n⟩

instance : Top OmegaAddOne := ⟨.none⟩

instance : ORingStructure OmegaAddOne where
  add a b :=
    match a, b with
    | .some i, .some j => i + j
    |   .none,       _ => 0
    |       _,   .none => 0
  mul a b :=
    match a, b with
    | .some i, .some j => (i * j)
    |   .none,       _ => 0
    |       _,   .none => 0
  lt a b :=
    match a, b with
    | .some i, .some j => i < j
    |   .none,       _ => False
    | .some _,   .none => True

@[simp] lemma coe_zero : (↑(0 : ℕ) : OmegaAddOne) = 0 := rfl

@[simp] lemma coe_one : (↑(1 : ℕ) : OmegaAddOne) = 1 := rfl

@[simp] lemma coe_add (a b : ℕ) : ↑(a + b) = ((↑a + ↑b) : OmegaAddOne) := rfl

@[simp] lemma coe_mul (a b : ℕ) : ↑(a * b) = ((↑a * ↑b) : OmegaAddOne) := rfl

@[simp] lemma lt_coe_iff (n m : ℕ) : (n : OmegaAddOne) < (m : OmegaAddOne) ↔ n < m := by rfl

@[simp] lemma not_top_lt (n : ℕ) : ¬⊤ < (n : OmegaAddOne) := by rintro ⟨⟩

@[simp] lemma lt_top (n : ℕ) : (n : OmegaAddOne) < ⊤ := by trivial

@[simp] lemma top_add_zero : (⊤ : OmegaAddOne) + 0 = 0 := by rfl

lemma exists_add_zero_ne_self : ∃ x : OmegaAddOne, x + 0 ≠ x :=
  ⟨⊤, by simp⟩

@[simp] lemma numeral_eq (n : ℕ) : (ORingStructure.numeral n : OmegaAddOne) = n :=
  match n with
  |     0 => rfl
  |     1 => rfl
  | n + 2 => by simp [ORingStructure.numeral, numeral_eq (n + 1)]; rfl

@[simp] lemma coe_inj_iff (n m : ℕ) :
    (↑n : OmegaAddOne) = (↑m : OmegaAddOne) ↔ n = m := Option.some_inj

def cases' {P : OmegaAddOne → Sort*}
    (nat : (n : ℕ) → P n)
    (top : P ⊤) : ∀ x : OmegaAddOne, P x
  | .some n => nat n
  |   .none => top

instance : OmegaAddOne↓[ℒₒᵣ] ⊧* 𝗥₀ := ⟨by
  intro σ h
  rcases h
  case equal h =>
    have : OmegaAddOne↓[ℒₒᵣ] ⊧* (𝗘𝗤 _ : ArithmeticTheory) := inferInstance
    exact models_theory_iff.mp this _ h
  case Ω₃ n =>
    suffices ∀ x : OmegaAddOne, x < ↑n ↔ ∃ i < n, x = ↑i by simpa [models_iff]
    intro x
    cases x using cases' <;> simp
  all_goals simp [models_iff]⟩

end OmegaAddOne

end Countermodel

lemma unprovable_addZero : 𝗥₀ ⊬ (∀¹ (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 0), (Semiterm.numeral 0)]), (Semiterm.bvar 0)])) :=
  unprovable_of_countermodel _ (M := Countermodel.OmegaAddOne) <| by
    simpa [notModels_iff] using Countermodel.OmegaAddOne.exists_add_zero_ne_self

end R0

end FFL.FirstOrder.Arithmetic

end
end

section
/-! unit: Foundation.FirstOrder.Arithmetic.Q.Basic (from Vendor/Foundation/FirstOrder/Arithmetic/Q/Basic.lean) -/


section
/-!
# Robinson's theory $\mathsf{Q}$
-/

noncomputable section

namespace FFL.FirstOrder.Arithmetic

inductive RobinsonQ : ArithmeticTheory
  | equal : ∀ φ ∈ 𝗘𝗤 ℒₒᵣ, RobinsonQ φ
  | succNeZero : RobinsonQ (∀¹ (@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 0), (Semiterm.numeral 1)]), (Semiterm.numeral 0)])))
  | succInj : RobinsonQ (∀¹ (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 1), (Semiterm.numeral 1)]), (Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 0), (Semiterm.numeral 1)])]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 1), (Semiterm.bvar 0)]))))
  | zeroOrSucc : RobinsonQ (∀¹ (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.numeral 0)]) (∃¹ (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 1), (Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 0), (Semiterm.numeral 1)])]))))
  | addZero : RobinsonQ (∀¹ (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 0), (Semiterm.numeral 0)]), (Semiterm.bvar 0)]))
  | addSucc : RobinsonQ (∀¹ (∀¹ (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 1), (Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 0), (Semiterm.numeral 1)])]), (Semiterm.Operator.Add.add.operator ![(Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 1), (Semiterm.bvar 0)]), (Semiterm.numeral 1)])])))
  | mulZero : RobinsonQ (∀¹ (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.Operator.Mul.mul.operator ![(Semiterm.bvar 0), (Semiterm.numeral 0)]), (Semiterm.numeral 0)]))
  | mulSucc : RobinsonQ (∀¹ (∀¹ (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.Operator.Mul.mul.operator ![(Semiterm.bvar 1), (Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 0), (Semiterm.numeral 1)])]), (Semiterm.Operator.Add.add.operator ![(Semiterm.Operator.Mul.mul.operator ![(Semiterm.bvar 1), (Semiterm.bvar 0)]), (Semiterm.bvar 1)])])))
  | ltDef : RobinsonQ (∀¹ (∀¹ ((Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(Semiterm.bvar 1), (Semiterm.bvar 0)]) 🡘 (∃¹ (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 2), (Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 0), (Semiterm.numeral 1)])]), (Semiterm.bvar 1)])))))

notation "𝗤" => RobinsonQ

namespace RobinsonQ

open ORingStructure

@[simp] instance : ℕ↓[ℒₒᵣ] ⊧* 𝗤 := ⟨by
  intro σ h
  cases h
  case ltDef =>
    suffices ∀ a b : ℕ, a < b ↔ ∃ c : ℕ, a + (c + 1) = b by
      simpa [models_iff]
    intro a b
    constructor;
    · intro h;
      use (b - a - 1);
      omega;
    · rintro ⟨c, hc⟩;
      simp [←hc];
  case zeroOrSucc =>
    simp [models_iff]
    omega;
  case equal h =>
    suffices σ.Evalb ![] by simpa [models_iff]
    have : ℕ↓[ℒₒᵣ] ⊧* (𝗘𝗤 ℒₒᵣ : ArithmeticTheory) := inferInstance
    exact models_theory_iff.mp this _ h
  repeat case _ => simp [models_iff, add_assoc, mul_add]⟩

instance : 𝗘𝗤 ℒₒᵣ ⪯ 𝗤 := Entailment.WeakerThan.ofSubset <| fun φ hp ↦ equal φ hp

end RobinsonQ

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗤]

@[simp] protected lemma succ_ne_zero : ∀ a : M, a + 1 ≠ 0 := by
  simpa [models_iff] using Theory.models M _ RobinsonQ.succNeZero

lemma succ_inj {a b : M} : a + 1 = b + 1 → a = b := by
  have := by simpa [models_iff] using Theory.models M _ RobinsonQ.succInj
  exact this a b

@[simp] protected lemma add_zero {a : M} : a + 0 = a := by
  have := by simpa [models_iff] using Theory.models M _ RobinsonQ.addZero
  exact this a

protected lemma add_succ (a b : M) : a + (b + 1) = a + b + 1 := by
  have := by simpa [models_iff] using Theory.models M _ RobinsonQ.addSucc
  exact this a b

@[simp] protected lemma mul_zero (a : M) : a * 0 = 0 := by
  have := by simpa [models_iff] using Theory.models M _ RobinsonQ.mulZero
  exact this a

protected lemma mul_succ : ∀ a b : M, a * (b + 1) = a * b + a := by
  simpa [models_iff] using Theory.models M _ RobinsonQ.mulSucc

lemma zero_or_succ (a : M) : a = 0 ∨ ∃ b : M, a = b + 1 := by
  have := by simpa [models_iff] using Theory.models M _ RobinsonQ.zeroOrSucc
  exact this a

lemma exists_succ_of_ne_zero {a : M} (ha : a ≠ 0) : ∃ b : M, a = b + 1 := by
  have := zero_or_succ (a := a);
  tauto;

lemma exists_succ_of_ne_zero' {a : M} (ha : a ≠ 0) : ∃ b : M, b + 1 = a := by
  obtain ⟨b, rfl⟩ := exists_succ_of_ne_zero ha;
  use b;

protected lemma lt_def {a b : M} : a < b ↔ ∃ c : M, a + (c + 1) = b := by
  have := by simpa [models_iff] using Theory.models M _ RobinsonQ.ltDef
  exact this a b

@[simp]
lemma one_ne_zero : (1 : M) ≠ 0 := by
  by_contra h;
  apply Arithmetic.succ_ne_zero (M := M) (a := 0);
  rw [h];
  apply Arithmetic.add_zero;

@[simp]
lemma one_add_zero : (1 : M) + 0 = 1 := by simp;

@[simp]
lemma zero_add_one : (0 : M) + 1 = 1 := by
  obtain ⟨a, ha⟩ := exists_succ_of_ne_zero' (M := M) one_ne_zero;
  convert ha;
  by_contra;
  obtain ⟨b, rfl⟩ := exists_succ_of_ne_zero' (M := M) (a := a) (by tauto);
  apply Arithmetic.succ_ne_zero (M := M) (a := (0 + b));
  apply succ_inj;
  calc
    0 + b + 1 + 1 = 0 + (b + 1) + 1 := by rw [Arithmetic.add_succ (a := 0) (b := b)];
    _             = 0 + (b + 1 + 1) := by rw [Arithmetic.add_succ (a := 0) (b := (b + 1))];
    _             = 0 + 1           := by rw [ha];

lemma succ_inj_zero {a : M} : a + 1 = 1 → a = 0 := by
  nth_rw 2 [←zero_add_one];
  apply succ_inj;

lemma eq_zero_of_eq_add_zero {a b : M} (h : a + b = 0) : a = 0 ∧ b = 0 := by
  set_option push_neg.use_distrib true in contrapose! h;
  rcases h with ha | hb;
  · obtain ⟨c, rfl⟩ := exists_succ_of_ne_zero (M := M) ha;
    by_cases hb0 : b = 0;
    · subst hb0; rwa [Arithmetic.add_zero]
    · obtain ⟨d, rfl⟩ := exists_succ_of_ne_zero (M := M) hb0;
      rw [Arithmetic.add_succ (a := c + 1) (b := d)];
      apply Arithmetic.succ_ne_zero;
  · obtain ⟨c, rfl⟩ := exists_succ_of_ne_zero' (M := M) hb;
    rw [Arithmetic.add_succ];
    simp;


@[simp]
lemma one_mul_one : (1 : M) * 1 = 1 := calc
  (1 : M) * 1 = 1 * (0 + 1) := by simp
  _           = 1 * 0 + 1   := by rw [Arithmetic.mul_succ]
  _           = 1           := by simp

@[simp]
lemma zero_mul_one : (0 : M) * 1 = 0 := calc
   (0 : M) * 1 = 0 * (0 + 1) := by simp
    _          = 0 * 0 + 0   := by rw [Arithmetic.mul_succ]
    _          = 0           := by simp


@[simp]
lemma not_le_zero {a : M} : ¬a < 0 := by
  apply Arithmetic.lt_def.not.mpr;
  push Not;
  intro b;
  calc
    a + (b + 1) = (a + b) + 1 := Arithmetic.add_succ _ _
    _           ≠ 0           := by simp;

lemma lt_of_not_zero {a b : M} (ha : b ≠ 0) : a < a + b := by
  apply Arithmetic.lt_def.mpr;
  obtain ⟨b, rfl⟩ := exists_succ_of_ne_zero (M := M) ha;
  use b;

@[simp]
lemma iff_le_one_eq_zero {a : M} : a < 1 ↔ a = 0 := by
  constructor;
  · rw [Arithmetic.lt_def];
    rintro ⟨b, hb⟩;
    apply eq_zero_of_eq_add_zero (b := b) ?_ |>.1;
    apply succ_inj_zero;
    rwa [Arithmetic.add_succ] at hb;
  · rintro rfl;
    apply Arithmetic.lt_def.mpr;
    use 0;
    simp;

open ORingStructure

@[simp] lemma numeral_zero_add (n : ℕ) : 0 + (numeral n : M) = numeral n := by
  match n with
  |     0 => simp
  |     1 => simp
  | n + 2 => simp [ORingStructure.numeral, Arithmetic.add_succ, numeral_zero_add (n + 1)]

lemma numeral_add_one (n : ℕ) : (numeral n : M) + 1 = numeral (n + 1) := by
  match n with
  |     0 => simp;
  | n + 1 => rfl

lemma numeral_add (n m : ℕ) : (numeral n : M) + numeral m = numeral (n + m) := by
  match m with
  |     0 => simp
  |     1 => simp [numeral_add_one]
  | m + 2 => calc
    (numeral n : M) + (numeral (m + 1) + 1) = (numeral n + numeral (m + 1)) + 1 :=
      Arithmetic.add_succ _ _
    _ = numeral (n + (m + 1)) + 1 := by rw [numeral_add n (m + 1)]
    _ = numeral (n + (m + 2)) := by simp [←add_assoc]; rfl


lemma numeral_zero_mul {n : ℕ} : 0 * (numeral n : M) = 0 := by
  match n with
  |     0 => simp
  |     1 => simp
  | n + 2 => calc
    (0 : M) * numeral (n + 2) = 0 * (numeral (n + 1) + 1) := rfl
    _                         = 0 * numeral (n + 1) + 0   := by rw [Arithmetic.mul_succ]
    _                         = 0                         := by simp [numeral_zero_mul]

lemma numeral_mul_one {n : ℕ} : (numeral n : M) * 1 = numeral n := calc
  (numeral n : M) * 1 = numeral n * (0 + 1)       := by simp
  _                   = numeral n * 0 + numeral n := by rw [Arithmetic.mul_succ]
  _                   = numeral n                 := by simp

lemma numeral_mul {n m : ℕ} : (numeral n : M) * numeral m = numeral (n * m) := by
  match m with
  |     0 => simp
  |     1 => simp [numeral_mul_one]
  | m + 2 => calc
    (numeral n : M) * (numeral (m + 1) + 1) = numeral n * numeral (m + 1) + numeral n := by
      rw [Arithmetic.mul_succ]
    _ = numeral (n * (m + 1)) + numeral n := by rw [numeral_mul]
    _ = numeral (n * (m + 2)) := by simp [numeral_add, mul_add, mul_two, ←add_assoc]

lemma exists_numeral_of_ne_zero {n : ℕ} (h : n ≠ 0) : ∃ m, (numeral n : M) = (numeral (m + 1)) := by
  match n with
  |     0 => contradiction
  |     1 => use 0;
  | n + 2 =>
    obtain ⟨m, hm⟩ := exists_numeral_of_ne_zero (n := n + 1) (by omega);
    use m + 1;
    calc
      numeral (n + 2) = numeral (n + 1 + 1)               := by simp;
                    _ = numeral (n + 1) + numeral 1       := by simp [numeral_add_one];
                    _ = numeral (m + 1) + numeral 1       := by rw [hm];

lemma numeral_zero_succ_ne {n : ℕ} : (numeral 0 : M) ≠ (numeral (n + 1))  := by
  apply Ne.symm;
  simp [←numeral_add];


lemma numeral_succ_inj {n m : ℕ} (h : (numeral (n + 1) : M) = numeral (m + 1)) :
    (numeral n : M) = (numeral m : M) := by
  rw [←numeral_add_one, ←numeral_add_one] at h;
  apply succ_inj h;

lemma numeral_ne_of_ne {n m : ℕ} (h : n ≠ m) : (numeral n : M) ≠ numeral m := by
  match n, m with
  | 0, m =>
    obtain ⟨k, hk⟩ := exists_numeral_of_ne_zero (M := M) h.symm;
    rw [hk];
    exact numeral_zero_succ_ne;
  | n + 1, 0 =>
    apply Ne.symm;
    exact numeral_zero_succ_ne;
  | n + 1, m + 1 =>
    have := numeral_ne_of_ne (n := n) (m := m) (by omega);
    contrapose! this;
    apply numeral_succ_inj this;

lemma numeral_lt_of_lt {n m : ℕ} (h : n < m) : (numeral n : M) < numeral m := by
  apply Arithmetic.lt_def.mpr;
  obtain ⟨k, rfl, hk⟩ := Arithmetic.lt_def.mp h;
  use (numeral k : M);
  calc
    (numeral n + (numeral k + 1) : M) = numeral n + (numeral k + numeral 1) := by simp;
                                    _ = numeral n + (numeral (k + 1))       := by rw [numeral_add];
                                    _ = numeral (n + (k + 1))               := by rw [numeral_add];

lemma numeral_lt_add {n m : ℕ} (hm : m ≠ 0) : (numeral n : M) < numeral n + numeral m := by
  rw [numeral_add];
  apply numeral_lt_of_lt;
  omega;

@[simp]
lemma numeral_lt_succ {n : ℕ} : (numeral n : M) < numeral n + numeral 1 :=
  numeral_lt_add <| by omega;

lemma iff_lt_numeral_exists_numeral {n : ℕ} {x : M} : x < numeral n ↔ ∃ m < n, x = numeral m := by
  match n with
  | 0 => simp;
  | 1 => simp;
  | n + 2 =>
    constructor;
    · intro h;
      obtain ⟨a, ha⟩ := Arithmetic.lt_def.mp h;
      by_cases ha0 : a = 0;
      · subst ha0;
        use n + 1;
        constructor;
        · omega;
        · apply succ_inj;
          have ha' : (x : M) + 1 = numeral (n + 2) := by simpa using ha
          rw [ha', numeral_add_one];
      · obtain ⟨m, hm, rfl⟩ := iff_lt_numeral_exists_numeral (x := x) (n := n + 1) |>.mp <| by
          have ha : x + a = numeral (n + 1) := succ_inj <| by rwa [Arithmetic.add_succ] at ha;
          rw [←ha];
          apply lt_of_not_zero ha0;
        use m;
        constructor;
        · omega;
        · rfl;
    · rintro ⟨m, hm, rfl⟩;
      apply numeral_lt_of_lt;
      exact hm;

namespace R0

instance : M↓[ℒₒᵣ] ⊧* 𝗥₀ := models_theory_iff.mpr <| by
  intro φ h
  rcases h
  case equal h =>
    have : M↓[ℒₒᵣ] ⊧* (𝗘𝗤 ℒₒᵣ : ArithmeticTheory) := inferInstance
    exact models_theory_iff.mp this _ h
  case Ω₁ n m => simp [models_iff, numeral_add]
  case Ω₂ n m => simp [models_iff, numeral_mul]
  case Ω₃ n =>
    suffices ∀ (x : M), x < numeral n ↔ ∃ i < n, x = numeral i by simpa [models_iff];
    apply iff_lt_numeral_exists_numeral;

end R0

instance : 𝗥₀ ⪯ 𝗤 := weakerThan_of_models.{0} _ _ fun _ _ _ ↦ inferInstance

instance : 𝗥₀ ⪱ 𝗤 :=
  Entailment.StrictlyWeakerThan.of_unprovable_provable
    R0.unprovable_addZero (Entailment.by_axm RobinsonQ.addZero)

end FFL.FirstOrder.Arithmetic
end

section
/-! unit: Foundation.FirstOrder.Tarski.Monotone (from Vendor/Foundation/FirstOrder/Tarski/Monotone.lean) -/


/-!
# Structures with monotone function symbols

Term monotonicity follows by structural induction from monotonicity of the interpretations
of function symbols. This elementary closure lemma is specific to the semantic API.
-/

section
namespace FFL.FirstOrder

namespace Tarski.Structure

class Monotone (L : Language) (M : Type*) [LE M] [Tarski.Structure L M] where
  monotone : ∀ {k} (f : L.Func k) (v₁ v₂ : Fin k → M), (∀ i, v₁ i ≤ v₂ i) →
    Tarski.Structure.func f v₁ ≤ Tarski.Structure.func f v₂

namespace Monotone

variable {L : Language} {M : Type*} [LE M] [Tarski.Structure L M] [Monotone L M]

lemma term_monotone {ξ : Type*} {n : ℕ} (t : Semiterm L ξ n)
    {fv₁ fv₂ : Fin n → M} {bv₁ bv₂ : ξ → M}
    (he : ∀ i, fv₁ i ≤ fv₂ i) (hε : ∀ i, bv₁ i ≤ bv₂ i) :
    t.val fv₁ bv₁ ≤ t.val fv₂ bv₂ := by
  induction t <;> simp [*, Semiterm.val_func, Monotone.monotone]

end Monotone

end Tarski.Structure

end FirstOrder

end FFL
end

section
/-! unit: Foundation.FirstOrder.Arithmetic.PeanoMinus.Basic (from Vendor/Foundation/FirstOrder/Arithmetic/PeanoMinus/Basic.lean) -/


section
/-!
# Theory $\mathsf{PA^-}$

-/

namespace FFL.FirstOrder.Arithmetic


namespace PeanoMinus.Axiom

abbrev addZero : ArithmeticSentence := (∀¹ (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 0), (Semiterm.numeral 0)]), (Semiterm.bvar 0)]))
abbrev addAssoc : ArithmeticSentence := (∀¹ (∀¹ (∀¹ (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.Operator.Add.add.operator ![(Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 2), (Semiterm.bvar 1)]), (Semiterm.bvar 0)]), (Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 2), (Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 1), (Semiterm.bvar 0)])])]))))
abbrev addComm : ArithmeticSentence := (∀¹ (∀¹ (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 1), (Semiterm.bvar 0)]), (Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 0), (Semiterm.bvar 1)])])))
abbrev addEqOfLt : ArithmeticSentence := (∀¹ (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(Semiterm.bvar 1), (Semiterm.bvar 0)]) (Semiformula.bexsLTSucc (Semiterm.bvar 0) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 2), (Semiterm.bvar 0)]), (Semiterm.bvar 1)])))))
abbrev zeroLe : ArithmeticSentence := (∀¹ (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LE.le ![(Semiterm.numeral 0), (Semiterm.bvar 0)]))
abbrev zeroLtOne : ArithmeticSentence := (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(Semiterm.numeral 0), (Semiterm.numeral 1)])
abbrev oneLeOfZeroLt : ArithmeticSentence := (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(Semiterm.numeral 0), (Semiterm.bvar 0)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LE.le ![(Semiterm.numeral 1), (Semiterm.bvar 0)])))
abbrev addLtAdd : ArithmeticSentence := (∀¹ (∀¹ (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(Semiterm.bvar 2), (Semiterm.bvar 1)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 2), (Semiterm.bvar 0)]), (Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 1), (Semiterm.bvar 0)])])))))
abbrev mulZero : ArithmeticSentence := (∀¹ (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.Operator.Mul.mul.operator ![(Semiterm.bvar 0), (Semiterm.numeral 0)]), (Semiterm.numeral 0)]))
abbrev mulOne : ArithmeticSentence := (∀¹ (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.Operator.Mul.mul.operator ![(Semiterm.bvar 0), (Semiterm.numeral 1)]), (Semiterm.bvar 0)]))
abbrev mulAssoc : ArithmeticSentence := (∀¹ (∀¹ (∀¹ (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.Operator.Mul.mul.operator ![(Semiterm.Operator.Mul.mul.operator ![(Semiterm.bvar 2), (Semiterm.bvar 1)]), (Semiterm.bvar 0)]), (Semiterm.Operator.Mul.mul.operator ![(Semiterm.bvar 2), (Semiterm.Operator.Mul.mul.operator ![(Semiterm.bvar 1), (Semiterm.bvar 0)])])]))))
abbrev mulComm : ArithmeticSentence := (∀¹ (∀¹ (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.Operator.Mul.mul.operator ![(Semiterm.bvar 1), (Semiterm.bvar 0)]), (Semiterm.Operator.Mul.mul.operator ![(Semiterm.bvar 0), (Semiterm.bvar 1)])])))
abbrev mulLtMul : ArithmeticSentence := (∀¹ (∀¹ (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(Semiterm.bvar 2), (Semiterm.bvar 1)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(Semiterm.numeral 0), (Semiterm.bvar 0)])) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(Semiterm.Operator.Mul.mul.operator ![(Semiterm.bvar 2), (Semiterm.bvar 0)]), (Semiterm.Operator.Mul.mul.operator ![(Semiterm.bvar 1), (Semiterm.bvar 0)])])))))
abbrev distr : ArithmeticSentence := (∀¹ (∀¹ (∀¹ (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.Operator.Mul.mul.operator ![(Semiterm.bvar 2), (Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 1), (Semiterm.bvar 0)])]), (Semiterm.Operator.Add.add.operator ![(Semiterm.Operator.Mul.mul.operator ![(Semiterm.bvar 2), (Semiterm.bvar 1)]), (Semiterm.Operator.Mul.mul.operator ![(Semiterm.bvar 2), (Semiterm.bvar 0)])])]))))
abbrev ltIrrefl : ArithmeticSentence := (∀¹ (@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(Semiterm.bvar 0), (Semiterm.bvar 0)])))
abbrev ltTrans : ArithmeticSentence := (∀¹ (∀¹ (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(Semiterm.bvar 2), (Semiterm.bvar 1)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(Semiterm.bvar 1), (Semiterm.bvar 0)])) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(Semiterm.bvar 2), (Semiterm.bvar 0)])))))
abbrev ltTri : ArithmeticSentence := (∀¹ (∀¹ (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(Semiterm.bvar 1), (Semiterm.bvar 0)]) (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 1), (Semiterm.bvar 0)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(Semiterm.bvar 0), (Semiterm.bvar 1)])))))

end PeanoMinus.Axiom

inductive PeanoMinus : ArithmeticTheory
  | equal         : ∀ φ ∈ 𝗘𝗤 ℒₒᵣ, PeanoMinus φ
  | addZero       : PeanoMinus PeanoMinus.Axiom.addZero
  | addAssoc      : PeanoMinus PeanoMinus.Axiom.addAssoc
  | addComm       : PeanoMinus PeanoMinus.Axiom.addComm
  | addEqOfLt     : PeanoMinus PeanoMinus.Axiom.addEqOfLt
  | zeroLe        : PeanoMinus PeanoMinus.Axiom.zeroLe
  | zeroLtOne     : PeanoMinus PeanoMinus.Axiom.zeroLtOne
  | oneLeOfZeroLt : PeanoMinus PeanoMinus.Axiom.oneLeOfZeroLt
  | addLtAdd      : PeanoMinus PeanoMinus.Axiom.addLtAdd
  | mulZero       : PeanoMinus PeanoMinus.Axiom.mulZero
  | mulOne        : PeanoMinus PeanoMinus.Axiom.mulOne
  | mulAssoc      : PeanoMinus PeanoMinus.Axiom.mulAssoc
  | mulComm       : PeanoMinus PeanoMinus.Axiom.mulComm
  | mulLtMul      : PeanoMinus PeanoMinus.Axiom.mulLtMul
  | distr         : PeanoMinus PeanoMinus.Axiom.distr
  | ltIrrefl      : PeanoMinus PeanoMinus.Axiom.ltIrrefl
  | ltTrans       : PeanoMinus PeanoMinus.Axiom.ltTrans
  | ltTri         : PeanoMinus PeanoMinus.Axiom.ltTri

notation "𝗣𝗔⁻" => PeanoMinus

namespace PeanoMinus

open FirstOrder Arithmetic Language

@[simp] lemma finite : Set.Finite 𝗣𝗔⁻ := by
  have : 𝗣𝗔⁻ =
    𝗘𝗤 ℒₒᵣ ∪
    { Axiom.addZero,
      Axiom.addAssoc,
      Axiom.addComm,
      Axiom.addEqOfLt,
      Axiom.zeroLe,
      Axiom.zeroLtOne,
      Axiom.oneLeOfZeroLt,
      Axiom.addLtAdd,
      Axiom.mulZero,
      Axiom.mulOne,
      Axiom.mulAssoc,
      Axiom.mulComm,
      Axiom.mulLtMul,
      Axiom.distr,
      Axiom.ltIrrefl,
      Axiom.ltTrans,
      Axiom.ltTri } := by
    ext φ; constructor
    · rintro ⟨⟩
      case equal => left; assumption
      case addZero => tauto
      case addAssoc => tauto
      case addComm => tauto
      case addEqOfLt => tauto
      case zeroLe => tauto
      case zeroLtOne => tauto
      case oneLeOfZeroLt => tauto
      case addLtAdd => tauto
      case mulZero => tauto
      case mulOne => tauto
      case mulAssoc => tauto
      case mulComm => tauto
      case mulLtMul => tauto
      case distr => tauto
      case ltIrrefl => tauto
      case ltTrans => tauto
      case ltTri => tauto
    · rintro (h | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl)
      · exact equal _ h
      · exact addZero
      · exact addAssoc
      · exact addComm
      · exact addEqOfLt
      · exact zeroLe
      · exact zeroLtOne
      · exact oneLeOfZeroLt
      · exact addLtAdd
      · exact mulZero
      · exact mulOne
      · exact mulAssoc
      · exact mulComm
      · exact mulLtMul
      · exact distr
      · exact ltIrrefl
      · exact ltTrans
      · exact ltTri
  rw [this]; simp only [Set.finite_union, FirstOrder.Theory.EqAxiom.finite, true_and]
  apply Set.Finite.insert
  apply Set.Finite.insert
  apply Set.Finite.insert
  apply Set.Finite.insert
  apply Set.Finite.insert
  apply Set.Finite.insert
  apply Set.Finite.insert
  apply Set.Finite.insert
  apply Set.Finite.insert
  apply Set.Finite.insert
  apply Set.Finite.insert
  apply Set.Finite.insert
  apply Set.Finite.insert
  apply Set.Finite.insert
  apply Set.Finite.insert
  apply Set.Finite.insert
  apply Set.finite_singleton

lemma equiv_singleton_finiteConj :
    𝗣𝗔⁻ ≊ ({finite.toFinset.conj} : ArithmeticTheory) := by
  have hConj : 𝗣𝗔⁻ ⊢ finite.toFinset.conj :=
    Entailment.FConj_iff_forall_provable.mpr fun {σ} hσ ↦ Entailment.by_axm (by simp_all)
  exact Entailment.Equiv.antisymm_iff.mpr
    ⟨Entailment.WeakerThan.ofAxm! fun {σ} hσ ↦
        Entailment.mdp (Entailment.left_Fconj_intro (by simp_all)) (Entailment.by_axm rfl),
      Entailment.WeakerThan.ofAxm! fun {σ} hσ ↦ by
        rcases hσ with rfl; exact hConj⟩

set_option linter.flexible false in
@[simp] instance : ℕ↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := ⟨by
  intro σ h
  rcases h <;> simp [models_iff, Semiformula.eval_bexsLTSucc]
  case addAssoc => intros; exact add_assoc _ _ _
  case addComm  => intros; exact add_comm _ _
  case mulAssoc => intros; exact mul_assoc _ _ _
  case mulComm  => intros; exact mul_comm _ _
  case addEqOfLt => intro a b h; exact ⟨b - a, by omega, Nat.add_sub_of_le (le_of_lt h)⟩
  case oneLeOfZeroLt => intro n hn; exact hn
  case mulLtMul => intro a b c h hl; exact (mul_lt_mul_iff_left₀ hl).mpr h
  case distr => intros; exact Nat.mul_add _ _ _
  case ltTrans => intro a b c; exact Nat.lt_trans
  case ltTri => intros; exact Nat.lt_trichotomy _ _
  case equal h =>
    have : ℕ↓[ℒₒᵣ] ⊧* (𝗘𝗤 ℒₒᵣ : ArithmeticTheory) := inferInstance
    exact models_theory_iff.mp this _ h⟩

instance : 𝗘𝗤 ℒₒᵣ ⪯ 𝗣𝗔⁻ := Entailment.WeakerThan.ofSubset fun φ hp ↦ PeanoMinus.equal φ hp

end PeanoMinus

variable {M : Type*} [ORingStructure M]

scoped instance : LE M := ⟨fun x y => x = y ∨ x < y⟩

lemma le_def {x y : M} : x ≤ y ↔ x = y ∨ x < y := iff_of_eq rfl

variable [M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]

protected lemma add_zero' : ∀ x : M, x + 0 = x := by
  simpa [models_iff] using Theory.models M _ PeanoMinus.addZero

protected lemma add_assoc : ∀ x y z : M,  (x + y) + z = x + (y + z) := by
  simpa [models_iff] using Theory.models M _ PeanoMinus.addAssoc

protected lemma add_comm : ∀ x y : M,  x + y = y + x := by
  simpa [models_iff] using Theory.models M _ PeanoMinus.addComm

lemma add_eq_of_lt_bounded : ∀ x y : M, x < y → ∃ z < y + 1, x + z = y := by
  simpa [models_iff, Semiformula.eval_bexsLTSucc] using Theory.models M _ PeanoMinus.addEqOfLt

lemma add_eq_of_lt : ∀ x y : M, x < y → ∃ z, x + z = y := fun x y h ↦
  have ⟨z, _, hz⟩ := add_eq_of_lt_bounded x y h
  ⟨z, hz⟩

@[simp] protected lemma zero_le : ∀ x : M, 0 ≤ x := by
  have h := Theory.models M _ PeanoMinus.zeroLe
  simp only [models_iff] at h
  exact h

lemma zero_lt_one : (0 : M) < 1 := by
  simpa [models_iff] using Theory.models M _ PeanoMinus.zeroLtOne

lemma one_le_of_zero_lt : ∀ x : M, 0 < x → 1 ≤ x := by
  have h := Theory.models M _ PeanoMinus.oneLeOfZeroLt
  simp only [models_iff, Semiformula.eval_all, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.Fin1.eq_one,
    Fin.isValue, LogicalConnective.HomClass.map_imply, Semiformula.eval_operator, Matrix.comp₂,
    Semiterm.val_operator, Matrix.comp₀, Tarski.Structure.numeral_eq_numeral,
    ORingStructure.zero_eq_zero, Semiterm.val_bvar, Matrix.cons_val_fin_one,
    Tarski.Structure.lt_iff_lt, Matrix.cons_val_zero, Matrix.cons_val_one,
    ORingStructure.one_eq_one, LogicalConnective.Prop.arrow_eq] at h
  exact h

lemma add_lt_add : ∀ x y z : M, x < y → x + z < y + z := by
  simpa [models_iff] using Theory.models M _ PeanoMinus.addLtAdd

protected lemma mul_zero' : ∀ x : M, x * 0 = 0 := by
  simpa [models_iff] using Theory.models M _ PeanoMinus.mulZero

protected lemma mul_one : ∀ x : M, x * 1 = x := by
  simpa [models_iff] using Theory.models M _ PeanoMinus.mulOne

protected lemma mul_assoc : ∀ x y z : M, (x * y) * z = x * (y * z) := by
  simpa [models_iff] using Theory.models M _ PeanoMinus.mulAssoc

protected lemma mul_comm : ∀ x y : M, x * y = y * x := by
  simpa [models_iff] using Theory.models M _ PeanoMinus.mulComm

lemma mul_lt_mul : ∀ x y z : M, x < y → 0 < z → x * z < y * z := by
  simpa [models_iff] using Theory.models M _ PeanoMinus.mulLtMul

lemma mul_add_distr : ∀ x y z : M, x * (y + z) = x * y + x * z := by
  simpa [models_iff] using Theory.models M _ PeanoMinus.distr

lemma lt_irrefl : ∀ x : M, ¬x < x := by
  simpa [models_iff] using Theory.models M _ PeanoMinus.ltIrrefl

protected lemma lt_trans : ∀ x y z : M, x < y → y < z → x < z := by
  simpa [models_iff] using Theory.models M _ PeanoMinus.ltTrans

lemma lt_tri : ∀ x y : M, x < y ∨ x = y ∨ y < x := by
  simpa [models_iff] using Theory.models M _ PeanoMinus.ltTri

scoped instance : AddCommMonoid M where
  add_assoc := Arithmetic.add_assoc
  zero_add  := fun x ↦ Arithmetic.add_comm x 0 ▸ Arithmetic.add_zero' x
  add_zero  := Arithmetic.add_zero'
  add_comm  := Arithmetic.add_comm
  nsmul := nsmulRec

scoped instance : CommMonoid M where
  mul_assoc := Arithmetic.mul_assoc
  one_mul   := fun x ↦ Arithmetic.mul_comm x 1 ▸ Arithmetic.mul_one x
  mul_one   := Arithmetic.mul_one
  mul_comm  := Arithmetic.mul_comm

noncomputable scoped instance : LinearOrder M where
  le_refl := fun x ↦ Or.inl (by simp)
  le_trans := by
    rintro x y z (rfl | hx) (rfl | hy)
    · simp [le_def]
    · simp [le_def, *]
    · simp [le_def, *]
    · exact Or.inr (Arithmetic.lt_trans _ _ _ hx hy)
  le_antisymm := by
    rintro x y (rfl | hx) <;> try simp
    rintro (rfl | hy) <;> try simp
    exact False.elim <| Arithmetic.lt_irrefl _ <| Arithmetic.lt_trans _ _ _ hx hy
  le_total := by
    intro x y
    rcases Arithmetic.lt_tri x y with (h | rfl | h) <;> simp [*, le_def]
  lt_iff_le_not_ge := fun x y ↦
    ⟨ fun h => ⟨Or.inr h, by
      simp only [le_def]; rintro (rfl | h');
      · exact lt_irrefl y h
      · exact lt_irrefl _ (Arithmetic.lt_trans _ _ _ h h') ⟩,
     by simp only [le_def, not_or, and_imp]
        rintro (rfl | h) <;> simp [*] ⟩
  toDecidableLE := fun _ _ => Classical.dec _

protected lemma zero_mul : ∀ x : M, 0 * x = 0 := fun x => by
  simpa [mul_comm] using Arithmetic.mul_zero' x

scoped instance : CommSemiring M where
  left_distrib := Arithmetic.mul_add_distr
  right_distrib := fun x y z ↦ by simp [mul_comm _ z, mul_add_distr]
  zero_mul := Arithmetic.zero_mul
  mul_zero := Arithmetic.mul_zero'

scoped instance : IsStrictOrderedRing M where
  add_le_add_left := by
    rintro x y (rfl | h) z
    · simp
    · exact Or.inr (add_lt_add x y z h)
  le_of_add_le_add_left := by
    rintro x y z h
    have : y ≤ z ∨ z < y := le_or_gt y z
    rcases this with (hyz | hyz)
    · exact hyz
    · have : x + z < x + y := by simpa [add_comm] using add_lt_add z y x hyz
      exact False.elim (lt_iff_not_ge.mp this h)
  zero_le_one := Or.inr zero_lt_one
  exists_pair_ne := ⟨0, 1, ne_of_lt zero_lt_one⟩
  mul_lt_mul_of_pos_left := by
    intro z hz x y h
    simpa [mul_comm z] using mul_lt_mul x y z h hz
  mul_lt_mul_of_pos_right := by
    intro z hz x y h
    exact mul_lt_mul x y z h hz
scoped instance : CanonicallyOrderedAdd M where
  exists_add_of_le := by
    rintro x y (rfl | h)
    · exact ⟨0, by simp⟩
    · simpa [eq_comm] using add_eq_of_lt x y h
  le_self_add := by intro x y; simp
  le_add_self := by intro x y; simp

scoped instance : IsOrderedAddMonoid M where
  add_le_add_left _ _ h z := (add_le_add_iff_right z).mpr h

lemma numeral_eq_natCast_app : (n : ℕ) → (ORingStructure.numeral n : M) = n
  |     0 => rfl
  |     1 => by simp
  | n + 2 => by
    simp [ORingStructure.numeral, numeral_eq_natCast_app (n + 1), add_assoc, one_add_one_eq_two]

lemma numeral_eq_natCast : (ORingStructure.numeral : ℕ → M) = Nat.cast := by
  ext x; exact numeral_eq_natCast_app x

lemma not_neg (x : M) : ¬x < 0 := by simp

lemma eq_succ_of_pos {x : M} (h : 0 < x) : ∃ y, x = y + 1 := by
  rcases le_iff_exists_add.mp (one_le_of_zero_lt x h) with ⟨y, rfl⟩
  exact ⟨y, add_comm 1 y⟩

lemma le_iff_lt_succ {x y : M} : x ≤ y ↔ x < y + 1 :=
  ⟨by intro h; exact lt_of_le_of_lt h (lt_add_one y),
   fun h => by
    rcases lt_iff_exists_add.mp h with ⟨z, hz, h⟩
    rcases eq_succ_of_pos hz with ⟨z', rfl⟩
    have : y = x + z' := by simpa [←add_assoc] using h
    simp [this]⟩

lemma eq_nat_of_lt_nat : ∀ {n : ℕ} {x : M}, x < n → ∃ m : ℕ, x = m
  |     0, x, hx => by simp_all
  | n + 1, x, hx => by
    have : x ≤ n := by simpa [le_iff_lt_succ] using hx
    rcases this with (rfl | hx)
    · exact ⟨n, rfl⟩
    · exact eq_nat_of_lt_nat hx

lemma eq_nat_of_le_nat {n : ℕ} {x : M} : x ≤ n → ∃ m : ℕ, x = m := fun h ↦ by
  have : x < ↑(n + 1) := by simpa [←le_iff_lt_succ] using h
  exact eq_nat_of_lt_nat this

instance models_R0_of_models_PeanoMinus : M↓[ℒₒᵣ] ⊧* 𝗥₀ := models_theory_iff.mpr <| by
  intro φ h
  rcases h
  case equal h =>
    have : M↓[ℒₒᵣ] ⊧* 𝗘𝗤 ℒₒᵣ := inferInstance
    exact models_theory_iff.mp this _ h
  case Ω₁ n m =>
    simp [models_iff, numeral_eq_natCast]
  case Ω₂ n m =>
    simp [models_iff, numeral_eq_natCast]
  case Ω₃ n =>
    suffices ∀ x : M, x < ↑n ↔ ∃ i < n, x = ↑i by simpa [models_iff, numeral_eq_natCast];
    intro x
    constructor
    · intro hx; rcases eq_nat_of_lt_nat hx with ⟨x, rfl⟩; exact ⟨x, by simpa using hx, by simp⟩
    · rintro ⟨i, hi, rfl⟩; simp [hi]

instance : 𝗥₀ ⪯ 𝗣𝗔⁻ := weakerThan_of_models.{0} _ _ fun _ _ _ ↦ inferInstance

instance models_RobinsonQ_of_models_PeanoMinus : M↓[ℒₒᵣ] ⊧* 𝗤 := models_theory_iff.mpr <| by
  intro φ h
  rcases h
  case equal h =>
    have : M↓[ℒₒᵣ] ⊧* 𝗘𝗤 ℒₒᵣ := inferInstance
    exact models_theory_iff.mp this _ h
  case addSucc h =>
    suffices ∀ a b : M, a + (b + 1) = a + b + 1 by simpa [models_iff];
    simp [add_assoc]
  case mulSucc h =>
    suffices ∀ a b : M, a * (b + 1) = a * b + a by simpa [models_iff];
    intro a b;
    calc
      a * (b + 1) = (a * b) + (a * 1) := by rw [mul_add_distr]
      _           = (a * b) + a       := by rw [mul_one]
  case zeroOrSucc h =>
    suffices ∀ a b : M, a = 0 ∨ ∃ x, a = x + 1 by simpa [models_iff];
    intro a b;
    by_cases h : 0 < a;
    · right; apply eq_succ_of_pos h;
    · left; simpa using h;
  case ltDef h =>
    suffices ∀ a b : M, a < b ↔ ∃ x, a + (x + 1) = b by simpa [models_iff];
    intro a b;
    apply Iff.trans lt_iff_exists_add;
    constructor;
    · rintro ⟨a, ha₁, ha₂⟩;
      obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := eq_succ_of_pos ha₁;
      use b;
      tauto;
    · rintro ⟨a, ha⟩;
      use (a + 1);
      constructor;
      · simp;
      · apply ha.symm;
  all_goals simp [models_iff];

instance : 𝗤 ⪯ 𝗣𝗔⁻ := weakerThan_of_models.{0} _ _ fun _ _ _ ↦ inferInstance

variable {a b c : M}

@[simp] lemma numeral_two_eq_two : (ORingStructure.numeral 2 : M) = 2 := by
  simp [numeral_eq_natCast]

@[simp] lemma numeral_three_eq_three : (ORingStructure.numeral 3 : M) = 3 := by
  simp [numeral_eq_natCast]

@[simp] lemma numeral_four_eq_four : (ORingStructure.numeral 4 : M) = 4 := by
  simp [numeral_eq_natCast]

lemma lt_succ_iff_le {x y : M} : x < y + 1 ↔ x ≤ y := Iff.symm le_iff_lt_succ

lemma lt_iff_succ_le : a < b ↔ a + 1 ≤ b := by simp [le_iff_lt_succ]

lemma succ_le_iff_lt : a + 1 ≤ b ↔ a < b := by simp [le_iff_lt_succ]

lemma pos_iff_one_le : 0 < a ↔ 1 ≤ a := by simp [lt_iff_succ_le]

lemma one_lt_iff_two_le : 1 < a ↔ 2 ≤ a := by simp [lt_iff_succ_le, one_add_one_eq_two]

@[simp] lemma not_nonpos (a : M) : ¬a < 0 := by simp

lemma lt_two_iff_le_one : a < 2 ↔ a ≤ 1 := by
  simp [lt_iff_succ_le,
    show a + 1 ≤ 2 ↔ a ≤ 1 from by
      rw [show (2 : M) = 1 + 1 from one_add_one_eq_two.symm]; exact add_le_add_iff_right 1]

@[simp] lemma lt_one_iff_eq_zero : a < 1 ↔ a = 0 := ⟨by
  intro hx
  have : a ≤ 0 := by exact le_iff_lt_succ.mpr (show a < 0 + 1 from by simpa using hx)
  exact nonpos_iff_eq_zero.mp this,
  by rintro rfl; exact zero_lt_one⟩

lemma le_one_iff_eq_zero_or_one : a ≤ 1 ↔ a = 0 ∨ a = 1 :=
  ⟨by intro h; rcases h with (rfl | ltx)
      · simp
      · simp [show a = 0 from by simpa using ltx],
   by rintro (rfl | rfl) <;> simp⟩

lemma le_two_iff_eq_zero_or_one_or_two : a ≤ 2 ↔ a = 0 ∨ a = 1 ∨ a = 2 :=
  ⟨by intro h; rcases h with (rfl | lt)
      · simp
      · rcases lt_two_iff_le_one.mp lt with (rfl | lt)
        · simp
        · simp [show a = 0 from by simpa using lt],
   by rintro (rfl | rfl | rfl) <;> simp⟩

lemma le_three_iff_eq_zero_or_one_or_two_or_three : a ≤ 3 ↔ a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 :=
  ⟨by intro h; rcases h with (rfl | lt)
      · simp
      · have : a ≤ 2 := by simpa [←le_iff_lt_succ, ←two_add_one_eq_three] using lt
        rcases this with (rfl| lt)
        · simp
        · rcases lt_two_iff_le_one.mp lt with (rfl | lt)
          · simp
          · simp [show a = 0 from by simpa using lt],
   by rintro (rfl | rfl | rfl | rfl) <;> simp [←two_add_one_eq_three]⟩

lemma two_mul_two_eq_four : 2 * 2 = (4 : M) := by
  rw [←one_add_one_eq_two, mul_add, add_mul, mul_one, ←add_assoc,
    one_add_one_eq_two, two_add_one_eq_three, three_add_one_eq_four]

lemma two_pow_two_eq_four : 2 ^ 2 = (4 : M) := by
  simp [sq, two_mul_two_eq_four]

lemma two_pos : (0 : M) < 2 := by exact _root_.two_pos

@[simp] lemma le_mul_self (a : M) : a ≤ a * a := by
  have : 0 ≤ a := Arithmetic.zero_le a
  rcases this with (rfl | pos) <;> simp [*, ←pos_iff_one_le]

@[simp] lemma le_sq (a : M) : a ≤ a ^ 2 := by simp [sq]

@[simp] lemma sq_le_sq : a ^ 2 ≤ b ^ 2 ↔ a ≤ b := by
  simpa [sq] using Iff.symm <| mul_self_le_mul_self_iff (by simp) (by simp)

@[simp] lemma sq_lt_sq : a ^ 2 < b ^ 2 ↔ a < b := by
  simpa [sq] using Iff.symm <| mul_self_lt_mul_self_iff (by simp) (by simp)

lemma le_mul_of_pos_right (h : 0 < b) : a ≤ a * b :=
  le_mul_of_one_le_right (by simp) (pos_iff_one_le.mp h)

lemma le_mul_of_pos_left (h : 0 < b) : a ≤ b * a :=
  le_mul_of_one_le_left (by simp) (pos_iff_one_le.mp h)

@[simp] lemma le_two_mul_left : a ≤ 2 * a := le_mul_of_pos_left (by simp)

lemma lt_mul_of_pos_of_one_lt_right (pos : 0 < a) (h : 1 < b) : a < a * b :=
  _root_.lt_mul_of_one_lt_right pos h

lemma lt_mul_of_pos_of_one_lt_left (pos : 0 < a) (h : 1 < b) : a < b * a :=
  _root_.lt_mul_of_one_lt_left pos h

lemma mul_le_mul_left (h : b ≤ c) : a * b ≤ a * c := mul_le_mul_of_nonneg_left h (by simp)

lemma mul_le_mul_right (h : b ≤ c) : b * a ≤ c * a := mul_le_mul_of_nonneg_right h (by simp)

theorem lt_of_mul_lt_mul_left (h : a * b < a * c) : b < c :=
  lt_of_mul_lt_mul_of_nonneg_left h (by simp)

theorem lt_of_mul_lt_mul_right (h : b * a < c * a) : b < c :=
  lt_of_mul_lt_mul_of_nonneg_right h (by simp)

lemma pow_three (x : M) : x^3 = x * x * x := by rw [← two_add_one_eq_three, pow_add, sq]; simp

lemma pow_four (x : M) : x^4 = x * x * x * x := by
  rw [← three_add_one_eq_four, pow_add, pow_three]; simp

lemma pow_four_eq_sq_sq (x : M) : x^4 = (x^2)^2 := by simp [pow_four, sq, mul_assoc]

scoped instance : CovariantClass M M (· * ·) (· ≤ ·) := ⟨by intro; exact mul_le_mul_left⟩

scoped instance : CovariantClass M M (· + ·) (· ≤ ·) := ⟨by intro; simp⟩

scoped instance : CovariantClass M M (Function.swap (· * ·)) (· ≤ ·) :=
  ⟨by intro; exact mul_le_mul_right⟩

@[simp] lemma one_lt_mul_self_iff {a : M} : 1 < a * a ↔ 1 < a :=
  ⟨(fun h ↦ by push Not at h ⊢; exact mul_le_one' h h).mtr, fun h ↦ one_lt_mul'' h h⟩

@[simp] lemma opos_lt_sq_pos_iff {a : M} : 0 < a^2 ↔ 0 < a := by simp [sq, pos_iff_ne_zero]

@[simp] lemma one_lt_sq_iff {a : M} : 1 < a^2 ↔ 1 < a := by simp [sq]

@[simp] lemma mul_self_eq_one_iff {a : M} : a * a = 1 ↔ a = 1 :=
  not_iff_not.mp (by simp [ne_iff_lt_or_gt])

@[simp] lemma sq_eq_one_iff {a : M} : a^2 = 1 ↔ a = 1 := by simp [sq]

lemma lt_square_of_lt {a : M} (pos : 1 < a) : a < a^2 := by
  rw [sq]; apply lt_mul_self pos

lemma two_mul_le_sq {i : M} (h : 2 ≤ i) : 2 * i ≤ i ^ 2 := by simpa [sq] using mul_le_mul_right h

lemma two_mul_le_sq_add_one (i : M) : 2 * i ≤ i ^ 2 + 1 := by
  rcases Arithmetic.zero_le i with (rfl | pos)
  · simp
  · rcases pos_iff_one_le.mp pos with (rfl | lt)
    · simp [one_add_one_eq_two]
    · exact le_trans (two_mul_le_sq (one_lt_iff_two_le.mp lt)) (by simp)

lemma two_mul_lt_sq {i : M} (h : 2 < i) : 2 * i < i ^ 2 := by
  simpa [sq] using (mul_lt_mul_iff_left₀ (show 0 < i from pos_of_gt h)).mpr h

lemma succ_le_double_of_pos {a : M} (h : 0 < a) : a + 1 ≤ 2 * a := by
  simpa [two_mul] using pos_iff_one_le.mp h

lemma two_mul_add_one_lt_two_mul_of_lt (h : a < b) : 2 * a + 1 < 2 * b := calc
  2 * a + 1 < 2 * (a + 1) := by simp [mul_add]
  _         ≤ 2 * b       := by simp [←lt_iff_succ_le, h]

@[simp] lemma le_add_add_left (a b c : M) : a ≤ a + b + c := by simp [add_assoc]

@[simp] lemma le_add_add_right (a b c : M) : b ≤ a + b + c := by simp [add_right_comm a b c]

lemma add_le_cancel (a : M) : AddLECancellable a := by intro b c; simp

open FirstOrder FirstOrder.Semiterm

@[simp] lemma val_npow (k : ℕ) (a : M) :
    (Operator.npow ℒₒᵣ k).val ![a] = a ^ k := by
  induction k
  case zero =>
    simp [Operator.npow_zero, Operator.val_comp, Matrix.empty_eq]
  case succ k IH =>
    simp [Operator.npow_succ, Operator.val_comp]
    simp [pow_succ, IH]

instance : Tarski.Structure.Monotone ℒₒᵣ M := ⟨
  fun {k} f v₁ v₂ h ↦
  match k, f with
  | 0, Language.Zero.zero => by rfl
  | 0,   Language.One.one => by rfl
  | 2,   Language.Add.add => add_le_add (h 0) (h 1)
  | 2,   Language.Mul.mul => mul_le_mul (h 0) (h 1) (by simp) (by simp)⟩

@[simp] lemma zero_ne_add_one (x : M) : 0 ≠ x + (1 : M) := ne_of_lt (by simp)

@[simp] lemma nat_cast_inj {n m : ℕ} : (n : M) = (m : M) ↔ n = m := by
  induction n with
  | zero => cases m <;> simp
  | succ n ih => cases m <;> simp

@[simp] lemma coe_coe_lt {n m : ℕ} : (n : M) < (m : M) ↔ n < m := by
  induction n with
  | zero => cases m <;> simp
  | succ n ih => cases m <;> simp

lemma coe_add_one (x : ℕ) : ((x + 1 : ℕ) : M) = (x : M) + 1 := by simp

lemma eq_fin_of_lt_nat {n : ℕ} {x : M} (hx : x < (n : M)) : ∃ i : Fin n, x = i := by
  rcases eq_nat_of_lt_nat hx with ⟨x, rfl⟩
  exact ⟨⟨x, by simpa using hx⟩, by simp⟩

@[simp] lemma eval_ballLTSucc' {ξ : Type*} {n : ℕ} {t : ArithmeticSemiterm ξ n}
    {φ : ArithmeticSemiformula ξ (n + 1)} {e : Fin n → M} {ε : ξ → M} :
    (φ.ballLTSucc t).Eval e ε ↔ ∀ x ≤ t.val (M := M) e ε, φ.Eval (x :> e) ε := by
  simp [Semiformula.eval_ballLTSucc, lt_succ_iff_le]

@[simp] lemma eval_bexsLTSucc' {ξ : Type*} {n : ℕ} {t : ArithmeticSemiterm ξ n}
    {φ : ArithmeticSemiformula ξ (n + 1)} {e : Fin n → M} {ε : ξ → M} :
    (φ.bexsLTSucc t).Eval e ε ↔ ∃ x ≤ t.val (M := M) e ε, φ.Eval (x :> e) ε := by
  simp [Semiformula.eval_bexsLTSucc, lt_succ_iff_le]

variable (M)

abbrev natCast : NatCast M := inferInstance

variable {M}

@[simp] lemma natCast_nat (n : ℕ) : @Nat.cast ℕ (natCast ℕ) n = n := by
  induction n
  · rfl
  · unfold natCast; rw [coe_add_one]; simp [*]

variable {T : ArithmeticTheory} [𝗣𝗔⁻ ⪯ T]

instance : 𝗥₀ ⪱ 𝗣𝗔⁻ :=
  Entailment.StrictlyWeakerThan.of_unprovable_provable
    R0.unprovable_addZero (Entailment.by_axm PeanoMinus.addZero)

instance (M : Type*) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] : M↓[ℒₒᵣ] ⊧* 𝗥₀ :=
  models_of_subtheory (U := 𝗣𝗔⁻) inferInstance

end FFL.FirstOrder.Arithmetic
end

section
/-! unit: Foundation.FirstOrder.Tarski.AesopInit (from Vendor/Foundation/FirstOrder/Tarski/AesopInit.lean) -/


end

section
/-! unit: Foundation.Vorspiel.Graph (from Vendor/Foundation/Vorspiel/Graph.lean) -/


section

namespace Function

variable {k} {σ α β γ δ ε : Sort*}

def Graphᵥ (f : (Fin k → α) → α) : (Fin (k + 1) → α) → Prop := fun v ↦ v 0 = f (v ·.succ)

def Graph (f : α → σ) : σ → α → Prop := fun y x ↦ y = f x

def Graph₂ (f : α → β → σ) : σ → α → β → Prop := fun y x₁ x₂ ↦ y = f x₁ x₂

def Graph₃ (f : α → β → γ → σ) : σ → α → β → γ → Prop := fun y x₁ x₂ x₃ ↦ y = f x₁ x₂ x₃

def Graph₄ (f : α → β → γ → δ → σ) : σ → α → β → γ → δ → Prop :=
  fun y x₁ x₂ x₃ x₄ ↦ y = f x₁ x₂ x₃ x₄

def Graph₅ (f : α → β → γ → δ → ε → σ) : σ → α → β → γ → δ → ε → Prop :=
  fun y x₁ x₂ x₃ x₄ x₅ ↦ y = f x₁ x₂ x₃ x₄ x₅

lemma Graph.eq {f : α → σ} {y x} (h : Graph f y x) : f x = y := h.symm

lemma Graph.iff_left (f : α → σ) {y x} : f x = y ↔ Graph f y x := by simp [Graph, eq_comm]

lemma Graph.iff_right (f : α → σ) {y x} : y = f x ↔ Graph f y x := by simp [Graph]

lemma Graph₂.eq {f : α → β → σ} {y x₁ x₂} (h : Graph₂ f y x₁ x₂) : f x₁ x₂ = y := h.symm

lemma Graph₂.iff_left (f : α → β → σ) {y x₁ x₂} : f x₁ x₂ = y ↔ Graph₂ f y x₁ x₂ := by
  simp [Graph₂, eq_comm]

lemma Graph₂.iff_right (f : α → β → σ) {y x₁ x₂} : y = f x₁ x₂ ↔ Graph₂ f y x₁ x₂ := by
  simp [Graph₂]

lemma Graph₃.eq {f : α → β → γ → σ} {y x₁ x₂ x₃} (h : Graph₃ f y x₁ x₂ x₃) :
    f x₁ x₂ x₃ = y := h.symm

lemma Graph₃.iff_left (f : α → β → γ → σ) {y x₁ x₂ x₃} :
    f x₁ x₂ x₃ = y ↔ Graph₃ f y x₁ x₂ x₃ := by
  simp [Graph₃, eq_comm]

lemma Graph₃.iff_right (f : α → β → γ → σ) {y x₁ x₂ x₃} :
    y = f x₁ x₂ x₃ ↔ Graph₃ f y x₁ x₂ x₃ := by
  simp [Graph₃]

end Function

end
end

section
/-! unit: Foundation.FirstOrder.Tarski.Definability (from Vendor/Foundation/FirstOrder/Tarski/Definability.lean) -/


section
set_option autoImplicit true

/-!
# Relations and functions defined by a first-order formula (with parameter)
-/

namespace FFL.FirstOrder

variable {L : Language} {M : Type*} [Tarski.Structure L M]

abbrev IsDefinedBy (R : (Fin k → M) → Prop) (φ : Semisentence L k) : Prop :=
  ∀ v, φ.Evalb v ↔ R v

class Defined (R : outParam ((Fin k → M) → Prop)) (φ : Semisentence L k) : Prop where
  iff : IsDefinedBy R φ

/--
The relation `R` is definable by a formula `φ` with parameters over the domain `M`.
Here, the free variables of `φ` are indexed by the type `M`, so that `φ` may contain finitely many
parameters, which are interpreted by using `id : M → M` for the valuation of free variables.
-/
abbrev IsDefinedByWithParam (R : (Fin k → M) → Prop) (φ : Semiformula L M k) : Prop :=
  ∀ v, φ.Eval v id ↔ R v

@[simp] lemma Defined.eval_iff {R : (Fin k → M) → Prop} {φ : Semisentence L k}
    [h : Defined R φ] (v) :
    φ.Evalb v ↔ R v := h.iff v

lemma IsDefinedByWithParam.iff {R : (Fin k → M) → Prop} {φ : Semiformula L M k}
    (h : IsDefinedByWithParam R φ) (v) :
    φ.Eval v id ↔ R v := h v

abbrev DefinedFunction (f : (Fin k → M) → M) (φ : Semisentence L (k + 1)) : Prop :=
  Defined (fun v ↦ v 0 = f (v ·.succ)) φ

abbrev DefinedPred (P : M → Prop) (φ : Semisentence L 1) : Prop :=
  Defined (fun v ↦ P (v 0)) φ

abbrev DefinedRel (R : M → M → Prop) (φ : Semisentence L 2) : Prop :=
  Defined (fun v ↦ R (v 0) (v 1)) φ

abbrev DefinedRel₃ (R : M → M → M → Prop) (φ : Semisentence L 3) : Prop :=
  Defined (fun v ↦ R (v 0) (v 1) (v 2)) φ

abbrev DefinedRel₄ (R : M → M → M → M → Prop) (φ : Semisentence L 4) : Prop :=
  Defined (fun v ↦ R (v 0) (v 1) (v 2) (v 3)) φ

abbrev DefinedFunction₀ (c : M) (φ : Semisentence L 1) : Prop :=
  DefinedFunction (fun _ => c) φ

abbrev DefinedFunction₁ (f : M → M) (φ : Semisentence L 2) : Prop :=
  DefinedFunction (fun v ↦ f (v 0)) φ

abbrev DefinedFunction₂ (f : M → M → M) (φ : Semisentence L 3) : Prop :=
  DefinedFunction (fun v ↦ f (v 0) (v 1)) φ

abbrev DefinedFunction₃ (f : M → M → M → M) (φ : Semisentence L 4) : Prop :=
  DefinedFunction (fun v ↦ f (v 0) (v 1) (v 2)) φ

abbrev DefinedFunction₄ (f : M → M → M → M → M) (φ : Semisentence L 5) : Prop :=
  DefinedFunction (fun v ↦ f (v 0) (v 1) (v 2) (v 3)) φ

abbrev DefinedFunction₅ (f : M → M → M → M → M → M) (φ : Semisentence L 6) : Prop :=
  DefinedFunction (fun v ↦ f (v 0) (v 1) (v 2) (v 3) (v 4)) φ

notation K "-relation " P " via " φ => DefinedRel (L := K) P φ

notation K "-relation₃ " P " via " φ => DefinedRel₃ (L := K) P φ

notation K "-relation₄ " P " via " φ => DefinedRel₄ (L := K) P φ

notation K "-function₀ " c " via " φ => DefinedFunction₀ (L := K) c φ

notation K "-function₁ " f " via " φ => DefinedFunction₁ (L := K) f φ

notation K "-function₂ " f " via " φ => DefinedFunction₂ (L := K) f φ

notation K "-function₃ " f " via " φ => DefinedFunction₃ (L := K) f φ

notation K "-function₄ " f " via " φ => DefinedFunction₄ (L := K) f φ

notation K "-function₅ " f " via " φ => DefinedFunction₅ (L := K) f φ

notation K "-predicate[" N "] " P " via " φ => DefinedPred (L := K) (M := N) P φ

notation K "-relation[" N "] " P " via " φ => DefinedRel (L := K) (M := N) P φ

notation K "-relation₃[" N "] " P " via " φ => DefinedRel₃ (L := K) (M := N) P φ

notation K "-relation₄[" N "] " P " via " φ => DefinedRel₄ (L := K) (M := N) P φ

notation K "-function₀[" N "] " c " via " φ => DefinedFunction₀ (L := K) (M := N) c φ

notation K "-function₁[" N "] " f " via " φ => DefinedFunction₁ (L := K) (M := N) f φ

notation K "-function₂[" N "] " f " via " φ => DefinedFunction₂ (L := K) (M := N) f φ

notation K "-function₃[" N "] " f " via " φ => DefinedFunction₃ (L := K) (M := N) f φ

notation K "-function₄[" N "] " f " via " φ => DefinedFunction₄ (L := K) (M := N) f φ

notation K "-function₅[" N "] " f " via " φ => DefinedFunction₅ (L := K) (M := N) f φ

namespace Language

variable (L)

class Definable {k} (P : (Fin k → M) → Prop) : Prop where
  definable : ∃ φ : Semiformula L M k, IsDefinedByWithParam P φ

abbrev DefinablePred (P : M → Prop) : Prop := L.Definable (k := 1) fun v ↦ P (v 0)

abbrev DefinableRel (P : M → M → Prop) : Prop := L.Definable (k := 2) (fun v ↦ P (v 0) (v 1))

abbrev DefinableRel₃ (P : M → M → M → Prop) : Prop :=
  L.Definable (k := 3) (fun v ↦ P (v 0) (v 1) (v 2))

abbrev DefinableRel₄ (P : M → M → M → M → Prop) : Prop :=
  L.Definable (k := 4) (fun v ↦ P (v 0) (v 1) (v 2) (v 3))

abbrev DefinableRel₅ (P : M → M → M → M → M → Prop) : Prop :=
  L.Definable (k := 5) (fun v ↦ P (v 0) (v 1) (v 2) (v 3) (v 4))

abbrev DefinableRel₆ (P : M → M → M → M → M → M → Prop) : Prop :=
  L.Definable (k := 6) (fun v ↦ P (v 0) (v 1) (v 2) (v 3) (v 4) (v 5))

abbrev DefinableFunction (f : (Fin k → M) → M) : Prop :=
  Definable (k := k + 1) L fun v ↦ v 0 = f (v ·.succ)

abbrev DefinableFunction₀ (c : M) : Prop := L.DefinableFunction (k := 0) (fun _ ↦ c)

abbrev DefinableFunction₁ (f : M → M) : Prop := L.DefinableFunction (k := 1) (fun v ↦ f (v 0))

abbrev DefinableFunction₂ (f : M → M → M) : Prop :=
  L.DefinableFunction (k := 2) (fun v ↦ f (v 0) (v 1))

abbrev DefinableFunction₃ (f : M → M → M → M) : Prop :=
  L.DefinableFunction (k := 3) (fun v ↦ f (v 0) (v 1) (v 2))

abbrev DefinableFunction₄ (f : M → M → M → M → M) : Prop :=
  L.DefinableFunction (k := 4) (fun v ↦ f (v 0) (v 1) (v 2) (v 3))

abbrev DefinableFunction₅ (f : M → M → M → M → M → M) : Prop :=
  L.DefinableFunction (k := 5) (fun v ↦ f (v 0) (v 1) (v 2) (v 3) (v 4))

variable {L}

notation L "-predicate " P => DefinablePred L P

notation L "-relation " P => DefinableRel L P

notation L "-relation₃ " P => DefinableRel₃ L P

notation L "-relation₄ " P => DefinableRel₄ L P

notation L "-relation₅ " P => DefinableRel₅ L P

notation L "-function₁ " f => DefinableFunction₁ L f

notation L "-function₂ " f => DefinableFunction₂ L f

notation L "-function₃ " f => DefinableFunction₃ L f

notation L "-function₄ " f => DefinableFunction₄ L f

notation L "-predicate[" N "] " P => DefinablePred (M := N) L P

notation L "-relation[" N "] " P => DefinableRel (M := N) L P

notation L "-relation₃[" N "] " P => DefinableRel₃ (M := N) L P

notation L "-relation₄[" N "] " P => DefinableRel₄ (M := N) L P

notation L "-relation₅[" N "] " P => DefinableRel₅ (M := N) L P

notation L "-function₁[" N "] " f => DefinableFunction₁ (M := N) L f

notation L "-function₂[" N "] " f => DefinableFunction₂ (M := N) L f

notation L "-function₃[" N "] " f => DefinableFunction₃ (M := N) L f

notation L "-function₄[" N "] " f => DefinableFunction₄ (M := N) L f

end Language

namespace IsDefinedBy

lemma of_vec_one {R : (Fin 1 → M) → Prop} {φ : Semisentence L 1}
    (h : ∀ x, φ.Evalb ![x] ↔ R ![x]) : IsDefinedBy R φ := by
  intro v; simpa [←Matrix.fun_eq_vec_one] using h (v 0)

lemma of_vec_two {R : (Fin 2 → M) → Prop} {φ : Semisentence L 2}
    (h : ∀ x y, φ.Evalb ![x, y] ↔ R ![x, y]) : IsDefinedBy R φ := by
  intro v; simpa [←Matrix.fun_eq_vec_two] using h (v 0) (v 1)

lemma of_vec_three {R : (Fin 3 → M) → Prop} {φ : Semisentence L 3}
    (h : ∀ x y z, φ.Evalb ![x, y, z] ↔ R ![x, y, z]) : IsDefinedBy R φ := by
  intro v; simpa [←Matrix.fun_eq_vec_three] using h (v 0) (v 1) (v 2)

end IsDefinedBy

namespace Defined

lemma to_definable {R : (Fin k → M) → Prop} {φ : Semisentence L k} (hR : Defined R φ) :
    L.Definable R :=
  ⟨Rewriting.emb φ, fun v ↦ by simp [Semiformula.eval_emb]⟩

end Defined

namespace DefinedFunction

lemma to_definable {f : (Fin k → M) → M} {φ : Semisentence L (k + 1)}
    (hf : DefinedFunction f φ) : L.DefinableFunction f :=
  Defined.to_definable hf

end DefinedFunction

namespace Language

namespace Definable

variable {P Q R : (Fin k → M) → Prop}

lemma of_iff {P Q : (Fin k → M) → Prop} (H : L.Definable Q) (h : ∀ x, P x ↔ Q x) :
    L.Definable P := by
  rwa [show P = Q from by funext v; simp [h]]

@[simp] lemma const (p : Prop) : L.Definable fun _ : Fin k → M ↦ p := by
  by_cases hp : p
  · exact ⟨⊤, by intro _; simp [hp]⟩
  · exact ⟨⊥, by intro _; simp [hp]⟩

@[grind .] lemma and {R S : (Fin k → M) → Prop} (hR : L.Definable R) (hS : L.Definable S) :
    L.Definable fun v : Fin k → M ↦ R v ∧ S v := by
  rcases hR with ⟨φ, hR⟩
  rcases hS with ⟨ψ, hS⟩
  exact ⟨φ ⋏ ψ, by intro _; simp [hR.iff, hS.iff]⟩

@[grind .] lemma or {R S : (Fin k → M) → Prop} (hR : L.Definable R) (hS : L.Definable S) :
    L.Definable fun v : Fin k → M ↦ R v ∨ S v := by
  rcases hR with ⟨φ, hR⟩
  rcases hS with ⟨ψ, hS⟩
  exact ⟨φ ⋎ ψ, by intro _; simp [hR.iff, hS.iff]⟩

@[grind .] lemma imp {R S : (Fin k → M) → Prop} (hR : L.Definable R) (hS : L.Definable S) :
    L.Definable fun v : Fin k → M ↦ R v → S v := by
  rcases hR with ⟨φ, hR⟩
  rcases hS with ⟨ψ, hS⟩
  exact ⟨φ 🡒 ψ, by intro _; simp [hR.iff, hS.iff]⟩

@[grind .] lemma not {R : (Fin k → M) → Prop} (hR : L.Definable R) :
    L.Definable fun v : Fin k → M ↦ ¬R v := by
  rcases hR with ⟨φ, hR⟩
  exact ⟨∼φ, by intro _; simp [hR.iff]⟩

@[grind .] lemma biconditional {R S : (Fin k → M) → Prop} (hR : L.Definable R)
    (hS : L.Definable S) :
    L.Definable fun v : Fin k → M ↦ R v ↔ S v := by
  rcases hR with ⟨φ, hR⟩
  rcases hS with ⟨ψ, hS⟩
  exact ⟨φ 🡘 ψ, by intro _; simp [hR.iff, hS.iff]⟩

lemma all {R : (Fin k → M) → M → Prop} (hR : L.Definable fun w ↦ R (w ·.succ) (w 0)) :
    L.Definable fun v : Fin k → M ↦ ∀ x, R v x := by
  rcases hR with ⟨φ, hR⟩
  exact ⟨∀¹ φ, fun v ↦ by simp [hR.iff]⟩

lemma exs {R : (Fin k → M) → M → Prop} (hR : L.Definable fun w ↦ R (w ·.succ) (w 0)) :
    L.Definable fun v : Fin k → M ↦ ∃ x, R v x := by
  rcases hR with ⟨φ, hR⟩
  exact ⟨∃¹ φ, fun v ↦ by simp [hR.iff]⟩

instance eq [L.Eq] [Tarski.Structure.Eq L M] : L-relation[M] Eq := ⟨(Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.bvar 1)]), fun _ ↦ by simp⟩

instance lt [L.LT] [LT M] [Tarski.Structure.LT L M] : L-relation[M] _root_.LT.lt :=
  ⟨(Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(Semiterm.bvar 0), (Semiterm.bvar 1)]), fun _ ↦ by simp⟩

instance mem [L.Mem] [Membership M M] [Tarski.Structure.Mem L M] : L-relation[M] Membership.mem :=
  ⟨(Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Mem.mem ![(Semiterm.bvar 1), (Semiterm.bvar 0)]), fun _ ↦ by simp⟩

lemma fconj {P : ι → (Fin k → M) → Prop} (s : Finset ι)
    (h : ∀ i, L.Definable fun w : Fin k → M ↦ P i w) :
    L.Definable fun v : Fin k → M ↦ ∀ i ∈ s, P i v := by
  have : ∀ i, ∃ φ, IsDefinedByWithParam (P i) φ := fun i ↦ (h i).definable
  rcases Classical.axiomOfChoice this with ⟨φ, H⟩
  exact ⟨(Finset.conj' s fun i ↦ φ i), fun v ↦ by simp [fun i ↦ (H i).iff]⟩

lemma fdisj {P : ι → (Fin k → M) → Prop} (s : Finset ι)
    (h : ∀ i, L.Definable fun w : Fin k → M ↦ P i w) :
    L.Definable fun v : Fin k → M ↦ ∃ i ∈ s, P i v := by
  have : ∀ i, ∃ φ, IsDefinedByWithParam (P i) φ := fun i ↦ (h i).definable
  rcases Classical.axiomOfChoice this with ⟨φ, H⟩
  exact ⟨(Finset.disj' s fun i ↦ φ i), fun v ↦ by simp [fun i ↦ (H i).iff]⟩

lemma fintype_all {ι : Type*} [_root_.Finite ι] {P : ι → (Fin k → M) → Prop}
    (h : ∀ i, L.Definable fun w : Fin k → M ↦ P i w) :
    L.Definable fun v : Fin k → M ↦ ∀ i, P i v := by
  have := Fintype.ofFinite ι
  simpa using fconj Finset.univ h

lemma fintype_exs {ι : Type*} [_root_.Finite ι] {P : ι → (Fin k → M) → Prop}
    (h : ∀ i, L.Definable fun w : Fin k → M ↦ P i w) :
    L.Definable fun v : Fin k → M ↦ ∃ i, P i v := by
  have := Fintype.ofFinite ι
  simpa using fdisj Finset.univ h

lemma retraction (h : L.Definable P) {n} (f : Fin k → Fin n) :
    L.Definable fun v ↦ P (fun i ↦ v (f i)) := by
  rcases h with ⟨φ, hφ⟩
  exact ⟨(Rew.subst fun i ↦ #(f i)) ▹ φ, fun v ↦ by simp [←hφ.iff, Function.comp_def]⟩

lemma exsVec {k l} {P : (Fin k → M) → (Fin l → M) → Prop}
    (h : L.Definable fun w : Fin (k + l) → M ↦
      P (fun i ↦ w (i.castAdd l)) (fun j ↦ w (j.natAdd k))) :
    L.Definable fun v : Fin k → M ↦ ∃ ys : Fin l → M, P v ys := by
  induction l generalizing k
  case zero => simpa [Matrix.empty_eq] using h
  case succ l ih =>
    suffices L.Definable fun v : Fin k → M ↦ ∃ y, ∃ ys : Fin l → M, P v (y :> ys) by
      apply of_iff this; intro x
      constructor
      · rintro ⟨ys, h⟩; exact ⟨ys 0, (ys ·.succ), by simpa using h⟩
      · rintro ⟨y, ys, h⟩; exact ⟨_, h⟩
    apply exs; apply ih
    let g : Fin (k + (l + 1)) → Fin (k + 1 + l) :=
      Matrix.vecAppend rfl (fun x ↦ x.succ.castAdd l) (Fin.castAdd l 0 :> fun j ↦ j.natAdd (k + 1))
    exact of_iff (retraction h g) (by
      intro v; simp only [g]
      apply iff_of_eq; congr
      · ext i; congr 1; ext; simp [Matrix.vecAppend_eq_ite]
      · ext i
        cases i using Fin.cases with
        | zero => simp only [Matrix.cons_val_zero]; congr 1; ext; simp [Matrix.vecAppend_eq_ite]
        | succ i => simp only [Matrix.cons_val_succ]; congr 1; ext; simp [Matrix.vecAppend_eq_ite])

lemma allVec {k l} {P : (Fin k → M) → (Fin l → M) → Prop}
    (h : L.Definable fun w : Fin (k + l) → M ↦
      P (fun i ↦ w (i.castAdd l)) (fun j ↦ w (j.natAdd k))) :
    L.Definable fun v : Fin k → M ↦ ∀ ys : Fin l → M, P v ys := by
  induction l generalizing k
  case zero => simpa [Matrix.empty_eq] using h
  case succ l ih =>
    suffices L.Definable fun v : Fin k → M ↦ ∀ y, ∀ ys : Fin l → M, P v (y :> ys) by
      apply of_iff this; intro x
      constructor
      · intro h y ys; apply h
      · intro h ys; simpa using h (ys 0) (ys ·.succ)
    apply all; apply ih
    let g : Fin (k + (l + 1)) → Fin (k + 1 + l) :=
      Matrix.vecAppend rfl (fun x ↦ x.succ.castAdd l) (Fin.castAdd l 0 :> fun j ↦ j.natAdd (k + 1))
    exact of_iff (retraction h g) (by
      intro v; simp only [g]
      apply iff_of_eq; congr
      · ext i; congr 1; ext; simp [Matrix.vecAppend_eq_ite]
      · ext i
        cases i using Fin.cases with
        | zero => simp only [Matrix.cons_val_zero]; congr 1; ext; simp [Matrix.vecAppend_eq_ite]
        | succ i => simp only [Matrix.cons_val_succ]; congr 1; ext; simp [Matrix.vecAppend_eq_ite])

lemma substitution {P : (Fin k → M) → Prop} {f : Fin k → (Fin l → M) → M}
    (hP : L.Definable P) (hf : ∀ i, L.DefinableFunction (f i)) :
    L.Definable fun z ↦ P (f · z) := by
  have : L.Definable fun z ↦ ∃ ys : Fin k → M, (∀ i, ys i = f i z) ∧ P ys := by
    apply exsVec; apply and
    · apply fintype_all; intro i
      simpa using retraction (hf i) (i.natAdd l :> fun i ↦ i.castAdd k)
    · exact retraction hP (Fin.natAdd l)
  exact of_iff this <| by
    intro v
    constructor
    · intro hP
      exact ⟨(f · v), by simp, hP⟩
    · rintro ⟨ys, hys, hP⟩
      have : ys = fun i ↦ f i v := funext hys
      rcases this; exact hP

end Definable

lemma DefinablePred.comp {P : M → Prop} {k} {f : (Fin k → M) → M}
    [hP : L.DefinablePred P] (hf : L.DefinableFunction f) :
    L.Definable (fun v ↦ P (f v)) :=
  Definable.substitution (f := ![f]) hP (by simpa using hf)

lemma DefinableRel.comp {P : M → M → Prop} {k} {f g : (Fin k → M) → M}
    [hP : L.DefinableRel P]
    (hf : L.DefinableFunction f) (hg : L.DefinableFunction g) :
    L.Definable fun v ↦ P (f v) (g v) :=
  Definable.substitution (f := ![f, g]) hP
    (by simp [Fin.forall_fin_iff_zero_and_forall_succ, hf, hg])

lemma DefinableRel₃.comp {k} {P : M → M → M → Prop} {f₁ f₂ f₃ : (Fin k → M) → M}
    [hP : L.DefinableRel₃ P]
    (hf₁ : L.DefinableFunction f₁) (hf₂ : L.DefinableFunction f₂)
    (hf₃ : L.DefinableFunction f₃) :
    L.Definable (fun v ↦ P (f₁ v) (f₂ v) (f₃ v)) :=
  Definable.substitution (f := ![f₁, f₂, f₃]) hP
    (by simp [Fin.forall_fin_iff_zero_and_forall_succ, hf₁, hf₂, hf₃])

lemma DefinableRel₄.comp {k} {P : M → M → M → M → Prop} {f₁ f₂ f₃ f₄ : (Fin k → M) → M}
    [hP : L.DefinableRel₄ P]
    (hf₁ : L.DefinableFunction f₁) (hf₂ : L.DefinableFunction f₂)
    (hf₃ : L.DefinableFunction f₃) (hf₄ : L.DefinableFunction f₄) :
    L.Definable (fun v ↦ P (f₁ v) (f₂ v) (f₃ v) (f₄ v)) :=
  Definable.substitution (f := ![f₁, f₂, f₃, f₄]) hP
    (by simp [Fin.forall_fin_iff_zero_and_forall_succ, hf₁, hf₂, hf₃, hf₄])

lemma DefinableRel₅.comp {k} {P : M → M → M → M → M → Prop} {f₁ f₂ f₃ f₄ f₅ : (Fin k → M) → M}
    [hP : L.DefinableRel₅ P]
    (hf₁ : L.DefinableFunction f₁) (hf₂ : L.DefinableFunction f₂)
    (hf₃ : L.DefinableFunction f₃) (hf₄ : L.DefinableFunction f₄)
    (hf₅ : L.DefinableFunction f₅) :
    L.Definable (fun v ↦ P (f₁ v) (f₂ v) (f₃ v) (f₄ v) (f₅ v)) :=
  Definable.substitution (f := ![f₁, f₂, f₃, f₄, f₅]) hP
    (by simp [Fin.forall_fin_iff_zero_and_forall_succ, hf₁, hf₂, hf₃, hf₄, hf₅])

lemma DefinablePred.of_iff {P Q : M → Prop}
    (H : L.DefinablePred Q) (h : ∀ x, P x ↔ Q x) : L.DefinablePred P := by
  rwa [show P = Q from by funext v; simp [h]]

instance DefinableFunction₁.graph {f : M → M} [h : L.DefinableFunction₁ f] :
  L.DefinableRel (Function.Graph f) := h

instance DefinableFunction₂.graph {f : M → M → M} [h : L.DefinableFunction₂ f] :
  L.DefinableRel₃ (Function.Graph₂ f) := h

instance DefinableFunction₃.graph {f : M → M → M → M} [h : L.DefinableFunction₃ f] :
  L.DefinableRel₄ (Function.Graph₃ f) := h

/-!
### Definable functions
-/

variable [L.Eq] [Tarski.Structure.Eq L M]

namespace DefinableFunction

instance projection (i : Fin k) : L.DefinableFunction fun w : Fin k → M ↦ w i :=
  ⟨(Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.bvar i.succ)]), fun _ ↦ by simp⟩

instance const (c : M) :  L.DefinableFunction fun _ : Fin k → M ↦ c :=
  ⟨(Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.fvar c)]), fun _ ↦ by simp⟩

lemma substitution {f : Fin k → (Fin l → M) → M}
    (hF : L.DefinableFunction F) (hf : ∀ i, L.DefinableFunction (f i)) :
    L.DefinableFunction fun z ↦ F (fun i ↦ f i z) := by
  simpa using Definable.substitution (f := (· 0) :> fun i w ↦ f i (w ·.succ)) hF <| by
    intro i
    cases i using Fin.cases with
    | zero => simpa using projection _
    | succ i => simpa using Definable.retraction (hf i) (0 :> (·.succ.succ))

instance hAdd [L.Add] [Add M] [Tarski.Structure.Add L M] : L-function₂[M] HAdd.hAdd :=
  ⟨(Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 1), (Semiterm.bvar 2)])]), fun _ ↦ by simp⟩

instance hMul [L.Mul] [Mul M] [Tarski.Structure.Mul L M] : L-function₂[M] HMul.hMul :=
  ⟨(Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.Operator.Mul.mul.operator ![(Semiterm.bvar 1), (Semiterm.bvar 2)])]), fun _ ↦ by simp⟩

end DefinableFunction

lemma DefinableFunction₁.comp {k} {F : M → M} {f : (Fin k → M) → M}
    [hF : L.DefinableFunction₁ F] (hf : L.DefinableFunction f) :
    L.DefinableFunction (fun v ↦ F (f v)) :=
  DefinableFunction.substitution (f := ![f]) hF (by simp [hf])

lemma DefinableFunction₂.comp {k} {F : M → M → M} {f₁ f₂ : (Fin k → M) → M}
    [hF : L.DefinableFunction₂ F]
    (hf₁ : L.DefinableFunction f₁) (hf₂ : L.DefinableFunction f₂) :
    L.DefinableFunction (fun v ↦ F (f₁ v) (f₂ v)) :=
  DefinableFunction.substitution (f := ![f₁, f₂]) hF
    (by simp [Fin.forall_fin_iff_zero_and_forall_succ, *])

lemma DefinableFunction₃.comp {k} {F : M → M → M → M} {f₁ f₂ f₃ : (Fin k → M) → M}
    [hF : L.DefinableFunction₃ F]
    (hf₁ : L.DefinableFunction f₁) (hf₂ : L.DefinableFunction f₂)
    (hf₃ : L.DefinableFunction f₃) :
    L.DefinableFunction (fun v ↦ F (f₁ v) (f₂ v) (f₃ v)) :=
  DefinableFunction.substitution (f := ![f₁, f₂, f₃]) hF
    (by simp [Fin.forall_fin_iff_zero_and_forall_succ, *])

lemma DefinableFunction₄.comp {k} {F : M → M → M → M → M} {f₁ f₂ f₃ f₄ : (Fin k → M) → M}
    [hF : L.DefinableFunction₄ F]
    (hf₁ : L.DefinableFunction f₁) (hf₂ : L.DefinableFunction f₂)
    (hf₃ : L.DefinableFunction f₃) (hf₄ : L.DefinableFunction f₄) :
    L.DefinableFunction (fun v ↦ F (f₁ v) (f₂ v) (f₃ v) (f₄ v)) :=
  DefinableFunction.substitution (f := ![f₁, f₂, f₃, f₄]) hF
    (by simp [Fin.forall_fin_iff_zero_and_forall_succ, *])

lemma DefinableFunction₅.comp {k} {F : M → M → M → M → M → M} {f₁ f₂ f₃ f₄ f₅ : (Fin k → M) → M}
    [hF : L.DefinableFunction₅ F]
    (hf₁ : L.DefinableFunction f₁) (hf₂ : L.DefinableFunction f₂)
    (hf₃ : L.DefinableFunction f₃) (hf₄ : L.DefinableFunction f₄)
    (hf₅ : L.DefinableFunction f₅) :
    L.DefinableFunction (fun v ↦ F (f₁ v) (f₂ v) (f₃ v) (f₄ v) (f₅ v)) :=
  DefinableFunction.substitution (f := ![f₁, f₂, f₃, f₄, f₅]) hF
    (by simp [Fin.forall_fin_iff_zero_and_forall_succ, *])

section aesop

-- https://github.com/leanprover-community/mathlib4/blob/77d078e25cc501fae6907bfbcd80821920125266/Mathlib/Tactic/Measurability.lean#L25-L26
open Lean.Parser.Tactic (config)

attribute [aesop (rule_sets := [Definability]) norm]
  Function.comp_def

attribute [aesop 4 (rule_sets := [Definability]) safe]
  DefinableFunction.const
  DefinableFunction.projection
  Definable.const

attribute [aesop 5 (rule_sets := [Definability]) safe]
  DefinableFunction₁.comp
  DefinableFunction₂.comp
  DefinableFunction₃.comp

attribute [aesop 6 (rule_sets := [Definability]) safe]
  DefinablePred.comp
  DefinableRel.comp
  DefinableRel₃.comp
  DefinableRel₄.comp

attribute [aesop 10 (rule_sets := [Definability]) safe]
  Definable.not
  Definable.imp
  Definable.biconditional

attribute [aesop 11 (rule_sets := [Definability]) safe]
  Definable.and
  Definable.or
  Definable.all
  Definable.exs




example {f : M → M} {g : M → M → M} [L.DefinableFunction₁ f] [L.DefinableFunction₂ g] (c : M) :
    L.DefinableRel fun x y : M ↦ ∀ z, f x = g y (g (f z) c) := by
  aesop (config := { terminal := true }) (rule_sets := [Definability])

example [L.Mem] [Membership M M] [Tarski.Structure.Mem L M] {f : M → M} [L.DefinableFunction₁ f] :
    L.DefinableRel fun x y : M ↦ f x = y ↔ ∀ z, z ∈ f x ↔ z ∈ y := by
  aesop (config := { terminal := true }) (rule_sets := [Definability])

end aesop

end Language

end FFL.FirstOrder

end
end


