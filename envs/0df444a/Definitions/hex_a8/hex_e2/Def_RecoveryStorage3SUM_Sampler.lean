-- Prove2me | Definitions.hex_a8.hex_e2.Def_RecoveryStorage3SUM_Sampler
-- name    : RecoveryStorage3SUM_Sampler
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T07:56:28.274053+00:00
-- url     : https://prove2.me/theorems/a8e23c64-4ed6-44aa-b96b-4bbbfc949135
-- title:
--   Adaptive coin samplers on the randomized word RAM
-- statement:
--   An **adaptive sampler** with values in $\alpha$ is a finite decision tree: a leaf $\mathrm{ret}(a)$ returns $a$, and a node $\mathrm{draw}(m,k)$ draws a value $v$ uniformly from $[m]=\{0,\dots,m-1\}$ (the value $0$ if $m=0$) and continues with the sampler $k(v)$. The number and the ranges of later draws may depend on earlier values, as in a rejection loop.
--
--   On a coin sequence $\omega=(\omega_0,\omega_1,\dots)\in[0,1]^{\mathbb N}$, the run from index $c$ consumes the coins $\omega_c,\omega_{c+1},\dots$ in order, turning $\omega_i$ into the value $\mathrm{draw}(\omega_i,m)=\min(\lfloor\omega_i m\rfloor,m-1)$ exactly as the `coin` instruction of the word RAM does. The **expectation** of $g:\alpha\to\mathbb R$ is defined recursively by
--
--   $$\mathbb E[\mathrm{ret}(a)](g)=g(a),\qquad \mathbb E[\mathrm{draw}(m,k)](g)=\frac1m\sum_{v<m}\mathbb E[k(v)](g)\quad(m>0),$$
--
--   and the probability of an event $E$ is the expectation of its indicator. The file also defines monadic composition, maps, the sampler of $K$ independent uniform values in $[m]$, and the elementary laws of expectations (monotonicity, linearity of composition, union bound).
--
--   Samplers describe the randomness of a preprocessing algorithm (Algorithm 1 of the source draws a sample, primes and partitions, and repeats an attempt until a load check passes) independently of the machine that implements it.
-- source:
--   Carmel, Kosoburd, Krauthgamer, Recovery Beats Storage: Improved Space for Preprocessed 3SUM, STOC 2027 submission #561, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf, §3.1, Algorithm 1, p.7 (randomness of the preprocessing)

import Mathlib
import Definitions.hex_e6.hex_93.Def_MatroidSensOracle_WordRAM
import Definitions.hex_20.hex_f8.Def_RecoveryStorage3SUM_Adaptive_Laws

set_option autoImplicit false
set_option linter.dupNamespace false

namespace RecoveryStorage3SUM.Sampler

open MatroidSensOracle

/-- An adaptive coin sampler: `draw m k` draws a value `v` uniform on `[m]` (on `{0}` if `m = 0`,
matching `draw u 0 = 0`) and continues with `k v`. -/
inductive Sampler (α : Type) where
  | ret : α → Sampler α
  | draw : ℕ → (ℕ → Sampler α) → Sampler α

namespace Sampler

variable {α β : Type}

/-- Run a sampler on a coin sequence, consuming coins sequentially from index `c`; returns the
result and the next unused coin index. -/
noncomputable def run : Sampler α → Coins → ℕ → α × ℕ
  | ret a, _, c => (a, c)
  | draw m k, ω, c => (k (MatroidSensOracle.draw (ω c) m)).run ω (c + 1)

/-- The expectation of `g` under the law of the sampler's result. -/
noncomputable def expect : Sampler α → (α → ℝ) → ℝ
  | ret a, g => g a
  | draw m k, g => if m = 0 then (k 0).expect g else (∑ v ∈ Finset.range m, (k v).expect g) / m

open Classical in
/-- The probability that the sampler's result satisfies `E`. -/
noncomputable def prob (s : Sampler α) (E : α → Prop) : ℝ :=
  s.expect fun a => if E a then 1 else 0

/-- Monadic sequencing. -/
def bind : Sampler α → (α → Sampler β) → Sampler β
  | ret a, f => f a
  | draw m k, f => draw m fun v => (k v).bind f

/-- Apply a function to the result. -/
def map (f : α → β) (s : Sampler α) : Sampler β := s.bind fun a => ret (f a)

/-- Draw `K` independent values uniform on `[m]`. -/
def uniformVec : (K : ℕ) → ℕ → Sampler (Fin K → ℕ)
  | 0, _ => ret Fin.elim0
  | K + 1, m => draw m fun v => (uniformVec K m).map (Fin.cons v)

lemma run_bind (s : Sampler α) (f : α → Sampler β) (ω : Coins) (c : ℕ) :
    (s.bind f).run ω c = (f (s.run ω c).1).run ω (s.run ω c).2 := by
  induction s generalizing c with
  | ret a => rfl
  | draw m k ih => exact ih _ _

lemma expect_bind (s : Sampler α) (f : α → Sampler β) (g : β → ℝ) :
    (s.bind f).expect g = s.expect fun a => (f a).expect g := by
  induction s with
  | ret a => rfl
  | draw m k ih => simp only [bind, expect, ih]

lemma prob_bind (s : Sampler α) (f : α → Sampler β) (E : β → Prop) :
    (s.bind f).prob E = s.expect fun a => (f a).prob E :=
  expect_bind s f _

lemma expect_mono (s : Sampler α) {g h : α → ℝ} (hgh : ∀ a, g a ≤ h a) :
    s.expect g ≤ s.expect h := by
  induction s with
  | ret a => exact hgh a
  | draw m k ih =>
    simp only [expect]
    split_ifs with hm
    · exact ih 0
    · exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun v _ => ih v) (Nat.cast_nonneg m)

lemma expect_const (s : Sampler α) (r : ℝ) : s.expect (fun _ => r) = r := by
  induction s with
  | ret a => rfl
  | draw m k ih =>
    simp only [expect, ih, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    split_ifs with hm
    · rfl
    · field_simp

lemma expect_add (s : Sampler α) (g h : α → ℝ) :
    s.expect (fun a => g a + h a) = s.expect g + s.expect h := by
  induction s with
  | ret a => rfl
  | draw m k ih =>
    simp only [expect, ih, Finset.sum_add_distrib]
    split_ifs <;> ring

lemma prob_nonneg (s : Sampler α) (E : α → Prop) : 0 ≤ s.prob E := by
  classical
  have := s.expect_mono (g := fun _ => (0 : ℝ)) (h := fun a => if E a then 1 else 0)
    (fun a => by split_ifs <;> norm_num)
  rw [expect_const] at this
  unfold prob; convert this

lemma prob_le_one (s : Sampler α) (E : α → Prop) : s.prob E ≤ 1 := by
  classical
  have := s.expect_mono (h := fun _ => (1 : ℝ)) (g := fun a => if E a then 1 else 0)
    (fun a => by split_ifs <;> norm_num)
  rw [expect_const] at this
  unfold prob; convert this

lemma prob_mono (s : Sampler α) {E F : α → Prop} (h : ∀ a, E a → F a) : s.prob E ≤ s.prob F := by
  classical
  unfold prob
  apply expect_mono
  intro a
  by_cases hE : E a
  · simp [hE, h a hE]
  · simp only [hE, if_false]; split_ifs <;> norm_num

lemma prob_or_le (s : Sampler α) (E F : α → Prop) :
    s.prob (fun a => E a ∨ F a) ≤ s.prob E + s.prob F := by
  classical
  unfold prob
  rw [← expect_add]
  apply expect_mono
  intro a
  by_cases hE : E a <;> by_cases hF : F a <;> simp [hE, hF]

lemma expect_le_of_le (s : Sampler α) {g : α → ℝ} {r : ℝ} (h : ∀ a, g a ≤ r) : s.expect g ≤ r := by
  have := s.expect_mono (h := fun _ => r) h
  rwa [expect_const] at this

lemma run_map (f : α → β) (s : Sampler α) (ω : Coins) (c : ℕ) :
    (s.map f).run ω c = (f (s.run ω c).1, (s.run ω c).2) :=
  run_bind _ _ _ _

lemma uniformVec_run (K m : ℕ) (ω : Coins) (c : ℕ) :
    (uniformVec K m).run ω c = (fun i : Fin K => MatroidSensOracle.draw (ω (c + (i : ℕ))) m, c + K) := by
  induction K generalizing c with
  | zero => exact Prod.ext (funext fun i : Fin 0 => i.elim0) rfl
  | succ K ih =>
    show ((uniformVec K m).map (Fin.cons (α := fun _ => ℕ) (MatroidSensOracle.draw (ω c) m))).run ω (c + 1) = _
    rw [run_map, ih]
    refine Prod.ext (funext fun i => ?_) (by simp only; omega)
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp only [Fin.cons_succ, Fin.val_succ]
      congr 2
      omega

end Sampler

end RecoveryStorage3SUM.Sampler


