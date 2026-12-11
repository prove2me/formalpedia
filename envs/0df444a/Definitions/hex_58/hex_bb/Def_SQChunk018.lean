-- Prove2me | Definitions.hex_58.hex_bb.Def_SQChunk018
-- name    : SQChunk018
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T20:54:18.329922+00:00
-- url     : https://prove2.me/theorems/58bb69b9-8c87-56e0-9a98-d37832449bdd
-- title:
--   Square exponentiation chunk 18
-- statement:
--   Chunk 18 of the modular Lean proof of the square-exponentiation spectral problem, in topo order after SQChunk017.
-- source:
--   Local v4.33.1 port; see handoffs/squareexp/chunk_18.metadata.json.

import Definitions.hex_ec.hex_b3.Def_SQChunk001
import Definitions.hex_62.hex_98.Def_SQChunk002
import Definitions.hex_7a.hex_b2.Def_SQChunk003
import Definitions.hex_f8.hex_fa.Def_SQChunk004
import Definitions.hex_05.hex_a4.Def_SQChunk009
import Definitions.hex_97.hex_2a.Def_SQChunk012
import Definitions.hex_c7.hex_c8.Def_SQChunk013
import Definitions.hex_da.hex_47.Def_SQChunk014
import Definitions.hex_a8.hex_5a.Def_SQChunk017
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Positivity

set_option autoImplicit false

/-! unit 0: OAI.LinearAlgebra.MatrixExponent.Shaving.Network -/
section
/-!
# Quantitative reduction of trivalent compression to stages and lookup

`R j d s u` describes the intermediate realization after `j` stages,
with `d` copies, size `s` counting stations and ports, and arity at most
`u`. It can track the admissible table dictionary at each stage.
`T d m` describes a trivalent realization over the original field.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Shaving
open Filter

/-- One arity reduction with an integer size budget. -/
def Stage (R : ℕ → ℕ → ℕ → ℕ → Prop) (n e J : ℕ) (β δ a ξ : ℝ) : Prop :=
  let h : ℝ := Nat.clog 2 n
  ∀ j d s u M : ℕ, j < J → 1 ≤ d → R j d s u →
    (u : ℝ) ≤ h ^ (β + (1 + δ) * a * j) →
    s ≤ M → n ≤ M → (M : ℝ) ≤ (n : ℝ) ^ (11 / 10 : ℝ) →
    (d : ℝ) * e ≤ M * h ^ (-(2 * a)) →
    ∃ r s' u' : ℕ, 1 ≤ r ∧ (r : ℝ) ≤ (n : ℝ) ^ ξ ∧ R (j + 1) (d * r) s' u' ∧
      (s' : ℝ) ≤ (M : ℝ) * r * h ^ (-((1 - δ) * a)) ∧
      (u' : ℝ) ≤ h ^ (β + (1 + δ) * a * (j + 1))

/-- Batch lookup followed by descent from a degree `O(log h)` extension. -/
def Finish (T : ℕ → ℕ → Prop) (R : ℕ → ℕ → ℕ → ℕ → Prop) (n J : ℕ)
    (ρ C : ℝ) : Prop :=
  let h : ℝ := Nat.clog 2 n
  ∀ d s u : ℕ, 1 ≤ d → R J d s u →
    ∃ m : ℕ, T (d * 2 ^ u) m ∧
      (m : ℝ) ≤ C * (Real.log h) ^ 2 * (2 : ℝ) ^ u * s * (1 + (u : ℝ)) ^ ρ

/-- In the large-cost case the descending size envelope leaves enough
room for every exterior bit, even after rounding down. -/
private theorem budget {m n e d h η x a : ℝ} (hn : 1 ≤ n) (hne : n ≤ e)
    (hd : 1 ≤ d) (hh : 1 ≤ h) (hm : e * h ^ η ≤ m)
    (ha : 0 ≤ a) (hx : 0 ≤ x) (hs : 2 * a + x ≤ η)
    (hm' : m ≤ n ^ (21 / 20 : ℝ)) (hd' : d ≤ n ^ (1 / 40 : ℝ))
    (hfour : 4 ≤ n ^ (1 / 40 : ℝ)) :
    let M := ⌊4 * m * d * h ^ (-x)⌋₊
    n ≤ (M : ℝ) ∧ (M : ℝ) ≤ n ^ (11 / 10 : ℝ) ∧ d * e ≤ M * h ^ (-(2 * a)) := by
  have he : 1 ≤ e := hn.trans hne
  have hm₀ : 0 ≤ m := le_trans (by positivity) hm
  have hh₀ : 0 < h := zero_lt_one.trans_le hh
  have hn₀ : 0 < n := zero_lt_one.trans_le hn
  let z := d * e * h ^ (2 * a)
  have hnz : n ≤ z := calc
    n ≤ e := hne
    _ ≤ d * e := le_mul_of_one_le_left (by positivity) hd
    _ ≤ z := le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hh (by positivity))
  have hz : z ≤ m * d * h ^ (-x) := by
    rw [Real.rpow_neg hh₀.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc
      z * h ^ x = d * (e * h ^ (2 * a + x)) := by
        rw [Real.rpow_add hh₀]; unfold z; ring
      _ ≤ d * (e * h ^ η) := by gcongr
      _ ≤ m * d := by rw [mul_comm m]; gcongr
  let M := ⌊4 * m * d * h ^ (-x)⌋₊
  have hzM : z ≤ (M : ℝ) := by
    have hf : 4 * m * d * h ^ (-x) < (M : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  refine ⟨hnz.trans hzM, ?_, ?_⟩
  · calc
      (M : ℝ) ≤ 4 * m * d * h ^ (-x) := Nat.floor_le (by positivity)
      _ ≤ 4 * m * d := mul_le_of_le_one_right (by positivity)
        (Real.rpow_le_one_of_one_le_of_nonpos hh (neg_nonpos.mpr hx))
      _ ≤ n ^ (1 / 40 : ℝ) * n ^ (21 / 20 : ℝ) * n ^ (1 / 40 : ℝ) := by gcongr
      _ = n ^ (11 / 10 : ℝ) := by rw [← Real.rpow_add hn₀, ← Real.rpow_add hn₀]; norm_num
  · change d * e ≤ (M : ℝ) * h ^ (-(2 * a))
    rw [Real.rpow_neg hh₀.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact hzM

private theorem stages {R : ℕ → ℕ → ℕ → ℕ → Prop} {n m e J : ℕ}
    {β δ a ξ η : ℝ} (ha : 0 < a) (hd : δ ≤ 1) (hξ : 0 < ξ)
    (hroom : 2 * a + (1 - δ) * a * J ≤ η) (hcard : ξ * J ≤ 1 / 40)
    (hn : 1 ≤ n) (hne : n ≤ e) (hfour : 4 ≤ (n : ℝ) ^ (1 / 40 : ℝ))
    (hm : (m : ℝ) ≤ (n : ℝ) ^ (21 / 20 : ℝ))
    (hinit : ∃ s u : ℕ, R 0 1 s u ∧ s ≤ 4 * m ∧ u ≤ 3)
    (hstage : Stage R n e J β δ a ξ) :
    let h : ℝ := Nat.clog 2 n
    1 ≤ h → 3 ≤ h ^ β → (e : ℝ) * h ^ η ≤ m →
    ∃ d s u : ℕ, 1 ≤ d ∧ (d : ℝ) ≤ (n : ℝ) ^ (ξ * J) ∧ R J d s u ∧
      (s : ℝ) ≤ 4 * m * d * h ^ (-((1 - δ) * a * J)) ∧
      (u : ℝ) ≤ h ^ (β + (1 + δ) * a * J) := by
  intro h hh hthree he
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans_le hn₁
  have hh₀ : 0 < h := zero_lt_one.trans_le hh
  let x := (1 - δ) * a
  have hx : 0 ≤ x := mul_nonneg (sub_nonneg.mpr hd) ha.le
  suffices ∀ j : ℕ, j ≤ J → ∃ d s u : ℕ,
      1 ≤ d ∧ (d : ℝ) ≤ (n : ℝ) ^ (ξ * j) ∧ R j d s u ∧
      (s : ℝ) ≤ 4 * m * d * h ^ (-(x * j)) ∧
      (u : ℝ) ≤ h ^ (β + (1 + δ) * a * j) from this J le_rfl
  intro j hj
  induction j with
  | zero =>
    obtain ⟨s, u, hR, hs, hu⟩ := hinit
    refine ⟨1, s, u, le_rfl, by simp, hR, ?_, ?_⟩
    · simpa using (by exact_mod_cast hs : (s : ℝ) ≤ 4 * m)
    · simpa using (show (u : ℝ) ≤ 3 by exact_mod_cast hu).trans hthree
  | succ j ih =>
    have hj' : j ≤ J := Nat.le_of_succ_le hj
    obtain ⟨d, s, u, hd₁, hdj, hR, hs, hu⟩ := ih hj'
    have hξj : ξ * j ≤ 1 / 40 :=
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hj') hξ.le).trans hcard
    have hd' := hdj.trans (Real.rpow_le_rpow_of_exponent_le hn₁ hξj)
    have hroom' : 2 * a + x * j ≤ η := by
      apply le_trans _ hroom
      change 2 * a + x * j ≤ 2 * a + x * J
      gcongr
    let M := ⌊4 * (m : ℝ) * d * h ^ (-(x * j))⌋₊
    obtain ⟨hnM, hM, heM⟩ := budget hn₁ (by exact_mod_cast hne) (by exact_mod_cast hd₁)
      hh he ha.le (by positivity) hroom' hm hd' hfour
    obtain ⟨r, s', u', hr, hr', hR', hs', hu'⟩ :=
      hstage j d s u M hj hd₁ hR hu (Nat.le_floor hs) (Nat.cast_le.mp hnM) hM heM
    refine ⟨d * r, s', u', Nat.mul_pos hd₁ hr, ?_, hR', ?_, by simpa using hu'⟩
    · rw [Nat.cast_succ, mul_add, mul_one, Real.rpow_add hn₀, Nat.cast_mul]
      exact mul_le_mul hdj hr' (by positivity) (by positivity)
    · have hM' : (M : ℝ) ≤ 4 * m * d * h ^ (-(x * j)) := Nat.floor_le (by positivity)
      calc
        _ ≤ (M : ℝ) * r * h ^ (-x) := hs'
        _ ≤ (4 * m * d * h ^ (-(x * j))) * r * h ^ (-x) := by gcongr
        _ = 4 * m * (d * r : ℕ) * h ^ (-(x * (j.succ : ℝ))) := by
          rw [Nat.cast_succ, Nat.cast_mul, mul_add, mul_one, neg_add, Real.rpow_add hh₀]
          ring

private theorem lookup_cost {s u m d : ℕ} {C h ρ γ x b : ℝ}
    (hh : 1 ≤ h) (hC : 0 < C) (hρ : 0 < ρ) (hb : 0 ≤ b)
    (hs : (s : ℝ) ≤ 4 * m * d * h ^ (-x)) (hu : (u : ℝ) ≤ h ^ b)
    (hcost : (4 * (2 : ℝ) ^ ρ * C) * (Real.log h) ^ 2 ≤ h ^ γ)
    (hgap : 2 * γ = x - b * ρ) :
    C * (Real.log h) ^ 2 * (2 : ℝ) ^ u * s * (1 + (u : ℝ)) ^ ρ ≤
      (d * 2 ^ u : ℕ) * ((m : ℝ) * h ^ (-γ)) := by
  have hh₀ : 0 < h := zero_lt_one.trans_le hh
  have hu' : (1 + (u : ℝ)) ^ ρ ≤ (2 : ℝ) ^ ρ * h ^ (b * ρ) := by
    rw [Real.rpow_mul hh₀.le, ← Real.mul_rpow (by norm_num) (by positivity)]
    apply Real.rpow_le_rpow (by positivity) _ hρ.le
    linarith [Real.one_le_rpow hh hb]
  calc
    _ ≤ C * (Real.log h) ^ 2 * (2 : ℝ) ^ u * (4 * m * d * h ^ (-x)) *
        ((2 : ℝ) ^ ρ * h ^ (b * ρ)) := by gcongr
    _ = (d * 2 ^ u : ℕ) * (m : ℝ) * h ^ (-x + b * ρ) *
        ((4 * (2 : ℝ) ^ ρ * C) * (Real.log h) ^ 2) := by
      rw [Real.rpow_add hh₀]; push_cast; ring
    _ ≤ (d * 2 ^ u : ℕ) * (m : ℝ) * h ^ (-x + b * ρ) * h ^ γ := by gcongr
    _ = _ := by
      rw [mul_assoc, ← Real.rpow_add hh₀, show -x + b * ρ + γ = -γ by linarith, mul_assoc]

/-- All parameters except the power bound are fixed before the replication
slack `κ` is specified. The cutoff for `n` is uniform in the input tensor. -/
theorem shave {ρ η : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1) (hη : 0 < η) :
    ∃ γ δ β : ℝ, 0 < γ ∧ 0 < δ ∧ δ ≤ 1 / 10 ∧ 0 < β ∧ β ≤ 1 / 2 ∧
    ∀ α : ℝ, 0 < α → ∃ (a : ℝ) (J : ℕ), 0 < a ∧ a < α ∧ 0 < J ∧
      β + (1 + δ) * a * J ≤ 1 / 2 ∧
    ∀ κ : ℝ, 0 < κ → ∃ ξ : ℝ, 0 < ξ ∧ ∀ C : ℝ, 0 < C →
    ∀ᶠ n : ℕ in atTop, ∀ (m e : ℕ) (T : ℕ → ℕ → Prop) (R : ℕ → ℕ → ℕ → ℕ → Prop),
      n ≤ e → (m : ℝ) ≤ (n : ℝ) ^ (21 / 20 : ℝ) → T 1 m →
      (∃ s u : ℕ, R 0 1 s u ∧ s ≤ 4 * m ∧ u ≤ 3) →
      Stage R n e J β δ a ξ → Finish T R n J ρ C →
      ∃ d m' : ℕ, 1 ≤ d ∧ (d : ℝ) ≤ (n : ℝ) ^ κ ∧ T d m' ∧
        let h : ℝ := Nat.clog 2 n
        (m' : ℝ) ≤ d * ((m : ℝ) * h ^ (-γ) + (e : ℝ) * h ^ η) := by
  let δ := (1 - ρ) / 10
  have hd : 0 < δ := by dsimp [δ]; linarith
  have hd' : δ ≤ 1 / 10 := by dsimp [δ]; linarith
  let A := min 1 η / 8
  have hA : 0 < A := by unfold A; positivity
  have hA₁ : A ≤ 1 / 8 := by dsimp [A]; linarith [min_le_left 1 η]
  have hAη : 3 * A ≤ η := by dsimp [A]; linarith [min_le_right 1 η]
  let β := δ * A
  let b := β + (1 + δ) * A
  let x := (1 - δ) * A
  let γ := (x - b * ρ) / 2
  have hβ : 0 < β := mul_pos hd hA
  have hβb : β ≤ b := le_add_of_nonneg_right (by positivity)
  have hb : b ≤ 1 / 2 := by
    unfold b β
    nlinarith
  have hgap : 2 * γ = x - b * ρ := by unfold γ; ring
  have hγ : 0 < γ := by
    have hw : 0 < 1 - δ - (1 + 2 * δ) * ρ := by
      have : δ * ρ ≤ δ := mul_le_of_le_one_right hd.le hρ'.le
      unfold δ at *
      linarith
    apply half_pos
    convert mul_pos hw hA using 1
    unfold x b β
    ring
  refine ⟨γ, δ, β, hγ, hd, hd', hβ, hβb.trans hb, ?_⟩
  intro α hα
  obtain ⟨J, hJ⟩ := exists_nat_gt (A / α)
  have hJ₀ : 0 < (J : ℝ) := lt_trans (by positivity) hJ
  have hJ₁ : 1 ≤ J := Nat.cast_pos.mp hJ₀
  let a := A / J
  have ha : 0 < a := div_pos hA hJ₀
  have ha' : a < α := (div_lt_iff₀ hJ₀).2 (by linarith [(div_lt_iff₀ hα).1 hJ])
  have haA : a ≤ A := div_le_self hA.le (by exact_mod_cast hJ₁)
  have hAJ : a * J = A := div_mul_cancel₀ _ hJ₀.ne'
  have hxJ : (1 - δ) * a * J = x := by rw [mul_assoc, hAJ]
  have hbJ : β + (1 + δ) * a * J = b := by rw [mul_assoc, hAJ]
  have hroom : 2 * a + (1 - δ) * a * J ≤ η := by
    rw [hxJ]
    unfold x
    nlinarith
  refine ⟨a, J, ha, ha', hJ₁, hbJ.trans_le hb, ?_⟩
  intro κ hκ
  let ξ := min (κ / 2) (1 / 40) / J
  have hξ : 0 < ξ := by unfold ξ; positivity
  have hξJ : ξ * J = min (κ / 2) (1 / 40) := div_mul_cancel₀ _ hJ₀.ne'
  refine ⟨ξ, hξ, ?_⟩
  intro C hC
  have hfour : ∀ᶠ n : ℕ in atTop, 4 ≤ (n : ℝ) ^ (1 / 40 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 4
  filter_upwards [eventually_ge_atTop 1, tendsto_height.eventually_ge_atTop 1, hfour,
    ((tendsto_rpow_atTop hβ).comp tendsto_height).eventually_ge_atTop 3,
    batch_le (half_pos hκ), tendsto_height.eventually (cost_le (4 * (2 : ℝ) ^ ρ * C) hγ)]
    with n hn hh hf hthree hbatch hcost m e T R hne hm hT hinit hstage hfinish
  let h : ℝ := Nat.clog 2 n
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  -- Small input cost already meets the target without any replication.
  by_cases he : (m : ℝ) ≤ e * h ^ η
  · refine ⟨1, m, le_rfl, by simpa using Real.one_le_rpow hn₁ hκ.le, hT, ?_⟩
    simp only [Nat.cast_one, one_mul]
    exact he.trans (le_add_of_nonneg_left (by positivity))
  obtain ⟨d, s, u, hd₁, hdξ, hR, hs, hu⟩ :=
    stages ha (by linarith) hξ hroom (hξJ.trans_le (min_le_right _ _))
      hn hne hf hm hinit hstage hh hthree (le_of_not_ge he)
  rw [hxJ] at hs
  rw [hbJ] at hu
  have hdκ := hdξ.trans
    (Real.rpow_le_rpow_of_exponent_le hn₁ (hξJ.trans_le (min_le_left _ _)))
  have huκ := hbatch u (hu.trans (Real.rpow_le_rpow_of_exponent_le hh hb))
  obtain ⟨m', hT', hm'⟩ := hfinish d s u hd₁ hR
  refine ⟨d * 2 ^ u, m', Nat.mul_pos hd₁ (by positivity), ?_, hT', ?_⟩
  · push_cast
    calc
      _ ≤ (n : ℝ) ^ (κ / 2) * (n : ℝ) ^ (κ / 2) :=
        mul_le_mul hdκ huκ (by positivity) (by positivity)
      _ = _ := by rw [← Real.rpow_add (by positivity), add_halves]
  · exact (hm'.trans (lookup_cost hh hC hρ (hβ.le.trans hβb) hs hu hcost hgap)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity))

end OAI.LinearAlgebra.MatrixExponent.Shaving
end

section
/-!
# From wide networks to compression

Packing, substitution and field descent preserve the exterior labels.
The same field is used throughout each sequence of arity reductions.
-/

namespace OAI.LinearAlgebra.MatrixExponent
open Filter

variable {F K : Type} [Field F] [Field K] {x y : Wire}

private theorem Labeled.join {k : Val x → Val y → K} {d r B s u : ℕ}
    (h : Labeled (power (power k d) r) B s u) : Labeled (power k (d * r)) B s u := by
  obtain ⟨L, hL, h⟩ := h
  obtain ⟨f, hf, ef⟩ := (Rewire.joinCopies x d r).inverse
  obtain ⟨g, hg, eg⟩ := (Rewire.joinCopies y d r).inverse
  have he : (fun a b => power (power k d) r (f a) (g b)) = power k (d * r) := by
    funext a b
    rw [← power_join, (ef _ a).mpr rfl, (eg _ b).mpr rfl]
  exact ⟨L, hL, he ▸ (h.pre hf).post hg⟩

private theorem stages {n J : ℕ} {B : ℕ → ℕ} {β δ a ξ : ℝ}
    (h : ∀ j : ℕ, j < J → ArityStep K n (B j) (B (j + 1)) (β + (1 + δ) * a * j) δ a ξ)
    (k : Val x → Val y → K) :
    Shaving.Stage (fun j d s u => Labeled (power k d) (B j) s u)
      n (wd x + wd y) J β δ a ξ := by
  intro j d s u M hj _ hk hu hs hn hM he
  obtain ⟨r, s', u', hr, hr', hnet, hsize, hmax⟩ :=
    h j hj _ _ _ s u M hk hu hs hn hM (by simpa only [wd_copies, ← Nat.mul_add, Nat.cast_mul] using he)
  refine ⟨r, s', u', hr, hr', hnet.join, hsize, ?_⟩
  rwa [show β + (1 + δ) * a * (j + 1) = (β + (1 + δ) * a * j) + (1 + δ) * a by ring]

private theorem map_power (f : F →+* K) (k : Val x → Val y → F) (d : ℕ) :
    power (fun a b => f (k a b)) d = fun a b => f (power k d a b) := by
  induction d with
  | zero => simp [power]
  | succ d ih => funext a b; simp only [power, map_mul, ih]

-- Include exposed bits in the cost of the network after descent.
private theorem finish_cost {u s e d v v' D : ℕ} {A C H ρ : ℝ}
    (hA : 1 ≤ A) (hρ : 0 ≤ ρ) (hd : 1 ≤ D) (hD : (D : ℝ) ≤ C * Real.log H)
    (hs : d * e ≤ s) (hv : (v : ℝ) ≤ A * (2 : ℝ) ^ u * s * (1 + (u : ℝ)) ^ ρ)
    (hv' : v' ≤ 288 * D ^ 2 * v) :
    ((v' + d * 2 ^ u * e : ℕ) : ℝ) ≤
      289 * A * C ^ 2 * (Real.log H) ^ 2 * (2 : ℝ) ^ u * s * (1 + (u : ℝ)) ^ ρ := by
  let X := A * (2 : ℝ) ^ u * s * (1 + (u : ℝ)) ^ ρ
  have hX : 0 ≤ X := by unfold X; positivity
  have hrp : 1 ≤ (1 + (u : ℝ)) ^ ρ := Real.one_le_rpow (by simp) hρ
  have hbits : ((d * 2 ^ u * e : ℕ) : ℝ) ≤ X := by
    have hde : (d : ℝ) * e ≤ s := by exact_mod_cast hs
    push_cast
    calc
      _ = 1 * (2 : ℝ) ^ u * (d * (e : ℝ)) * 1 := by ring
      _ ≤ X := by unfold X; gcongr
  have hd' : 1 ≤ (D : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hd)
  have hv'' : (v' : ℝ) ≤ 288 * (D : ℝ) ^ 2 * v := by exact_mod_cast hv'
  rw [Nat.cast_add]
  calc
    _ ≤ 288 * (D : ℝ) ^ 2 * X + (D : ℝ) ^ 2 * X :=
      add_le_add (hv''.trans (mul_le_mul_of_nonneg_left hv (by positivity)))
        (hbits.trans (le_mul_of_one_le_left hX hd'))
    _ = 289 * (D : ℝ) ^ 2 * X := by ring
    _ ≤ 289 * (C * Real.log H) ^ 2 * X := by gcongr
    _ = _ := by unfold X; ring

/-- Compression of arbitrary tensors specializes to the independent lists. -/
theorem Compresses.lists (h : Compresses F) : Compression (Realizes F) := by
  have ht : Tendsto listBits atTop atTop :=
    tendsto_atTop_mono (fun w => show w ≤ listBits w by
      unfold listBits
      have : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by decide)
      nlinarith) tendsto_id
  intro η hη
  obtain ⟨γ, hγ, h⟩ := h η hη
  refine ⟨γ, hγ, fun κ hκ => ?_⟩
  filter_upwards [ht.eventually (h κ hκ)] with w hw t m ht' hreal hm
  obtain ⟨v, hv, rfl⟩ := hreal
  specialize hw _ _ _ v hv
  simp only [wd_lists, wd, add_zero] at hw
  obtain ⟨d, m', hd, hd', ⟨v', hv', heq⟩, hc⟩ :=
    hw (Nat.le_mul_of_pos_left _ ht') hm
  refine ⟨d, m', hd, hd', ⟨v', hv'.power_lists, ?_⟩, ?_⟩
  · simpa only [wd_lists, wd, add_zero, Nat.mul_left_comm, Nat.mul_assoc] using heq
  · simpa only [Nat.cast_mul] using hc

/-- Theorem 2.1 from ordinary-width sorting and the one-stage arity
reduction. Batch lookup, descent and iteration are all proved here. -/
theorem compresses_of_stages {p : ℝ} (hp : 1 < p) (hp' : p < 2)
    (sort : Lookup.Sorting F p) (reduce : ArityReduction F) : Compresses F := by
  obtain ⟨A, hA, lookup⟩ := Lookup.lookup_network hp.le sort
  have hρ : 0 < p - 1 := by linarith
  intro η hη
  obtain ⟨γ, δ, β, hγ, hd, hd', hb, hb', h⟩ := Shaving.shave hρ (by linarith) hη
  obtain ⟨α, hα, step⟩ := reduce δ β hd hd' hb hb'
  obtain ⟨a, J, ha, ha', hJ, hmax, h⟩ := h α hα
  refine ⟨γ, hγ, fun κ hκ => ?_⟩
  obtain ⟨ξ, hξ, h⟩ := h κ hκ
  obtain ⟨C, hC, red⟩ := step a J ha ha' hJ hmax ξ hξ
  filter_upwards [red, h (289 * A * C ^ 2) (by positivity)] with n hn hh x y k v hv
  dsimp only
  intro he hm
  obtain ⟨K, _, _, _, B, hdeg, hstep⟩ := hn
  let e := wd x + wd y
  let k' := fun a b => algebraMap F K (k a b)
  let R := fun j d s u => Labeled (power k' d) (B j) s u
  apply hh (v + e) e (PowerSize k) R he hm
  · exact ⟨1 * v, hv.power 1, by simp [e]⟩
  · obtain ⟨s, hs, hw⟩ := ((hv.map (algebraMap F K)).power 1).wide
    refine ⟨s, 3, ⟨∅, by simp, ?_⟩, by omega, le_rfl⟩
    simpa only [Finset.coe_empty] using hw
  · exact stages hstep k'
  · intro d s u _ hnet
    obtain ⟨L, _, hw⟩ := hnet
    have hw' : d * e ≤ s := by
      simpa only [wd_copies, ← Nat.mul_add] using hw.width
    obtain ⟨v₁, h₁, cost₁⟩ := lookup K inferInstance inferInstance u _ _ _ _ s hw
    have hr := h₁.rewire (Rewire.joinCopies x d (2 ^ u)) (Rewire.joinCopies y d (2 ^ u))
      (power_join k' d (2 ^ u))
    rw [show power k' (d * 2 ^ u) = _ from map_power (algebraMap F K) k _] at hr
    obtain ⟨v₂, h₂, cost₂⟩ := hr.descend
    exact ⟨v₂ + d * 2 ^ u * e, ⟨v₂, h₂, rfl⟩,
      finish_cost hA hρ.le Module.finrank_pos hdeg hw' cost₁ cost₂⟩

end OAI.LinearAlgebra.MatrixExponent
end

/-! unit 1: OAI.LinearAlgebra.MatrixExponent.Tagged.Reduction -/
section
/-! # Width and sorting costs for many independent lists -/

namespace OAI.LinearAlgebra.MatrixExponent.Tagged

open Filter

/-- Two sorting lifts pay for each doubling of the record width. -/
private theorem lift_range {w v k : ℕ} (hw : 5 ≤ w) (h : 2 * (w + v) ≤ 2 ^ k * (w + 1)) :
    2 ^ (2 * k) * (w + v - 2) ≤ 3 ^ (2 * k) * (w - 2) := by
  have hb : w + v - 2 ≤ 2 ^ k * (w - 2) := by
    have hm := h.trans (Nat.mul_le_mul_left (2 ^ k) (show w + 1 ≤ 2 * (w - 2) by omega))
    rw [mul_left_comm (2 ^ k)] at hm
    omega
  calc
    _ ≤ 2 ^ (2 * k) * (2 ^ k * (w - 2)) := Nat.mul_le_mul_left _ hb
    _ = 8 ^ k * (w - 2) := by rw [pow_mul, ← mul_assoc, ← mul_pow]; rfl
    _ ≤ 3 ^ (2 * k) * (w - 2) := by rw [pow_mul]; gcongr; decide

/-- Reserve enough exponent slack to absorb both width doubling and
parallel sort lifting, uniformly in the logarithm `v` of the batch size. -/
theorem parameters {s : ℝ} (hs : 0 < s) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ w : ℕ in atTop, ∀ v : ℕ,
      (v : ℝ) ≤ ((w + 1 : ℕ) : ℝ) ^ (1 + η) →
      ∃ k j : ℕ, 2 * (w + v) ≤ 2 ^ k * (w + 1) ∧ 2 ^ j * (w + v - 2) ≤ 3 ^ j * (w - 2) ∧
        (4 : ℝ) ^ k * 4 ^ j * 100000000 * ((w + 1 : ℕ) : ℝ) ^ η ≤ (w : ℝ) ^ s := by
  let η := s / 15
  have hη : 0 < η := by positivity
  refine ⟨η, hη, ?_⟩
  have ht : Tendsto (fun w : ℕ => (w : ℝ) ^ η) atTop atTop :=
    (tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 5, ht.eventually_ge_atTop (8 ^ 6 * 100000000)] with w hw hlarge
  intro v hv
  have hw' : 5 ≤ (w : ℝ) := by exact_mod_cast hw
  let A := ((w + 1 : ℕ) : ℝ) ^ η
  let z := (w : ℝ) ^ η
  have hA : 1 ≤ A := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ w + 1)) hη.le
  have hAz : A ≤ z ^ 2 := by
    calc
      A ≤ ((w : ℝ) ^ 2) ^ η := Real.rpow_le_rpow (by positivity) (by push_cast; nlinarith) hη.le
      _ = z ^ 2 := by
        rw [← Real.rpow_natCast_mul (by positivity), mul_comm, Real.rpow_mul_natCast (by positivity)]
  obtain ⟨l, hlo, hhi⟩ := exists_nat_pow_near (by linarith : 1 ≤ 4 * A) (by norm_num : 1 < (2 : ℝ))
  let k := l + 1
  have hk : (2 : ℝ) ^ k ≤ 8 * A := by unfold k; rw [pow_succ]; linarith
  have hwidth : 2 * (w + v) ≤ 2 ^ k * (w + 1) := by
    rw [Real.rpow_add (by positivity), Real.rpow_one] at hv
    change (v : ℝ) ≤ ((w + 1 : ℕ) : ℝ) * A at hv
    have hp := mul_le_mul_of_nonneg_right hhi.le (by positivity : (0 : ℝ) ≤ w + 1)
    have : (2 : ℝ) * (w + v) ≤ (2 : ℝ) ^ k * (w + 1) := by
      push_cast at hv
      unfold k
      nlinarith only [hw', hv, hp, hA]
    exact_mod_cast this
  refine ⟨k, 2 * k, hwidth, lift_range hw hwidth, ?_⟩
  calc
    _ = ((2 : ℝ) ^ k) ^ 6 * 100000000 * A := by
      rw [pow_mul, ← mul_pow, pow_right_comm]
      norm_num [A]
    _ ≤ (8 * z ^ 2) ^ 6 * 100000000 * z ^ 2 := by
      gcongr
      exact hk.trans (by gcongr)
    _ = (8 ^ 6 * 100000000) * z ^ 14 := by ring
    _ ≤ z * z ^ 14 := mul_le_mul_of_nonneg_right hlarge (by positivity)
    _ = (w : ℝ) ^ s := by
      rw [← pow_succ', ← Real.rpow_mul_natCast (by positivity : 0 ≤ (w : ℝ))]
      congr 1
      unfold η
      ring

end OAI.LinearAlgebra.MatrixExponent.Tagged
end

section
/-!
# Signed distinctness and permutation verification

Each row of the first list either remains real (weight `-1`) or
receives a dummy flag (weight `1`). If a row is absent from the
second list, summing over its flag gives zero in every characteristic.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Tagged

variable (F : Type) [Field F] {a b : Wire} (E : Val .bit → Val a → Val b)
  (hE : Function.Injective (Function.uncurry E))

include hE in
private theorem enc_eq (p q : Bool) (x y : Val a) :
    E p x = E q y ↔ p = q ∧ x = y := by
  exact (hE.eq_iff (a := (p, x)) (b := (q, y))).trans Prod.ext_iff

open Classical in
private noncomputable def term (B : List (Val a)) (w : ℕ) (A : Val (tree w a)) (z : Val (tree w .bit)) : F :=
  sign F w z * if (B.map (E false)).Disjoint (flatten w (zipRows E w z A)) then 1 else 0

open Classical in
include hE in
private theorem sum_term (B : List (Val a)) (w : ℕ) (A : Val (tree w a)) :
    (∑ z, term F E B w A z) = if flatten w A ⊆ B then 1 else 0 := by
  induction w with
  | zero =>
    rw [Fintype.sum_bool]
    by_cases h : A ∈ B <;>
      simp [term, sign, flatten, zipRows, List.disjoint_singleton, enc_eq E hE, h]
  | succ w ih =>
    have split (z : Val (tree (w + 1) .bit)) :
        term F E B (w + 1) A z = term F E B w A.1 z.1 * term F E B w A.2 z.2 := by
      simp only [term, sign, flatten, zipRows, List.disjoint_append_right, ite_and,
        mul_ite, ite_mul, mul_one, mul_zero, zero_mul]
      simp only [← ite_and, and_comm]
    simp_rw [split]
    rw [Fintype.sum_prod_type, ← Fintype.sum_mul_sum, ih, ih]
    simp only [flatten, List.append_subset, ite_and, ite_mul, one_mul, zero_mul]

include hE in
/-- A signed test of distinctness on twice as many rows checks a permutation.
The first list must have distinct rows, as it does when tagged by position. -/
theorem cancel (w : ℕ) (A B : Val (tree w a)) (hA : (flatten w A).Nodup) :
    (∑ z : Val (tree w .bit), sign F w z *
      (if (flatten (w + 1) (tested E w A B z)).Nodup then 1 else 0)) = permuted F w A B := by
  classical
  have row (p q : Bool) (x y : Val a) (h : E p x = E q y) : x = y :=
    ((enc_eq E hE p q x y).mp h).2
  have inj : Function.Injective (E false) := row false false
  have hd (z : Val (tree w .bit)) := nodup_zipRows E row w z A hA
  simp only [tested, flatten, flatten_mapRows, List.nodup_append', List.nodup_map_iff inj,
    hd, true_and, permuted]
  by_cases hB : (flatten w B).Nodup
  · have hp : (flatten w B).Perm (flatten w A) ↔ flatten w A ⊆ flatten w B :=
      ⟨fun h => h.symm.subset,
       fun h => ((hA.subperm h).perm_of_length_le (by simp [length_flatten])).symm⟩
    simpa only [hB, true_and, hp, term] using sum_term F E hE (flatten w B) w A
  · have hp : ¬ (flatten w B).Perm (flatten w A) := fun h => hB (h.symm.nodup hA)
    simp [hB, hp]

end OAI.LinearAlgebra.MatrixExponent.Tagged
end

section
/-! # Tagged permutation queries from element distinctness -/

namespace OAI.LinearAlgebra.MatrixExponent.Tagged

variable {F : Type} [Field F] {a b : Wire} {w t m : ℕ}

private def distinct (F : Type) [Field F] (w : ℕ) (a : Wire) (x : Val (tree w a))
    (_ : Val .unit) : F :=
  if (flatten w x).Nodup then 1 else 0

private theorem batch_distinct (h : Realizes F w t m) :
    Batch (distinct F w (word (2 * w))) t m := by
  obtain ⟨v, hv, rfl⟩ := h
  refine ⟨v, Nat.le_add_right _ _, hv.rewire (.listCopies w t) (.unitCopies t) ?_⟩
  intro x y
  exact power_distinct F w t x _

private theorem prepare_comp (E : Val .bit → Val (row w a) → Val b)
    (h : Function.Injective (Function.uncurry E)) :
    (fun x y => ∑ z, prepare E F x z * distinct F (w + 1) b z y) = tag F w a := by
  funext x y
  simp only [prepare, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc, ite_mul, one_mul, zero_mul, ← Finset.mul_sum, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  exact cancel F E h w _ _ (label_nodup w x.1)

/-- A network testing `t` lists on independent inputs gives one checking
`t` independently specified permutations. The extra cost is linear in
the total input length and does not depend on the coefficient field. -/
theorem tag_of_distinct (h : Realizes F (w + 1) t m) :
    Batch (tag F w (word (w + 1))) t (m + 3 * t * listBits (w + 1)) := by
  obtain ⟨f, hf, hi⟩ := Rewire.exists_of_width
    (a := .pair .bit (row w (word (w + 1)))) (b := word (2 * (w + 1)))
    (by simp only [wd, wd_word]; omega)
  let E : Val .bit → Val (row w (word (w + 1))) → Val (word (2 * (w + 1))) := fun i x => f (i, x)
  obtain ⟨v, hv, hg⟩ := prepare_net (F := F) E hf
  have hp := (Batch.of_net hg t).comp (batch_distinct h)
  rw [prepare_comp E hi] at hp
  apply hp.mono
  calc
    t * v + m ≤ t * (2 ^ w * (5 * w + 6 * wd (word (w + 1)) + 4)) + m :=
      Nat.add_le_add_right (Nat.mul_le_mul_left t hv) m
    _ ≤ m + 3 * t * listBits (w + 1) := by
      rw [wd_word, listBits, pow_succ]
      ring_nf
      omega

end OAI.LinearAlgebra.MatrixExponent.Tagged
end

section
/-! # Restricting a batch by fixing extra inputs to accepting constants -/

namespace OAI.LinearAlgebra.MatrixExponent.Tagged

variable {F : Type} [Field F] {a : Wire} {s t m : ℕ}

private def repeatRow (x : Val a) : (n : ℕ) → Val (copies a n)
  | 0 => ()
  | n + 1 => (x, repeatRow x n)

private theorem repeat_ok {k : Val a → Val .unit → F} {x : Val a} (h : k x () = 1)
    (n : ℕ) : power k n (repeatRow x n) (unitCopies n) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [power, repeatRow, unitCopies, h, ih, mul_one]

theorem Batch.truncate {k : Val a → Val .unit → F} (h : Batch k t m) (hst : s ≤ t)
    (x : Val a) (hx : k x () = 1) : Batch k s (m + t * wd a) := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hst
  obtain ⟨v, hv, h⟩ := h
  let z := repeatRow x u
  have p := ((literal_net F _ z).par (DNet.id F (copies a s))).pre
    ((Rewire.unit' _).comp (.swap _ _))
  obtain ⟨n, hn, g⟩ := p.post (.appendCopies a u s)
  have out := (Rewire.copiesUnit s).comp (Rewire.unitCopies (s + u))
  refine ⟨n + v, ?_, ?_⟩
  · simp only [wd_copies, add_mul] at hn ⊢
    omega
  · convert g.comp (h.post out) using 1
    funext y r
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← eq_unitCopies _ (appendCopies .unit u s (unitCopies u, r)), power_append]
    rw [repeat_ok hx, one_mul]

theorem tag_truncate {w : ℕ} (h : Batch (tag F w a) t m) (hst : s ≤ t) :
    Batch (tag F w a) s (m + t * 2 ^ w * (w + 2 * wd a)) := by
  let A := (bits (tree w a)).symm (fun _ => false)
  have h' := h.truncate hst (A, label w A) (by simp [tag, permuted])
  apply h'.mono
  simp only [wd, wd_tree, row, wd_word]
  exact le_of_eq (by ring)

end OAI.LinearAlgebra.MatrixExponent.Tagged
end

section
/-! # Transferring a distinctness batch to one large permutation verifier -/

namespace OAI.LinearAlgebra.MatrixExponent.Tagged

variable {F : Type} [Field F] {w t m v k j : ℕ}

private theorem bit_cost (h : Realizes F (w + 1) t m) :
    t * 2 ^ w * (w + 1) ≤ m := by
  obtain ⟨z, _, rfl⟩ := h
  rw [listBits, pow_succ]
  ring_nf
  omega

private theorem small_tags (h : Realizes F (w + 1) t m) (ht : 2 ^ v ≤ t) :
    Batch (tag F w (word (w + 1))) (2 ^ v) (5 * m) := by
  apply (tag_truncate (tag_of_distinct h) ht).mono
  obtain ⟨z, _, rfl⟩ := h
  rw [wd_word, listBits, pow_succ]
  ring_nf
  omega

private theorem slice_cost (k : ℕ) : (6 * k + 2) * 2 ^ k ≤ 8 * 4 ^ k := by
  have hk : k < 2 ^ k := Nat.lt_two_pow_self
  calc
    _ ≤ (8 * 2 ^ k) * 2 ^ k := by gcongr; omega
    _ = _ := by rw [mul_assoc, ← mul_pow]; rfl

/-- The replication exponent is `v`. Using `2^k` slices and `j` column
lifts costs at most a constant times `4^k 4^j` times the initial size. -/
theorem transfer (h : Realizes F (w + 1) t m) (hw : 2 ≤ w) (ht : 2 ^ v ≤ t)
    (hk : 2 * (w + v) ≤ 2 ^ k * (w + 1)) (hj : 2 ^ j * (w + v - 2) ≤ 3 ^ j * (w - 2)) :
    ∃ l ≤ 1000000 * 4 ^ k * 4 ^ j * m,
      Net F (inputs (w + v) (word (w + v))) .unit (tag F (w + v) (word (w + v))) l := by
  let a := row (w + v) (word (w + v))
  have hwidth : wd a = 2 * (w + v) := by simp only [a, wd, wd_word]; omega
  have hpow : 2 ^ k ≤ 4 ^ k := Nat.pow_le_pow_left (by decide) _
  have hunit : w + 1 ≤ 4 ^ k * (w + 1) := Nat.le_mul_of_pos_left _ (by positivity)
  have hwide : wd a ≤ 4 ^ k * (w + 1) := hwidth.le.trans
    (hk.trans (Nat.mul_le_mul_right _ hpow))
  have hbits : 2 ^ v * 2 ^ w * (w + 1) ≤ m :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ht)).trans (bit_cost h)
  have htag : Batch (tag F w a) (2 ^ v) (21 * 4 ^ k * m) := by
    refine (tag_slices (small_tags h ht) k (by rw [wd_word, hwidth]; exact hk)).mono ?_
    rw [wd_word]
    calc
      _ ≤ 4 ^ k * (5 * m) + (8 * 4 ^ k) * 2 ^ v * 2 ^ w * (2 * (w + 1)) := by
        have := slice_cost k
        gcongr
        omega
      _ = 4 ^ k * (5 * m) + 16 * 4 ^ k * (2 ^ v * 2 ^ w * (w + 1)) := by ring
      _ ≤ 4 ^ k * (5 * m) + 16 * 4 ^ k * m := by gcongr
      _ = _ := by ring
  obtain ⟨o, cmp⟩ := exists_comparator F a
  let : LinearOrder (Val a) := o
  have hs := Columns.sort_lift_iterate hw j hj (sort_of_tag htag cmp)
  have H : wd a + w + 100 * (wd a + 1) + 1 ≤ 203 * (4 ^ k * (w + 1)) := by omega
  have hs' := hs.mono (n := 203021 * 4 ^ k * 4 ^ j * m) (by
    calc
      _ ≤ 4 ^ j * (21 * 4 ^ k * m + 1000 * 2 ^ v * 2 ^ w * (203 * (4 ^ k * (w + 1)))) := by gcongr
      _ = 4 ^ j * (21 * 4 ^ k * m + 203000 * 4 ^ k * (2 ^ v * 2 ^ w * (w + 1))) := by ring
      _ ≤ 4 ^ j * (21 * 4 ^ k * m + 203000 * 4 ^ k * m) := by gcongr
      _ = _ := by ring)
  obtain ⟨l, hl, hl'⟩ := tag_of_sort hs'
  refine ⟨l, hl.trans ?_, hl'⟩
  have he : w + v + wd (word (w + v)) ≤ 4 ^ k * (w + 1) := by rw [wd_word]; omega
  calc
    _ ≤ 2 * (203021 * 4 ^ k * 4 ^ j * m) + 3 * 2 ^ (w + v) * (4 ^ k * (w + 1)) := by gcongr
    _ = 2 * (203021 * 4 ^ k * 4 ^ j * m) + 3 * 4 ^ k * (2 ^ v * 2 ^ w * (w + 1)) := by rw [pow_add]; ring
    _ ≤ 2 * (203021 * 4 ^ k * 4 ^ j * m) + 3 * 4 ^ k * (4 ^ j * m) := by
      have : m ≤ 4 ^ j * m := Nat.le_mul_of_pos_left _ (by positivity)
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (hbits.trans this)) _
    _ ≤ _ := by ring_nf; omega

end OAI.LinearAlgebra.MatrixExponent.Tagged
end

section
/-!
# From tagged permutations to independent lists

A batch of size `t` gives one permutation verifier on
`2^(w + floor (log₂ t))` rows at list width `w+1`. The cost of
lifting the sort and slicing the payload is absorbed by the assumed
power-of-logarithm lower bound.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Tagged

open Filter

private theorem space {w v t : ℕ} (hw : 2 ≤ w) (ht : t < 2 ^ (v + 1)) :
    t * listBits (w + 1) < 100 * 2 ^ (w + v) * (w + v) := by
  calc
    _ < 2 ^ (v + 1) * listBits (w + 1) := Nat.mul_lt_mul_of_pos_right ht (by unfold listBits; positivity)
    _ = 2 ^ (w + v) * (8 * (w + 1)) := by unfold listBits; rw [pow_add, pow_add, pow_add]; ring
    _ ≤ 2 ^ (w + v) * (100 * (w + v)) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

variable {F : Type} [Field F]

/-- The exact-network lower bound with a superpolynomial range of batch sizes. -/
theorem manyList_full (h : Hard F) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ w : ℕ in atTop, ∀ t m : ℕ,
      1 ≤ t → (t : ℝ) ≤ (2 : ℝ) ^ ((w : ℝ) ^ (1 + η)) → Realizes F w t m →
      (t : ℝ) * listBits w * (w : ℝ) ^ η < m := by
  obtain ⟨σ, hs, hlower⟩ := h
  obtain ⟨η, hη, hparam⟩ := parameters hs
  obtain ⟨W, hW⟩ := eventually_atTop.mp (hlower.and hparam)
  refine ⟨η, hη, ?_⟩
  filter_upwards [eventually_ge_atTop (W + 3)] with n hn t m ht hmax hnet
  obtain ⟨w, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let v := Nat.log 2 t
  have hv : 2 ^ v ≤ t := Nat.pow_log_le_self _ (by omega)
  have hv' : (v : ℝ) ≤ ((w + 1 : ℕ) : ℝ) ^ (1 + η) := by
    apply (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp
    rw [Real.rpow_natCast]
    exact (show (2 : ℝ) ^ v ≤ t by exact_mod_cast hv).trans hmax
  obtain ⟨k, j, hk, hj, he⟩ := (hW w (by omega)).2 v hv'
  obtain ⟨l, hl, hperm⟩ := transfer hnet (by omega) hv hk hj
  have hsize : (t : ℝ) * listBits (w + 1) < 100 * (2 : ℝ) ^ (w + v) * (w + v : ℕ) := by
    exact_mod_cast space (by omega : 2 ≤ w) (Nat.lt_pow_succ_log_self (by decide : 1 < 2) t)
  let C := 1000000 * (4 : ℝ) ^ k * 4 ^ j
  have hC : 0 < C := by unfold C; positivity
  apply (mul_lt_mul_iff_right₀ hC).mp
  calc
    _ < C * (100 * (2 : ℝ) ^ (w + v) * (w + v : ℕ) * ((w + 1 : ℕ) : ℝ) ^ η) := by gcongr
    _ = (2 : ℝ) ^ (w + v) * (w + v : ℕ) *
        ((4 : ℝ) ^ k * 4 ^ j * 100000000 * ((w + 1 : ℕ) : ℝ) ^ η) := by unfold C; ring
    _ ≤ (2 : ℝ) ^ (w + v) * (w + v : ℕ) * (w : ℝ) ^ σ := by gcongr
    _ ≤ (2 : ℝ) ^ (w + v) * (w + v : ℕ) * ((w + v : ℕ) : ℝ) ^ σ := by gcongr; omega
    _ ≤ l := (hW (w + v) (by omega)).1 l hperm
    _ ≤ C * m := by unfold C; exact_mod_cast hl

/-- Restrict the batch sizes to those needed by the compression iteration. -/
theorem manyList_of_tag (h : Hard F) : ManyList (Realizes F) := by
  obtain ⟨η, he, hl⟩ := manyList_full h
  refine ⟨η, he, ?_⟩
  have grow := (tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop
  filter_upwards [hl, eventually_ge_atTop 1, grow.eventually_ge_atTop 3] with w hlow hw hg t m ht hi hr
  have hw' : 0 < (w : ℝ) := by exact_mod_cast hw
  have ht' : t ≤ 2 ^ (w + w + w) := by
    apply hi.trans
    unfold listBits
    rw [pow_add, pow_add]
    gcongr
    · exact Nat.le_pow hw
    · exact Nat.lt_two_pow_self.le
  have hmax : (t : ℝ) ≤ (2 : ℝ) ^ ((w : ℝ) ^ (1 + η)) := by
    calc
      _ ≤ (2 : ℝ) ^ (w + w + w) := by exact_mod_cast ht'
      _ ≤ _ := by
        rw [← Real.rpow_natCast, Real.rpow_add hw', Real.rpow_one]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        push_cast
        change 3 ≤ (w : ℝ) ^ η at hg
        nlinarith
  exact (hlow t m ht hmax hr).trans_le (by linarith)

end OAI.LinearAlgebra.MatrixExponent.Tagged
end

/-! unit 2: OAI.LinearAlgebra.MatrixExponent.Transcript.Route.Choices -/
/-!
# Unique codes for expansion choices

Dependent sums concatenate stage codes. Products assign a separate
field to each independent local choice. Out-of-range indices are
rejected and padding gives no extra multiplicity.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Transcript

structure Selector (I C : Type) where
  write : I → C
  read : C → Option I
  valid : ∀ c i, read c = some i ↔ c = write i

namespace Selector

variable {I C D : Type}

theorem injective (S : Selector I C) : Function.Injective S.write := by
  intro i j he
  exact Option.some.inj (((S.valid _ i).mpr rfl).symm.trans ((S.valid _ j).mpr he))

def ordinal (n k : ℕ) (h : n ≤ k) : Selector (Fin n) (Fin k) where
  write := Fin.castLE h
  read c := if hc : c.val < n then some ⟨c.val, hc⟩ else none
  valid c i := by
    split
    · simp only [Option.some.injEq, Fin.ext_iff, Fin.val_castLE]
    · rename_i hc
      simp only [reduceCtorEq, false_iff]
      rintro rfl
      exact hc i.isLt

def relabel (S : Selector I C) (e : C ≃ D) : Selector I D where
  write i := e (S.write i)
  read d := S.read (e.symm d)
  valid d i := by rw [S.valid, e.symm_apply_eq]

/-- A branch can determine the next menu. -/
def bind {J : I → Type} (S : Selector I C) (T : ∀ i, Selector (J i) D) :
    Selector (Σ i, J i) (C × D) where
  write i := (S.write i.1, (T i.1).write i.2)
  read c := (S.read c.1).bind fun i => ((T i).read c.2).map (Sigma.mk i)
  valid c i := by
    rcases c with ⟨a, b⟩
    rcases i with ⟨i, j⟩
    constructor
    · intro h
      obtain ⟨x, hx, hy⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨y, he, hij⟩ := Option.map_eq_some_iff.mp hy
      cases hij
      exact Prod.ext ((S.valid _ _).mp hx) (((T i).valid _ _).mp he)
    · intro h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      rw [(S.valid _ i).mpr rfl, Option.bind_some, ((T i).valid _ j).mpr rfl]
      rfl

/-- Independent local codes may have different lengths. -/
def family {A : Type} [Fintype A] {I C : A → Type} (S : ∀ a, Selector (I a) (C a)) :
    Selector (∀ a, I a) (∀ a, C a) where
  write i a := (S a).write (i a)
  read c := if h : ∀ a, ((S a).read (c a)).isSome
    then some (fun a => ((S a).read (c a)).get (h a)) else none
  valid c i := by
    constructor
    · split
      · rename_i h
        intro eq
        cases Option.some.inj eq
        funext a
        exact ((S a).valid _ _).mp (Option.some_get _).symm
      · simp
    · rintro rfl
      have h (a : A) : (S a).read ((S a).write (i a)) = some (i a) := ((S a).valid _ _).mpr rfl
      simp [h]

noncomputable section
open scoped Classical

theorem sum [Fintype C] [Fintype I] {F : Type} [AddCommMonoid F] (S : Selector I C)
    (f : I → F) : ∑ c, (S.read c).elim 0 f = ∑ i, f i := by
  have he (c : C) : (S.read c).elim 0 f = ∑ i, if c = S.write i then f i else 0 := by
    simp_rw [← S.valid]
    cases S.read c <;> simp
  simp_rw [he]
  rw [Finset.sum_comm]
  simp

end
end Selector
end OAI.LinearAlgebra.MatrixExponent.Transcript

/-! unit 3: OAI.LinearAlgebra.MatrixExponent.Transcript.Route.Packets -/
section
/-!
# Matching uniquely addressed messages

The active and direction bits precede the payload and identifier.
Only the two flags and the identifier are sent through the ordinary
sorting network. Reversing active directions must permute the full
records, so both ends carry identical data.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Transcript.Messages

abbrev row (H w : ℕ) := word (H + w + 2)

def identifier (H : ℕ) : (w : ℕ) → Val (word (H + w)) → Val (word H)
  | 0, x => x
  | w + 1, x => identifier H w x.2

def header (H w : ℕ) (x : Val (row H w)) : Val (word (H + 2)) :=
  (x.1, x.2.1, identifier H w x.2.2)

def reverse (H w : ℕ) (x : Val (row H w)) : Val (row H w) :=
  (x.1, if x.1 then !x.2.1 else x.2.1, x.2.2)

def valid (j H w : ℕ) (x : Val (tree j (row H w))) : Prop :=
  ((flatten j x).map (header H w)).Nodup ∧ ((flatten j x).map (reverse H w)).Perm (flatten j x)

theorem reverse_involutive (H w : ℕ) : Function.Involutive (reverse H w) := by
  rintro ⟨_ | _, b, y⟩ <;> simp [reverse]

theorem valid_iff (j H w : ℕ) (x : Val (tree j (row H w))) :
    valid j H w x ↔ ((flatten j x).map (header H w)).Nodup ∧
      ∀ r ∈ flatten j x, r.1 = true → reverse H w r ∈ flatten j x := by
  constructor
  · exact fun h => ⟨h.1, fun _ hr _ => h.2.subset (List.mem_map_of_mem hr)⟩
  · rintro ⟨hn, hm⟩
    refine ⟨hn, ?_⟩
    have hd := (hn.of_map (header H w)).map (reverse_involutive H w).injective
    apply (hd.subperm ?_).perm_of_length_le (by simp)
    rintro _ h
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
    cases ha : r.1
    · have he : reverse H w r = r := by
        unfold reverse
        rw [if_neg (by simp [ha])]
      rw [he]
      exact hr
    · exact hm r hr ha

variable (F : Type) [Field F]

private theorem id_net (H w : ℕ) :
    DNet F (word (H + w)) (word H) (identifier H w) (H + w) := by
  induction w with
  | zero => exact (DNet.id F (word H)).mono (by simp)
  | succ w ih =>
    have t := ((DNet.discard F .bit).par ih).post ((Rewire.swap _ _).comp (.unit _))
    exact t.mono (by simp [wd]; omega)

private theorem header_net (H w : ℕ) :
    DNet F (row H w) (word (H + 2)) (header H w) (H + w + 2) := by
  have bit := DNet.id F .bit
  exact (bit.par (bit.par (id_net F H w))).mono (by simp [wd]; omega)

theorem reverse_net (H w : ℕ) : DNet F (row H w) (row H w) (reverse H w) (H + w + 6) := by
  have gate := DNet.table F (.pair .bit .bit) .bit
    (fun x => if x.1 then !x.2 else x.2) (by decide)
  have t := ((DNet.fst F .bit .bit).pair gate).par (DNet.id F (word (H + w)))
  exact ((t.pre (.assoc' _ _ _)).post (.assoc _ _ _)).mono (by simp [wd]; omega)

open Classical in
theorem net {F : Type} [Field F] {j H w m : ℕ} (ht : Radix.Tag F j (H + w + 2) m) :
    ∃ v ≤ m + 10000 * 2 ^ j * (w + (1 + H) * (j + 1) ^ 2),
      Net F (tree j (word (H + w + 2))) .unit (fun x _ => if valid j H w x then 1 else 0) v := by
  let t := tree j (row H w)
  have heads := (Tagged.mapRows_net (header_net F H w) j).comp (nodup_net F j (H + 2))
  have pair := (DNet.id F t).pair (Tagged.mapRows_net (reverse_net F H w) j)
  obtain ⟨r, hr, prep⟩ := pair.pair heads
  obtain ⟨k, v, hk, hv, hcheck⟩ := Install.blind ht
  have pin := Net.table (F := F) .bit .unit (fun b _ => if b then 1 else 0) (by decide)
  have h := prep.comp (((Install.uncurry hk).par pin).post (.unit' _))
  refine ⟨r + (v + wd t + 1), ?_, ?_⟩
  · have := Nat.two_pow_pos j
    simp only [t, row, wd_tree] at hr ⊢
    rw [wd_word] at hr ⊢
    ring_nf at hr hv ⊢
    omega
  · convert h using 1
    funext x _
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      decide_eq_true_eq, Tagged.flatten_mapRows]
    by_cases hn : ((flatten j x).map (header H w)).Nodup
    · rw [hcheck _ _ (hn.of_map _)]
      simp [valid, Tagged.permuted, Tagged.flatten_mapRows, hn]
    · simp [valid, hn]

end OAI.LinearAlgebra.MatrixExponent.Transcript.Messages
end

section
/-!
# Equality links implemented by packets

Select the headers and their pairing before reading payloads. Once
those headers are checked, the global permutation test imposes exactly
the indicated bit equalities between opposite ends of each active key.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Transcript.Messages

def appendWord (H : ℕ) : (w : ℕ) → Val (word w) → Val (word H) → Val (word (H + w))
  | 0, _, a => a
  | w + 1, x, a => (x.1, appendWord H w x.2 a)

def assemble {H w : ℕ} (a : Val (word (H + 2))) (v : Val (word w)) : Val (row H w) :=
  (a.1, a.2.1, appendWord H w v a.2.2)

def opposite {H : ℕ} (a : Val (word (H + 2))) : Val (word (H + 2)) :=
  (a.1, if a.1 then !a.2.1 else a.2.1, a.2.2)

theorem header_assemble {H w : ℕ} (a : Val (word (H + 2))) (v : Val (word w)) :
    header H w (assemble a v) = a := by
  suffices identifier H w (appendWord H w v a.2.2) = a.2.2 by
    exact Prod.ext rfl (Prod.ext rfl this)
  induction w with
  | zero => rfl
  | succ w ih => exact ih v.2

theorem reverse_assemble {H w : ℕ} (a : Val (word (H + 2))) (v : Val (word w)) :
    reverse H w (assemble a v) = assemble (opposite a) v := rfl

theorem assemble_injective {H w : ℕ} (a : Val (word (H + 2))) :
    Function.Injective (assemble (w := w) a) := by
  suffices Function.Injective (fun x => appendWord H w x a.2.2) from
    fun _ _ h => this (congrArg (fun k => k.2.2) h)
  induction w with
  | zero => exact fun _ _ _ => Subsingleton.elim _ _
  | succ w ih =>
    intro x y h
    change (x.1, appendWord H w x.2 a.2.2) = (y.1, appendWord H w y.2 a.2.2) at h
    exact Prod.ext (Prod.mk.inj h).1 (ih (Prod.mk.inj h).2)

structure Delivery (j H : ℕ) where
  head : Fin (2 ^ j) → Val (word (H + 2))
  unique : Function.Injective head
  peer : Fin (2 ^ j) → Fin (2 ^ j)
  pairs : ∀ i, (head i).1 = true → head (peer i) = opposite (head i)

namespace Delivery
variable {j H w : ℕ} (p : Delivery j H)

theorem valid_iff {m : Val (tree j (row H w))} (v : Fin (2 ^ j) → Val (word w))
    (hm : flatten j m = List.ofFn (fun i => assemble (p.head i) (v i))) :
    valid j H w m ↔ ∀ i, (p.head i).1 = true → v (p.peer i) = v i := by
  rw [Messages.valid_iff, hm, List.map_ofFn]
  have hu : (List.ofFn (header H w ∘ fun i => assemble (p.head i) (v i))).Nodup := by
    rw [show (header H w ∘ fun i => assemble (p.head i) (v i)) = p.head from
      funext fun i => header_assemble _ _]
    exact List.nodup_ofFn.mpr p.unique
  refine ⟨?_, fun h => ⟨hu, ?_⟩⟩
  · intro h i hi
    have he := h.2 _ (List.mem_ofFn.mpr ⟨i, rfl⟩) hi
    obtain ⟨k, hk⟩ := List.mem_ofFn.mp he
    rw [reverse_assemble, ← p.pairs _ hi] at hk
    have h' := congrArg (header H w) hk
    simp only [header_assemble] at h'
    have := p.unique h'
    subst k
    exact assemble_injective _ hk
  · intro r hr hi
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
    exact List.mem_ofFn.mpr ⟨p.peer i, by rw [p.pairs i hi, h i hi, reverse_assemble]⟩

variable {A : Type} (tap : Fin (2 ^ j) → slots (word w) → A)

def link (a b : A) : Prop :=
  ∃ i k, (p.head i).1 = true ∧ tap (p.peer i) k = a ∧ tap i k = b

theorem checks {m : Val (tree j (row H w))} (z : A → Bool)
    (hm : flatten j m = List.ofFn (fun i =>
      assemble (p.head i) ((bits (word w)).symm (z ∘ tap i)))) :
    valid j H w m ↔ ∀ a b, p.link tap a b → z a = z b := by
  rw [p.valid_iff _ hm]
  constructor
  · rintro h _ _ ⟨i, k, hi, rfl, rfl⟩
    exact congrFun ((bits (word w)).symm.injective (h i hi)) k
  · intro h i hi
    exact congrArg (bits (word w)).symm (funext fun k => h _ _ ⟨i, k, hi, rfl, rfl⟩)

end Delivery
end OAI.LinearAlgebra.MatrixExponent.Transcript.Messages
end

/-! unit 4: OAI.LinearAlgebra.MatrixExponent.Transcript.Seats -/
section
/-!
# Canonical dyadic allocation

A slot contains a processor number or a sentinel larger than every
processor number. Ordering the slots of each capacity makes the assignment
unique. Otherwise the contraction could count a transcript several times.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Transcript
open Finset

def seats (P V j : ℕ) := min P (2 * V / 2 ^ j)

abbrev Slot (P V k : ℕ) := Σ j : Fin (k + 1), Fin (seats P V j.val)

def capacity {P V k : ℕ} (s : Slot P V k) := 2 ^ s.1.val

theorem card_slots (P V k : ℕ) : Fintype.card (Slot P V k) ≤ (k + 1) * P := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  calc
    _ ≤ ∑ _ : Fin (k + 1), P := sum_le_sum fun _ _ => min_le_left _ _
    _ = _ := by simp

theorem sum_capacity (P V k : ℕ) : ∑ s : Slot P V k, capacity s ≤ (k + 1) * (2 * V) := by
  rw [Fintype.sum_sigma]
  calc
    _ ≤ ∑ _ : Fin (k + 1), 2 * V := by
      apply sum_le_sum
      intro j _
      simp only [capacity, sum_const, card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]
      exact (Nat.mul_le_mul_right _ (min_le_right _ _)).trans (Nat.div_mul_le_self _ _)
    _ = _ := by simp

variable {P V k : ℕ}

/-- All processors charged in the dyadic interval ending at `2^j`. -/
def bucket (charge : Fin P → ℕ) (j : ℕ) := univ.filter fun i => Nat.clog 2 (charge i) = j

theorem pow_clog_le_twice {x : ℕ} (hx : 0 < x) : 2 ^ Nat.clog 2 x ≤ 2 * x := by
  by_cases h : 1 < x
  · have hlt := Nat.pow_pred_clog_lt_self (b := 2) (by decide) h
    have hpos : 0 < Nat.clog 2 x := Nat.clog_pos (by decide) h
    rw [show Nat.clog 2 x = (Nat.clog 2 x).pred + 1 from (Nat.succ_pred_eq_of_pos hpos).symm, pow_succ']
    omega
  · have : x = 1 := by omega
    subst x
    decide

theorem bucket_capacity {charge : Fin P → ℕ} (hpos : ∀ i, 0 < charge i)
    (hsum : ∑ i, charge i ≤ V) (j : ℕ) : (bucket charge j).card ≤ seats P V j := by
  apply le_min
  · simpa using (bucket charge j).card_le_univ
  · apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    calc
      _ = ∑ _ ∈ bucket charge j, 2 ^ j := by simp
      _ ≤ ∑ i ∈ bucket charge j, 2 * charge i := by
        refine sum_le_sum fun i hi => ?_
        rw [← (mem_filter.mp hi).2]
        exact pow_clog_le_twice (hpos i)
      _ ≤ ∑ i, 2 * charge i := sum_le_sum_of_subset (subset_univ _)
      _ ≤ 2 * V := by simp only [two_mul, sum_add_distrib]; omega

/-- Every listed processor occurs once, in the initial sorted segment.
The last element of `Fin (P+1)` denotes an unused slot. -/
def OrderedSeats {n : ℕ} (s : Finset (Fin P)) (f : Fin n → Fin (P + 1)) : Prop :=
  Monotone f ∧ (∀ x, (∃ i, f i = x.castSucc) ↔ x ∈ s) ∧
    ∀ i j, f i = f j → f i ≠ Fin.last P → i = j

theorem unique_seats {n : ℕ} (s : Finset (Fin P)) (hs : s.card ≤ n) :
    ∃! f : Fin n → Fin (P + 1), OrderedSeats s f := by
  let seq := s.orderEmbOfFin rfl
  let f (i : Fin n) := if hi : i.val < s.card then (seq ⟨i, hi⟩).castSucc else Fin.last P
  have good : OrderedSeats s f := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij
      by_cases h : j.val < s.card
      · have h' : i.val < s.card := lt_of_le_of_lt hij h
        simp only [f, dif_pos h, dif_pos h']
        exact seq.monotone hij
      · rw [show f j = Fin.last P by simp [f, h]]; exact Fin.le_last _
    · intro x
      constructor
      · rintro ⟨i, he⟩
        have hi : i.val < s.card := by
          by_contra! hh
          rw [show f i = Fin.last P by simp [f, hh.not_gt]] at he
          exact Fin.castSucc_ne_last x he.symm
        simp only [f, dif_pos hi, Fin.castSucc_inj] at he
        exact he ▸ s.orderEmbOfFin_mem rfl _
      · intro hx
        obtain ⟨j, hj⟩ := (s.orderIsoOfFin rfl).surjective ⟨x, hx⟩
        refine ⟨Fin.castLE hs j, ?_⟩
        simp only [f, Fin.val_castLE, dif_pos j.isLt, Fin.eta]
        exact congrArg (fun p : s => p.val.castSucc) hj
    · intro i j he hi
      have h₁ : i.val < s.card := by by_contra! h; exact hi (dif_neg h.not_gt)
      have h₂ : j.val < s.card := by by_contra! h; exact hi (he.trans (dif_neg h.not_gt))
      simp only [f, dif_pos h₁, dif_pos h₂, Fin.castSucc_inj] at he
      exact Fin.ext (congrArg (fun z : Fin s.card => z.val) (seq.injective he))
  refine ⟨f, good, fun g hg => funext fun i => ?_⟩
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have aux (a b : Fin n → Fin (P + 1)) (ha : OrderedSeats s a) (hb : OrderedSeats s b)
        (prev : ∀ j, j < i → a j = b j) : ¬a i < b i := by
      intro h
      have hlast : a i ≠ Fin.last P := ne_of_lt (h.trans_le (Fin.le_last _))
      obtain ⟨x, hx⟩ := Fin.exists_castSucc_eq.mpr hlast
      obtain ⟨j, hj⟩ := (hb.2.1 x).mpr ((ha.2.1 x).mp ⟨i, hx.symm⟩)
      have hji : j < i := lt_of_not_ge (fun hle => (hb.1 hle).not_gt (hj.trans hx ▸ h))
      have eq : a i = a j := hx.symm.trans (hj.symm.trans (prev j hji).symm)
      exact hji.ne' (ha.2.2 i j eq hlast)
    exact le_antisymm (le_of_not_gt (aux f g good hg (fun j hj => (ih j hj).symm)))
      (le_of_not_gt (aux g f hg good ih))

end OAI.LinearAlgebra.MatrixExponent.Transcript
end

section
/-!
# Realizing a weighted sum of products

Each factor receives its own list of argument positions from a common
tape. Positions may be repeated or unused. Summation is over all private
bits, with multiplicity, in the ground field.
-/

namespace OAI.LinearAlgebra.MatrixExponent

variable {F : Type} [Field F] {a b : Wire} {u s : ℕ} {L : Set (Table F)}

theorem Wide.mono {k : Val a → Val b → F} (h : Wide F u L a b k s)
    {v : ℕ} {T : Set (Table F)} (hu : u ≤ v) (hL : L ⊆ T) : Wide F v T a b k s := by
  induction h with
  | empty => exact .empty
  | table _ _ _ hw h => exact .table _ _ _ (hw.trans hu) (h.imp_right fun ht => hL ht)
  | par _ _ ih ig => exact ih.par ig
  | comp _ _ ih ig => exact ih.comp ig
  | trace _ ih => exact ih.trace
  | pre _ hr ih => exact ih.pre hr
  | post _ hr ih => exact ih.post hr

theorem Net.includeWide {k : Val a → Val b → F} (h : Net F a b k s) (hu : 3 ≤ u) :
    ∃ t ≤ 4 * s, Wide F u L a b k t := by
  obtain ⟨t, ht, hw⟩ := h.wide
  exact ⟨t, ht, hw.mono hu (Set.empty_subset _)⟩

theorem Wide.trivalent {k : Val a → Val b → F} (h : Wide F 3 L a b k s) :
    ∃ v ≤ s, Net F a b k v := by
  obtain ⟨G, he, had, hc⟩ := h.diagram
  refine ⟨Fintype.card G.V, ?_, he ▸ G.net (fun v => (had v).1)⟩
  rw [← hc]
  unfold Diagram.cost
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact Nat.le_add_right _ _

namespace Transcript

open Install

variable {I : Type} [Fintype I] (A : I → Wire) (k : (i : I) → Val (A i) → F)
variable (cost : I → ℕ)

-- Collect the factor tables first. Duplicating the tape once per factor
-- would charge the entire tape even for a local read.
private theorem collect {c : Wire} (read : (i : I) → slots (A i) → slots c)
    (h : ∀ i, ∃ t ≤ cost i, Wide F u L (A i) .unit (fun x _ => k i x) t) :
    ∃ (d : Wire) (r : slots d → slots c) (f : Val d → F) (t : ℕ),
      Wide F u L d .unit (fun x _ => f x) t ∧
      t ≤ ∑ i, cost i ∧ ∀ x, f (project r x) = ∏ i, k i (project (read i) x) := by
  classical
  generalize (Finset.univ : Finset I) = S
  induction S using Finset.induction_on with
  | empty => exact ⟨.unit, Empty.elim, fun _ => 1, 0, .empty, by simp, by simp⟩
  | @insert i S hi ih =>
    obtain ⟨d, r, f, t, hf, ht, he⟩ := ih
    obtain ⟨n, hn, hk⟩ := h i
    refine ⟨.pair (A i) d, Sum.elim (read i) r, fun x => k i x.1 * f x.2, n + t,
      (hk.par hf).post (.unit' _), by rw [Finset.sum_insert hi]; omega, ?_⟩
    intro x
    rw [Finset.prod_insert hi, ← he]
    rfl

variable {c : Wire} (read : (i : I) → slots (A i) → slots (.pair (.pair a b) c))

def value (x : Val a) (y : Val b) :=
  ∑ z : Val c, ∏ i, k i (project (read i) ((x, y), z))

private theorem close (hu : 3 ≤ u) {v : ℕ} (f : Val (.pair (.pair a b) c) → F)
    (hf : Wide F u L (.pair (.pair a b) c) .unit (fun x _ => f x) v) :
    ∃ s ≤ v + 4 * (wd b + wd c), Wide F u L a b (fun x y => ∑ z : Val c, f ((x, y), z)) s := by
  obtain ⟨t, ht, cup⟩ := (Net.cup F b).includeWide (L := L) hu
  have ones (d : Wire) : Net F .unit d (fun _ _ => 1) (wd d) := by
    induction d with
    | bit => exact .table _ _ _ (by decide)
    | unit => exact .empty
    | pair _ _ ih ig => simpa only [wd, one_mul] using (ih.par ig).pre (.unit' _)
  obtain ⟨q, hq, free⟩ := (ones c).includeWide (L := L) hu
  have h₁ := ((hf.par free).pre (.unit' _)).trace
  have h₂ := (((h₁.par cup).pre (.unit' _)).post ((Rewire.unit' _).comp (.swap _ _))).trace
  refine ⟨v + q + t, by omega, ?_⟩
  simpa only [mul_one, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] using h₂

theorem wide (hu : 3 ≤ u)
    (h : ∀ i, ∃ t ≤ cost i, Wide F u L (A i) .unit (fun x _ => k i x) t) :
    ∃ s ≤ 8 * (wd a + wd b + wd c) + 9 * ∑ i, cost i, Wide F u L a b (value A k read) s := by
  obtain ⟨d, r, f, t, hf, ht, he⟩ := collect A k cost read h
  obtain ⟨n, hn, hp⟩ := project_net F r
  obtain ⟨v, hv, hp⟩ := hp.includeWide (L := L) hu
  have hall : Wide F u L (.pair (.pair a b) c) .unit
      (fun x _ => ∏ i, k i (project (read i) x)) (v + t) := by
    simpa only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, he]
      using hp.comp hf
  obtain ⟨s, hs, hw⟩ := close hu _ hall
  have hw' := hf.width
  simp only [wd] at hn hw'
  exact ⟨s, by omega, hw⟩

theorem net (h : ∀ i, ∃ t ≤ cost i, Net F (A i) .unit (fun x _ => k i x) t) :
    ∃ s ≤ 8 * (wd a + wd b + wd c) + 36 * ∑ i, cost i, Net F a b (value A k read) s := by
  have hw (i : I) : ∃ n ≤ 4 * cost i, Wide F 3 ∅ (A i) .unit (fun x _ => k i x) n := by
    obtain ⟨t, ht, hn⟩ := h i
    obtain ⟨n, hm, hn⟩ := hn.wide
    exact ⟨n, hm.trans (Nat.mul_le_mul_left _ ht), hn⟩
  obtain ⟨t, ht, hn⟩ := wide A k _ read le_rfl hw
  obtain ⟨s, hs, h⟩ := hn.trivalent
  rw [← Finset.mul_sum] at ht
  exact ⟨s, by omega, h⟩

end Transcript
end OAI.LinearAlgebra.MatrixExponent
end

/-! # A fixed weighted transcript on named bits -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Transcript
open Install Classical

variable {F I X Y : Type} [Field F] [Fintype I] [Fintype X] [Fintype Y]
variable {Z : I → Type} [∀ i, Fintype (Z i)]

/-- A value for each possible assignment, obtained by summing over all
hidden bits. Each local factor addresses the public or the hidden tape. -/
def weightedSum (k : (i : I) → (Z i → Bool) → F) (read : (i : I) → Z i → X ⊕ Y)
    (x : X → Bool) : F :=
  ∑ y : Y → Bool, ∏ i, k i (Sum.elim x y ∘ read i)

/-- The cost here counts all ports, including both ends of every wire. -/
def WideWeight (F : Type) [Field F] (u : ℕ) (L : Set (Table F))
    {X : Type} (f : (X → Bool) → F) (m : ℕ) : Prop :=
  ∀ (a : Wire) (i : X ≃ slots a), ∃ v ≤ m, Wide F u L a .unit (fun x _ => f (bits a x ∘ i)) v

variable {u : ℕ} {L : Set (Table F)}

omit [Fintype X] in
theorem of_weight {f : (X → Bool) → F} {n : ℕ} (hu : 3 ≤ u) (h : Weight F f n) :
    WideWeight F u L f (4 * n) := by
  intro a i
  obtain ⟨w, hw, h⟩ := h a i
  obtain ⟨v, hv, h⟩ := h.includeWide (L := L) hu
  exact ⟨v, hv.trans (Nat.mul_le_mul_left 4 hw), h⟩

variable (k : (i : I) → (Z i → Bool) → F) (read : (i : I) → Z i → X ⊕ Y) (cost : I → ℕ)

theorem wide_sum (hu : 3 ≤ u) (h : ∀ i, WideWeight F u L (k i) (cost i)) :
    WideWeight F u L (weightedSum k read)
      (8 * (Fintype.card X + Fintype.card Y) + 9 * ∑ i, cost i) := by
  intro a ix
  let c := word (Fintype.card Y)
  let iy : Y ≃ slots (word (Fintype.card Y)) := Fintype.equivOfCardEq (by simp)
  let A := fun i => word (Fintype.card (Z i))
  let iz (i : I) : Z i ≃ slots (word (Fintype.card (Z i))) := Fintype.equivOfCardEq (by simp)
  let f (i : I) (x : Val (A i)) := k i (bits (A i) x ∘ iz i)
  let place : X ⊕ Y → slots (.pair (.pair a .unit) c) :=
    Sum.elim (fun x => .inl (.inl (ix x))) (fun y => .inr (iy y))
  let r (i : I) := place ∘ read i ∘ (iz i).symm
  obtain ⟨s, hs, hv⟩ := wide A f cost r hu (fun i => h i _ (iz i))
  refine ⟨s, by simpa [wd, c, Fintype.card_congr ix] using hs, ?_⟩
  have he : value (a := a) (b := .unit) (c := c) A f r = fun x _ => weightedSum k read (bits a x ∘ ix) := by
    funext x t
    unfold value weightedSum
    let e := (bits c).trans (iy.symm.arrowCongr (Equiv.refl Bool))
    refine @Fintype.sum_equiv (Val c) (Y → Bool) F (valFintype c) _ _ e _ _ ?_
    intro y
    apply Finset.prod_congr rfl
    intro i _
    apply congrArg (k i)
    funext z
    simp only [Function.comp_apply, bits_project, r, Equiv.symm_apply_apply]
    cases read i z <;> rfl
  rwa [he] at hv

theorem weight_sum (h : ∀ i, Weight F (k i) (cost i)) :
    Weight F (weightedSum k read) (8 * (Fintype.card X + Fintype.card Y) + 36 * ∑ i, cost i) := by
  intro a ix
  obtain ⟨s, hs, hw⟩ := wide_sum k read (fun i => 4 * cost i) le_rfl
    (fun i => of_weight (L := ∅) le_rfl (h i)) a ix
  obtain ⟨t, ht, hn⟩ := hw.trivalent
  rw [← Finset.mul_sum] at hs
  exact ⟨t, by omega, hn⟩

end OAI.LinearAlgebra.MatrixExponent.Transcript
end

/-! unit 5: OAI.LinearAlgebra.MatrixExponent.Diagram.Pad -/
section
/-! # Removing scalar stations from a diagram -/

namespace OAI.LinearAlgebra.MatrixExponent.Diagram

variable {F : Type} {a b : Wire} (G : Diagram F a b)

private theorem slot_pos {d : Wire} (i : slots d) : 0 < wd d :=
  (card_slots d) ▸ Fintype.card_pos_iff.mpr ⟨i⟩

private def keepSlots (d : G.V → Wire) (h : ∀ v, wd (d v) ≤ G.arity v) :
    (Σ v : {v // 0 < G.arity v}, slots (d v.val)) ≃ Σ v, slots (d v) where
  toFun i := ⟨i.1.val, i.2⟩
  invFun i := ⟨⟨i.1, (slot_pos i.2).trans_le (h i.1)⟩, i.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Every wire end already belongs to a station of positive arity. -/
abbrev prune : Diagram F a b where
  V := {v : G.V // 0 < G.arity v}
  E := G.E
  table v := G.table v.val
  src := (G.keepSlots (fun v => (G.table v).1) (fun _ => Nat.le_add_right _ _)).trans G.src
  dst := (G.keepSlots (fun v => (G.table v).2.1) (fun _ => Nat.le_add_left _ _)).trans G.dst

theorem arity_prune (v : G.prune.V) : G.prune.arity v = G.arity v.val := rfl

theorem source_prune (e : G.E) : (G.prune.source e).val = G.source e := rfl

theorem target_prune (e : G.E) : (G.prune.target e).val = G.target e := rfl

private theorem scalar_vertex (v : G.V) (hv : ¬0 < G.arity v)
    (x x' : Val a) (y y' : Val b) (z z' : G.E → Bool) :
    G.vertex x y z v = G.vertex x' y' z' v := by
  unfold vertex
  apply congrArg₂ (G.table v).2.2 <;> apply congrArg <;> funext i
  · exact (hv ((slot_pos i).trans_le (Nat.le_add_right _ _))).elim
  · exact (hv ((slot_pos i).trans_le (Nat.le_add_left _ _))).elim

/-- The product of the removed tables is independent of all bit assignments.
It may vanish, so we factor it out without dividing by it. -/
theorem eval_prune [Field F] : ∃ c : F, ∀ x y, c * G.prune.eval x y = G.eval x y := by
  classical
  let x₀ := (bits a).symm (fun _ => false)
  let y₀ := (bits b).symm (fun _ => false)
  refine ⟨∏ v : {v // ¬0 < G.arity v}, G.vertex x₀ y₀ (fun _ => false) v.val, ?_⟩
  intro x y
  rw [eval, eval, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [mul_comm, ← Fintype.prod_subtype_mul_prod_subtype (fun v => 0 < G.arity v)
    (G.vertex x y z)]
  apply congrArg
  exact Finset.prod_congr rfl fun v _ => G.scalar_vertex v.val v.property _ _ _ _ _ _

end OAI.LinearAlgebra.MatrixExponent.Diagram
end

/-! # Independent copies of a directed network -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagram
open Classical Diagonal

variable {F I : Type} {n : ℕ} {a b : Wire} (G : Diagram F a b) (c : I ≃ Fin n)

private def collect (Z : G.V → Type) : (Σ q : I × G.V, Z q.2) ≃ I × (Σ v, Z v) where
  toFun q := (q.1.1, ⟨q.1.2, q.2⟩)
  invFun q := ⟨(q.1, q.2.1), q.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def io (d : Wire) (Z : G.V → Type) (p : (Σ v, Z v) ≃ slots d ⊕ G.E) :
    (Σ q : I × G.V, Z q.2) ≃ slots (copies d n) ⊕ (I × G.E) :=
  (G.collect Z).trans <| ((Equiv.refl I).prodCongr p).trans <|
    (Equiv.prodSumDistrib _ _ _).trans <|
      (((c.prodCongr (.refl _)).trans (port d n).symm).sumCongr (.refl _))

abbrev replicate [Fintype I] : Diagram F (copies a n) (copies b n) where
  V := I × G.V
  E := I × G.E
  table v := G.table v.2
  src := G.io c a (fun v => slots (G.table v).1) G.src
  dst := G.io c b (fun v => slots (G.table v).2.1) G.dst

private theorem read_io (d : Wire) (Z : G.V → Type) (p : (Σ v, Z v) ≃ slots d ⊕ G.E)
    (x : Fin n → Val d) (z : I → G.E → Bool) (i : I) (v : G.V) (t : Z v) :
    Sum.elim (bits (copies d n) (bundle d n x)) (Function.uncurry z)
      (G.io c d Z p ⟨(i, v), t⟩) = Sum.elim (bits d (x (c i))) (z i) (p ⟨v, t⟩) := by
  change Sum.elim _ _ (Sum.map _ _ (Equiv.prodSumDistrib I _ _ (i, p ⟨v, t⟩))) = _
  cases p ⟨v, t⟩ with
  | inl s =>
    change bits (copies d n) (bundle d n x) ((port d n).symm (c i, s)) = _
    simp [bits_bundle]
  | inr e => rfl

private theorem bundle_surj (d : Wire) (n : ℕ) : Function.Surjective (bundle d n) := by
  intro x
  let v := fun i => (bits d).symm (fun s => bits (copies d n) x ((port d n).symm (i, s)))
  refine ⟨v, (bits _).injective (funext fun s => ?_)⟩
  simp only [bits_bundle, v, Equiv.apply_symm_apply, Prod.mk.eta, Equiv.symm_apply_apply]

variable [Fintype I]

@[simp] theorem source_replicate (i : I) (e : G.E) :
    (G.replicate c).source (i, e) = (i, G.source e) := rfl

@[simp] theorem target_replicate (i : I) (e : G.E) :
    (G.replicate c).target (i, e) = (i, G.target e) := rfl

theorem vertex_replicate (x : Fin n → Val a) (y : Fin n → Val b) (z : I → G.E → Bool)
    (i : I) (v : G.V) :
    (G.replicate c).vertex (bundle a n x) (bundle b n y) (Function.uncurry z) (i, v) =
      G.vertex (x (c i)) (y (c i)) (z i) v := by
  unfold vertex
  apply congrArg₂ (G.table v).2.2 <;> apply congrArg <;> funext t
  · exact G.read_io c a _ G.src x z i v t
  · exact G.read_io c b _ G.dst y z i v t

private theorem eval_curry [Field F] {E : Type} [Fintype E] (e : G.E ≃ I × E) (x : Val a) (y : Val b) :
    G.eval x y = ∑ z : I → E → Bool, ∏ v, G.vertex x y (Function.uncurry z ∘ e) v := by
  let q := (e.arrowCongr (Equiv.refl Bool)).trans (Equiv.curry I E Bool)
  unfold eval
  rw [← q.symm.sum_comp]
  rfl

theorem eval_replicate [Field F] : (G.replicate c).eval = power G.eval n := by
  funext x y
  obtain ⟨X, rfl⟩ := bundle_surj _ _ x
  obtain ⟨Y, rfl⟩ := bundle_surj _ _ y
  rw [power_bundle, ← c.prod_comp]
  rw [eval_curry (G.replicate c) (I := I) (E := G.E) (Equiv.refl _)]
  unfold eval
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [Fintype.prod_prod_type]
  exact Finset.prod_congr rfl (fun i _ => Finset.prod_congr rfl
    (fun v _ => G.vertex_replicate c X Y z i v))

end OAI.LinearAlgebra.MatrixExponent.Diagram
end

section
/-! # Deterministic circuits with a specified set of additional tables -/

namespace OAI.LinearAlgebra.MatrixExponent

variable {F : Type} [Field F]

def DWide (F : Type) [Field F] (u : ℕ) (L : Set (Table F))
    (a b : Wire) (f : Val a → Val b) (m : ℕ) : Prop :=
  ∃ s ≤ m, Wide F u L a b (fun x y => if f x = y then 1 else 0) s

namespace DWide
variable {u m n : ℕ} {L : Set (Table F)} {a b c d : Wire}
variable {f : Val a → Val b}

theorem mono (h : DWide F u L a b f m) (hv : m ≤ n) : DWide F u L a b f n :=
  let ⟨s, hs, hw⟩ := h
  ⟨s, hs.trans hv, hw⟩

theorem pre {g : Val b → Val c} (h : DWide F u L b c g m) (k : Rewire a b f) :
    DWide F u L a c (fun x => g (f x)) m :=
  let ⟨s, hs, hw⟩ := h
  ⟨s, hs, hw.pre k⟩

theorem post {g : Val b → Val c} (h : DWide F u L a b f m) (k : Rewire b c g) :
    DWide F u L a c (fun x => g (f x)) m := by
  obtain ⟨s, hs, hw⟩ := h
  obtain ⟨_, hk, he⟩ := k.inverse
  exact ⟨s, hs, by simpa only [he] using hw.post hk⟩

theorem comp {g : Val b → Val c} (h : DWide F u L a b f m) (k : DWide F u L b c g n) :
    DWide F u L a c (fun x => g (f x)) (m + n) := by
  obtain ⟨s, hs, hw⟩ := h
  obtain ⟨t, ht, hv⟩ := k
  refine ⟨s + t, Nat.add_le_add hs ht, ?_⟩
  simpa only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    using hw.comp hv

theorem par {g : Val c → Val d} (h : DWide F u L a b f m) (k : DWide F u L c d g n) :
    DWide F u L (.pair a c) (.pair b d) (fun x => (f x.1, g x.2)) (m + n) := by
  obtain ⟨s, hs, hw⟩ := h
  obtain ⟨t, ht, hv⟩ := k
  refine ⟨s + t, Nat.add_le_add hs ht, ?_⟩
  simpa only [Prod.ext_iff, ite_and, ite_mul, one_mul, zero_mul] using hw.par hv

theorem of_dnet (hu : 3 ≤ u) (h : DNet F a b f m) : DWide F u L a b f (4 * m) := by
  obtain ⟨s, hs, hw⟩ := h
  obtain ⟨v, hv, hv'⟩ := hw.includeWide (L := L) hu
  exact ⟨v, hv.trans (Nat.mul_le_mul_left _ hs), hv'⟩

theorem many (h : DWide F u L a b f m) (t : ℕ) :
    DWide F u L (copies a t) (copies b t) (mapCopies f t) (t * m) := by
  induction t with
  | zero => exact ⟨0, Nat.zero_le _, Wide.empty⟩
  | succ t ih => rw [Nat.succ_mul, Nat.add_comm (t * m)]; exact h.par ih

def columnModel (F : Type) [Field F] (u : ℕ) (L : Set (Table F)) : Columns.Model :=
  ⟨DWide F u L, pre, post, comp, mono⟩

end DWide
end OAI.LinearAlgebra.MatrixExponent
end

/-!
# Padding ordered bundles of parallel wires

Collect the bits between each ordered pair of stations, then extend
their binary word by zeros. Empty bundles remain empty.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagram

open Finset Sphere.Layout
open scoped Classical

variable {F : Type} {a b : Wire} (G : Diagram F a b)

def width (v w : G.V) : ℕ := Fintype.card {e // G.source e = v ∧ G.target e = w}

def padWidth (R n : ℕ) : ℕ := n + if R ∣ n then 0 else R - n % R

@[simp] theorem padWidth_zero (R : ℕ) : padWidth R 0 = 0 := by simp [padWidth]

theorem le_padWidth (R n : ℕ) : n ≤ padWidth R n := Nat.le_add_right _ _

theorem padWidth_le (R n : ℕ) : padWidth R n ≤ n + R := by
  unfold padWidth
  split_ifs <;> omega

theorem dvd_padWidth {R : ℕ} (hR : 0 < R) (n : ℕ) : R ∣ padWidth R n := by
  unfold padWidth
  split_ifs with hd
  · simpa using hd
  · refine ⟨n / R + 1, ?_⟩
    rw [mul_add, mul_one]
    have := Nat.mod_add_div n R
    have := Nat.mod_lt n hR
    omega

private abbrev Bundle (p : G.V × G.V) := {e // G.source e = p.1 ∧ G.target e = p.2}

private def padCode (R : ℕ) (p : G.V × G.V) :
    (G.Bundle p → Bool) ↪ (Fin (padWidth R (G.width p.1 p.2)) → Bool) where
  toFun z i := if hi : i.val < G.width p.1 p.2 then
    z ((Fintype.equivFin (G.Bundle p)).symm ⟨i.val, hi⟩) else false
  inj' x y he := by
    funext e
    let i := Fintype.equivFin (G.Bundle p) e
    have hi : i.val < G.width p.1 p.2 := i.isLt
    have h := congrFun he ⟨i.val, hi.trans_le (le_padWidth R _)⟩
    simp only [dif_pos hi] at h
    change x ((Fintype.equivFin _).symm i) = y ((Fintype.equivFin _).symm i) at h
    simpa only [i, Equiv.symm_apply_apply] using h

private def bundleBits : (∀ p, G.Bundle p → Bool) ≃ (G.E → Bool) where
  toFun z e := z (G.source e, G.target e) ⟨e, rfl, rfl⟩
  invFun z _ e := z e.val
  left_inv z := by
    funext p e
    rcases p with ⟨v, w⟩
    rcases e with ⟨e, hv, hw⟩
    cases hv
    cases hw
    rfl
  right_inv _ := rfl

private abbrev padded (R : ℕ) : Bundled F a b where
  V := G.V
  E := G.V × G.V
  state p := G.Bundle p → Bool
  width p := padWidth R (G.width p.1 p.2)
  code := G.padCode R
  src := Prod.fst
  dst := Prod.snd
  left i := (G.src.symm (.inl i)).1
  right i := (G.dst.symm (.inl i)).1
  station v x y z := G.vertex x y (G.bundleBits z) v
  locality v x y z x' y' z' hx hy hz := by
    apply G.local_weight
    · rintro (i | e) hi
      · exact hx i hi
      · exact congrFun (hz (G.source e, G.target e) (.inl hi)) ⟨e, rfl, rfl⟩
    · rintro (i | e) hi
      · exact hy i hi
      · exact congrFun (hz (G.source e, G.target e) (.inr hi)) ⟨e, rfl, rfl⟩

variable [Field F]

abbrev pad (R : ℕ) : Diagram F a b := (G.padded R).diagram

theorem eval_pad (R : ℕ) : (G.pad R).eval = G.eval := by
  refine (G.padded R).eval_diagram.trans ?_
  let : DecidableEq (G.V × G.V) := Classical.typeDecidableEq _
  funext x y
  unfold Bundled.eval eval
  apply Fintype.sum_equiv G.bundleBits
  exact fun _ => rfl

theorem width_pad (R : ℕ) (v w : G.V) :
    (G.pad R).width v w = padWidth R (G.width v w) := by
  trans ∑ p : G.V × G.V, if p.1 = v ∧ p.2 = w then padWidth R (G.width p.1 p.2) else 0
  · exact (G.padded R).card_bits (fun p => p.1 = v ∧ p.2 = w)
  · rw [Fintype.sum_prod_type]
    simp [ite_and]

theorem divisible_pad {R : ℕ} (hR : 0 < R) (v w : G.V) : R ∣ (G.pad R).width v w := by
  rw [width_pad]
  exact dvd_padWidth hR _

theorem contact_pad (R : ℕ) (e : (G.pad R).E) :
    ∃ t : G.E, G.source t = (G.pad R).source e ∧ G.target t = (G.pad R).target e := by
  have hp : 0 < G.width e.1.1 e.1.2 := by
    have he : 0 < padWidth R (G.width e.1.1 e.1.2) := Nat.zero_lt_of_lt e.2.isLt
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn, padWidth_zero] at he
    exact he.false
  obtain ⟨t⟩ := Fintype.card_pos_iff.mp hp
  exact ⟨t.val, t.property⟩

private def outerArity (v : G.V) :=
  Fintype.card {i // (G.src.symm (.inl i)).1 = v} +
  Fintype.card {i // (G.dst.symm (.inl i)).1 = v}

omit [Field F] in
private theorem arity_width (v : G.V) :
    G.arity v = G.outerArity v + ∑ w, (G.width v w + G.width w v) := by
  have row : (∑ w, G.width v w) = ∑ e, if G.source e = v then 1 else 0 := by
    simp only [width, Fintype.card_subtype, card_filter]
    rw [sum_comm]
    simp [and_comm (a := G.source _ = v), ite_and]
  have col : (∑ w, G.width w v) = ∑ e, if G.target e = v then 1 else 0 := by
    simp only [width, Fintype.card_subtype, card_filter]
    rw [sum_comm]
    simp [ite_and]
  rw [sum_add_distrib, row, col, ← G.degree, Fintype.card_subtype, card_filter, Fintype.sum_sum_type]
  simp only [outerArity, Fintype.card_subtype, card_filter, Fintype.sum_sum_type, station,
    Sum.elim_inl, Sum.elim_inr, source, target]
  ac_rfl

private theorem arity_pad_eq (R : ℕ) (v : G.V) :
    (G.pad R).arity v = G.outerArity v +
      ∑ w, (padWidth R (G.width v w) + padWidth R (G.width w v)) := by
  rw [arity_width]
  congr 1
  apply sum_congr rfl
  intro w _
  rw [width_pad, width_pad]

theorem arity_le_pad (R : ℕ) (v : G.V) : G.arity v ≤ (G.pad R).arity v := by
  rw [arity_pad_eq, arity_width]
  exact Nat.add_le_add_left (sum_le_sum fun w _ =>
    Nat.add_le_add (le_padWidth R (G.width v w)) (le_padWidth R (G.width w v))) _

theorem arity_pad (R : ℕ) (v : G.V) :
    (G.pad R).arity v ≤ G.arity v + 2 * R * Fintype.card {w // 0 < G.width v w ∨ 0 < G.width w v} := by
  rw [arity_pad_eq, arity_width, Fintype.card_subtype, card_filter, mul_sum, add_assoc,
    ← sum_add_distrib]
  apply Nat.add_le_add_left
  apply sum_le_sum
  intro w _
  split_ifs with hw
  · have := padWidth_le R (G.width v w)
    have := padWidth_le R (G.width w v)
    omega
  · have h₁ : G.width v w = 0 := by omega
    have h₂ : G.width w v = 0 := by omega
    simp [h₁, h₂]

theorem arity_pad_le_twice (R : ℕ) (h : ∀ v w, 0 < G.width v w → R ≤ G.width v w) (v : G.V) :
    (G.pad R).arity v ≤ 2 * G.arity v := by
  have hw (v w : G.V) : padWidth R (G.width v w) ≤ 2 * G.width v w := by
    by_cases hz : G.width v w = 0
    · simp [hz]
    · have := h v w (Nat.pos_of_ne_zero hz)
      have := padWidth_le R (G.width v w)
      omega
  rw [arity_pad_eq, arity_width, mul_add, mul_sum]
  apply Nat.add_le_add (by omega)
  exact sum_le_sum fun w _ => by rw [mul_add]; exact Nat.add_le_add (hw v w) (hw w v)

end OAI.LinearAlgebra.MatrixExponent.Diagram
end


