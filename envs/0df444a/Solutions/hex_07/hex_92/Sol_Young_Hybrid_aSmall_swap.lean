-- Prove2me | solution 1 for Young.Hybrid.aSmall_swap
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:50:04.337278+00:00
-- url     : https://prove2.me/submissions/d0e0ed82-b0c1-4c71-9a37-77cde7ab885d

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_fd.hex_50.Def_Young_Hybrid_CharDetect
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_35.hex_1b.Def_Young_Hybrid_DeltaSep
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_bd.hex_fd.Def_Young_Hybrid_DyadicPartition
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_9d.hex_07.Def_Young_Hybrid_GcdParam
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_31.hex_d4.Def_Young_Hybrid_MainPair
import Definitions.hex_ce.hex_b9.Def_Young_Hybrid_MellinShift
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_fc.hex_57.Def_Young_Hybrid_Prop53Bound
import Definitions.hex_87.hex_f8.Def_Young_Hybrid_Prop53Chars
import Definitions.hex_b0.hex_f8.Def_Young_Hybrid_Prop53Expand
import Definitions.hex_5e.hex_7c.Def_Young_Hybrid_Prop53Regroup
import Definitions.hex_15.hex_24.Def_Young_Hybrid_Prop53Sep
import Definitions.hex_7e.hex_d8.Def_Young_Hybrid_Prop53Shift
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_32.hex_fa.Def_Young_Hybrid_SInftyDetect
import Definitions.hex_64.hex_d3.Def_Young_Hybrid_SInftyDual
import Definitions.hex_b2.hex_96.Def_Young_Hybrid_SInftyMainShift
import Definitions.hex_04.hex_fe.Def_Young_Hybrid_SInftyPrim
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Definitions.hex_c9.hex_de.Def_Young_Hybrid_SmoothCount
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_0f.hex_74.Def_Young_Hybrid_WHatDecay
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_09.hex_d6.Thm_Young_Hybrid_conj_kap0
import Mathlib

/-!
# The two residue terms as pair sums (blueprint, Section 5.5)

Both residue terms, `S^{(0)}_{≤Y}` (`smallPart … mainF`) and the residue part of `O₊`
(`mainInfF`), are written as `Q k w̃(1) P(1) Σ_{x,y} α_x \bar α_y W(log(a₁b₂/a₂b₁)) A(x, y)` with
explicit per-pair weights `aSmall` and `aInf`, built from the common kernel
`κ₀(c, K) = ν_c(1) δ^{(c)}_K(1) / φ(c)`.

* `mellinW_wDual_one`: `w̃^♯(1) = 2 w̃(1)`, so the prefactors `(Qk/2) w̃^♯(1)` and `Qk w̃(1)` agree.
* `smallPart_main_eq`: the pair form of `S^{(0)}_{≤Y}`.
-/

open Finset Complex
open scoped ComplexConjugate

namespace Young.Hybrid










section inf
open ArithmeticFunction
open scoped ArithmeticFunction.Moebius











end inf














theorem smallCond_comm {Y : ℝ} {k r : ℕ} {x : Σ j : ℕ, DirichletCharacter ℂ j} {u v : ℕ × ℕ}
    (h : smallCond Y k r x u v) : smallCond Y k r x v u := by
  obtain ⟨h1, ⟨h2, h3⟩, h4, h5⟩ := h
  refine ⟨h1, ⟨?_, h3.symm⟩, ?_, h5⟩
  · rw [← ZMod.isUnit_iff_coprime] at h2 ⊢
    rw [show ((v.1 * u.2 : ℕ) : ZMod (r * k)) = ((u.1 * v.2 : ℕ) : ZMod (r * k)) from h3.symm] at h2
    simpa [mul_comm] using h2
  · have : k * (v.1 * v.2 * u.1 * u.2) = k * (u.1 * u.2 * v.1 * v.2) := by ring
    rw [this]; exact h4









end Young.Hybrid



open Finset Complex
open scoped ComplexConjugate
open Young
open Young.Hybrid

open scoped Classical in
theorem solution (Q Y : ℝ) (k : ℕ) (u v : ℕ × ℕ) :
    aSmall Q Y k v u = conj (aSmall Q Y k u v) := by
  unfold aSmall
  rw [map_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [map_sum]
  refine sum_congr rfl fun r _ ↦ ?_
  have hiff : smallCond Y k r x v u ↔ smallCond Y k r x u v := ⟨smallCond_comm, smallCond_comm⟩
  by_cases h : smallCond Y k r x u v
  · rw [if_pos (hiff.2 h), if_pos h]
    simp only [map_mul, conj_kap0, Complex.conj_conj]
    have : k * (v.1 * v.2 * u.1 * u.2) = k * (u.1 * u.2 * v.1 * v.2) := by ring
    rw [this]; ring
  · rw [if_neg (fun h' ↦ h (hiff.1 h')), if_neg h, map_zero]
