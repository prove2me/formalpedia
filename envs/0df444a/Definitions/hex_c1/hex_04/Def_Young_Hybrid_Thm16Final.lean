-- Prove2me | Definitions.hex_c1.hex_04.Def_Young_Hybrid_Thm16Final
-- name    : Young_Hybrid_Thm16Final
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:29:28.872503+00:00
-- url     : https://prove2.me/theorems/c104be1d-fea5-5b67-9849-4ffce32da989
-- title:
--   Young hybrid large sieve: Thm16Final definitions
-- statement:
--   Definitions for module `Thm16Final` of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
--
--   This bundle declares:
--
--   - `Young.Hybrid.DeltaPrimeWin`: $\bar{\Delta '}(Q_0, k, T, N) \le  D$ with window $W$: $\Delta '(R, k, U, M) \le  D$ for $Q_0 \le  R \le  Q_0W$, $T \le  U \le  TW$, $N \le  M \le  NW$.
--   - `Young.Hybrid.Theorem16''`: **Young's Theorem 1.6** in the range $N \le  Q^2kT$, with the window $W = (QkTN)^\varepsilon $: $\Delta _\Theta (Q, k, T, N) \ll  (QkTN)^\varepsilon  [Q^2kT + (Q^2kT/N) \bar{\Delta '}(N/(kQT), k, T, N)]$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/Thm16Final.lean

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_77.hex_1b.Def_Young_Hybrid_Averaging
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
import Definitions.hex_29.hex_c2.Def_Young_Hybrid_MainAssembly
import Definitions.hex_b0.hex_b8.Def_Young_Hybrid_MainDBil
import Definitions.hex_a3.hex_97.Def_Young_Hybrid_MainKey
import Definitions.hex_83.hex_e8.Def_Young_Hybrid_MainOm
import Definitions.hex_31.hex_d4.Def_Young_Hybrid_MainPair
import Definitions.hex_9f.hex_37.Def_Young_Hybrid_MainReduce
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
import Definitions.hex_8f.hex_1a.Def_Young_Hybrid_SInftyBox
import Definitions.hex_0f.hex_86.Def_Young_Hybrid_SInftyCount
import Definitions.hex_32.hex_fa.Def_Young_Hybrid_SInftyDetect
import Definitions.hex_64.hex_d3.Def_Young_Hybrid_SInftyDual
import Definitions.hex_70.hex_57.Def_Young_Hybrid_SInftyFam
import Definitions.hex_85.hex_5f.Def_Young_Hybrid_SInftyLine
import Definitions.hex_b2.hex_96.Def_Young_Hybrid_SInftyMainShift
import Definitions.hex_14.hex_90.Def_Young_Hybrid_SInftyNear
import Definitions.hex_45.hex_21.Def_Young_Hybrid_SInftyPieces
import Definitions.hex_04.hex_fe.Def_Young_Hybrid_SInftyPrim
import Definitions.hex_f8.hex_1c.Def_Young_Hybrid_SInftyReduce
import Definitions.hex_7b.hex_d0.Def_Young_Hybrid_SInftySep
import Definitions.hex_c1.hex_e6.Def_Young_Hybrid_SInftyTotal
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Definitions.hex_8b.hex_34.Def_Young_Hybrid_ShiftT
import Definitions.hex_c9.hex_de.Def_Young_Hybrid_SmoothCount
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_1a.hex_1c.Def_Young_Hybrid_Thm16Smooth
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_0f.hex_74.Def_Young_Hybrid_WHatDecay
import Definitions.hex_42.hex_25.Def_Young_Hybrid_WeightBil
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

/-!
# Young's Theorem 1.6, assembled

* `Theorem16''`: Theorem 1.6 in the range `N ≤ Q²kT`, with the `ε`-window of `\bar{Δ'}` taken
  as `W = (QkTN)^ε` (`DeltaPrimeWin`). Young's proof inflates `R` and `U` by `(QkTN)^{O(ε)}`,
  which this window absorbs; the window `(Q₀²kTN)^ε` of `Theorem16'` (with `Q₀ = N/(kQT)`) can
  be smaller than `1` and then says nothing.
* `theorem16''_prim`: **Theorem 1.6 for primitive `θ`**, from the smooth bound
  `exists_smooth_core`, with the edge cases (small `QkTN`, `Y > Q/4`, `T < 2`) done separately.
* `h1_caseI''`, `theorem11_of_prim''`: the bootstrap with `Theorem16''`, so Theorem 1.1 follows
  from Theorem 1.5 (`Theorem15' primΘ`) alone: `theorem11_of_theorem15'`.
-/

open Finset Real

namespace Young.Hybrid

variable {Θ : ThetaSel}

/-- `\bar{Δ'}(Q₀, k, T, N) ≤ D` with window `W`: `Δ'(R, k, U, M) ≤ D` for `Q₀ ≤ R ≤ Q₀W`,
`T ≤ U ≤ TW`, `N ≤ M ≤ NW`. -/
def DeltaPrimeWin (W Q₀ : ℝ) (k : ℕ) (T N D : ℝ) : Prop :=
  ∀ R U M : ℝ, Q₀ ≤ R → R ≤ Q₀ * W → T ≤ U → U ≤ T * W → N ≤ M → M ≤ N * W →
    DeltaPrimeBound R k U M D

/-- **Young's Theorem 1.6** in the range `N ≤ Q²kT`, with the window `W = (QkTN)^ε`:
`Δ_Θ(Q, k, T, N) ≪ (QkTN)^ε [Q²kT + (Q²kT/N) \bar{Δ'}(N/(kQT), k, T, N)]`. -/
def Theorem16'' (Θ : ThetaSel) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ (Q T N : ℝ) (k : ℕ), 1 ≤ Q → 1 ≤ k → 1 ≤ T → 1 ≤ N →
    N ≤ Q ^ 2 * k * T → ∀ D : ℝ, 0 ≤ D →
      DeltaPrimeWin ((Q * k * T * N) ^ ε) (N / (k * Q * T)) k T N D →
        YoungBound Θ Q k T N (C * (Q * k * T * N) ^ ε * (Q ^ 2 * k * T + Q ^ 2 * k * T / N * D))













/-! ### Theorem 1.6 -/



/-! ### The bootstrap with `Theorem16''` -/











end Young.Hybrid


