-- Prove2me | Definitions.hex_96.hex_e8.Def_FourBlockIP350_MN_Spec
-- name    : FourBlockIP350_MN_Spec
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T17:40:52.113297+00:00
-- url     : https://prove2.me/theorems/96e89ab9-9026-46fd-b7eb-235346bbb287
-- title:
--   Oracle specifications for the 4-block algorithm
-- statement:
--   Specifications and basic facts used in the correctness proof of the 4-block algorithm of `FourBlockIP350_MN_Alg`.
--
--   1. $\mathrm{VWSpec}(vw)$ states that the oracle $vw$ returns, for a generalized $n$-fold program with finite bounds and a padding word that is long enough, the optimal value together with an optimal witness, or reports infeasibility. This is Theorem 2.8 of the paper, specialized to the programs produced by fixing the global variables.
--   2. $\mathrm{CMSpec}(d,\rho,J,m)$ states that $m$ returns a minimizer of $w\mapsto J(c,w)$ over $\{w\in\mathbb Z^{d}:\|w\|_2\le\rho\}$ whenever this function is discrete convic and the padding is at least $2^{2^{4d+16}}$. This is Theorem 2.9 of the paper.
--   3. The truncated and recession instances encode 4-block programs, and the parameter bounds (Graver bound, IDP period, padding requirement) are monotone in $\bar\Delta$.
--
--   These predicates separate the two black boxes of the paper from the rest of the argument. The main correctness theorem is proved for arbitrary oracles satisfying them.
-- source:
--   Jansen, Ohnesorge, Wambsganz, A Fixed-Parameter Algorithm for 4-Block Integer Programming, Theorems 2.8 and 2.9 (p. 6)

import Mathlib
import Definitions.hex_50.hex_5a.Def_FourBlockIP350_MN_Alg
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Definitions.hex_e8.hex_b6.Def_FourBlockIP350_Main_OracleMachine
import Definitions.hex_e7.hex_1c.Def_FourBlockIP350_Main_Decomposition

namespace FourBlockIP350.MN
open FourBlockIP350.Main FourBlockIP350.NF OAI.MetricKMedian.Binary
  OAI.MetricKMedian.Binary.Automatic
open scoped BigOperators
def truncI {k n : ℕ} (I : FourBlock k n) (Γ : ℤ) : FourBlock k n :=
  { I with
    lower := fun j => some (tLoL Γ (epOf (I.lower j)) (epOf (I.upper j)))
    upper := fun j => some (tHiL Γ (epOf (I.lower j)) (epOf (I.upper j))) }
def recI {k n : ℕ} (I : FourBlock k n) (Γ : ℤ) : FourBlock k n :=
  { I with
    b := 0
    lower := fun j => some (if (epOf (I.lower j)).1 then 0 else -Γ)
    upper := fun j => some (if (epOf (I.upper j)).1 then 0 else Γ) }
def VWSpec (vw : VW) : Prop :=
  ∀ (k n Δ : ℕ), 0 < k → 0 < n → 0 < Δ → ∀ I : FourBlock k n, I.localPart.Bounded Δ →
    GoodBox I → ∀ (x : ZVec k) (pad : List Unit), vwNeed k Δ ≤ pad.length →
    ∃ y : LocalCol k n → ℤ, ∃ v : ℤ, Attains I x y ∧ F I x = ((v : ℝ) : EReal) ∧
      vw (data4 I, List.ofFn x, pad) = (v, vecOf y)
def CMSpec {β : Type} (d ρ : β → ℕ) (J : β × List ℤ → ℤ) (m : β × List Unit → List ℤ) : Prop :=
  ∀ (ctx : β) (pad : List Unit), 0 < d ctx → convNeed (d ctx) ≤ pad.length →
    DiscreteConvic (BallLattice (d ctx) (ρ ctx)) (fun w => ((J (ctx, List.ofFn w) : ℤ) : ℝ)) →
    ∃ z : ZVec (d ctx), m (ctx, pad) = List.ofFn z ∧ z ∈ BallLattice (d ctx) (ρ ctx) ∧
      ∀ w ∈ BallLattice (d ctx) (ρ ctx), J (ctx, List.ofFn z) ≤ J (ctx, List.ofFn w)
theorem data4_trunc {k n : ℕ} (I : FourBlock k n) (Γ : ℤ) :
    data4 (truncI I Γ) = truncL (data4 I) Γ := by
  simp only [data4, truncL, truncI, Data4.k, Data4.n, Data4.rows, Data4.b, Data4.c, Data4.lo,
    Data4.hi, List.zip_map', List.map_map]
  rfl
theorem data4_rec {k n : ℕ} (I : FourBlock k n) (Γ : ℤ) :
    data4 (recI I Γ) = recL (data4 I) Γ := by
  simp only [data4, recL, recI, Data4.k, Data4.n, Data4.rows, Data4.b, Data4.c, Data4.lo,
    Data4.hi, List.zip_map', List.map_map]
  rfl
theorem idpBits_mono {K Δ Δ' : ℕ} (h : Δ ≤ Δ') : idpBits K Δ ≤ idpBits K Δ' := by
  unfold idpBits
  have hU : (2 * (K + K) * Δ + 1) ^ (K + K) ≤ (2 * (K + K) * Δ' + 1) ^ (K + K) := by gcongr
  have h1 : (2 * (4 * K + 1) * (2 * (K + K) * Δ + 1) ^ (K + K) + 1) ^ K ≤
      (2 * (4 * K + 1) * (2 * (K + K) * Δ' + 1) ^ (K + K) + 1) ^ K := by gcongr
  have h2 : (2 * (4 * K + 1) * Δ + 1) ^ K ≤ (2 * (4 * K + 1) * Δ' + 1) ^ K := by gcongr
  simp only
  gcongr
theorem graverBound_mono' {K Δ Δ' : ℕ} (hΔ : Δ ≤ Δ') : graverBound K Δ ≤ graverBound K Δ' := by
  unfold graverBound
  have hg : g1 K Δ ≤ g1 K Δ' := by unfold g1; gcongr
  gcongr
theorem vwNeed_mono {k Δ Δ' : ℕ} (h : Δ ≤ Δ') : vwNeed k Δ ≤ vwNeed k Δ' := by
  unfold vwNeed dpNeed
  have := graverBound_mono' (K := 9 * k) (Nat.add_le_add_right h 1)
  gcongr
theorem kapM_mono (k : ℕ) {Δ Δ' : ℕ} (h : Δ ≤ Δ') : kapM k Δ ≤ kapM k Δ' := by
  unfold kapM idpcKap
  have h1 := idpBits_mono (K := 3 * k) (Nat.add_le_add_right h 1)
  have h2 := Nat.size_le_size (vwNeed_mono (k := k) (Nat.add_le_add_right h 1))
  gcongr
end FourBlockIP350.MN


