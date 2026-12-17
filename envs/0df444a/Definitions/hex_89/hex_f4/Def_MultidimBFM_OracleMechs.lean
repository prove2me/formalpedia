-- Prove2me | Definitions.hex_89.hex_f4.Def_MultidimBFM_OracleMechs
-- name    : MultidimBFM_OracleMechs
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:35:11.035313+00:00
-- url     : https://prove2.me/theorems/89f431f1-acfb-56c5-8ad2-3a2cfc41e41e
-- title:
--   Mechanisms run as oracle programs: constrained-demand port, local oracle families, output laws (the polytime clauses)
-- statement:
--   The polytime clauses of Theorems 4.7, 4.14, 4.16, 5.7–5.11 and 8.2 run a mechanism as a program of the published oracle RAM (`SantaClausNSW.MaxMin.Program`, exact rationals, bit-cost work, fair coins and exact sampling from an explicit rational distribution), on the model of `MultidimBFM.Oracles`.
--
--   1. **Constrained demand port** (p. 11, PDF 12): the question $(3,\kappa,\mathrm{Val},\mathbf 1_A)$ with rational $\kappa\ge0$ is answered $\mathbf 1_D$ for a set $D\subseteq A$ maximizing $v(D)-\kappa c(D)$ over $\{S\subseteq A: v(S)\le\mathrm{Val}\}$, whenever that family is nonempty. A constrained-demand oracle also offers the demand, value and cost ports of `MultidimBFM.Oracles`.
--   2. **Oracle families**: a mechanism is run with the oracle of the *reported* profile, so the data is a family $\mathrm{orc}$ of oracles, one per profile, correct on every rational profile of $C$. It is *local*: the answer to a (constrained) demand question over $A$ depends only on the price function $c(S)$, $S\subseteq A$ (the oracle is a function of its input $q,\kappa,\mathrm{Val},A$, p. 11).
--   3. **Inputs**: header $n,k,\sigma$, owners, then $B$ (mechanisms); then $B,i,\mathrm{Val}$ (single-player mechanisms); for explicit additive data: header, $B$, item values $a_e$, item costs $b_e$ (no oracle; $v=\sum a$, $c_i(S)=\sum_{e\in S\cap G_i}b_e$).
--   4. **Outputs and realization**: an outcome $(S,p)$ is output as $\mathbf 1_S$ followed by the $k$ payments. A program *realizes* a finite mixture (resp. a lottery) on report $c$ when every run halts within the work bound and, for every list $l$, the probability of outputting $l$ equals the mechanism's probability of an outcome written as $l$. A single-player mechanism outputs $\mathbf 1_S$, the payment and the flag, deterministically.
--   5. **Approximate step 2 of XOS-Gen**: the modified XOS-Gen of §5.2.2 with $V_1$ a $\beta$-approximation of $V^*_1$ computed from $N_1$'s reports, used only in the polytime clause of Theorem 5.11.
-- source:
--   Neogi, Pashkovich and Swamy, Multidimensional Budget-Feasible Mechanism Design, arXiv:2508.09367v3, §2 'Oracles used for accessing v', p. 11, PDF 12; §5.2.1 (p. 27, PDF 28); §5.2.2 (pp. 29–31, PDF 30–32); §8 (pp. 35–38, PDF 36–39)

import Mathlib
import Definitions.hex_97.hex_52.Def_MultidimBFM_Oracles
import Definitions.hex_e8.hex_99.Def_MultidimBFM_Section8

namespace MultidimBFM

open Finset SantaClausNSW.MaxMin

/-!
# Mechanisms run as oracle programs: the polynomial-running-time clauses

Neogi, Pashkovich and Swamy, *Multidimensional Budget-Feasible Mechanism Design*,
arXiv:2508.09367v3: the oracles (§2, p. 11, PDF 12) and the polytime clauses of Theorems 4.7,
4.14, 4.16, 5.7–5.11 and 8.2.

The machine is the published oracle RAM `SantaClausNSW.MaxMin.Program` (exact rationals, bit-cost
work, fair coins and exact sampling from an explicitly given rational distribution, one oracle
port); "polytime" means every run halts within `p(σ + |input|)` work for one fixed polynomial `p`
(`σ` bounds the bit length of every `v(S)`, `c_i(S)`), as in `Def_MultidimBFM_Oracles`.

**Formalization Note.**
* **Constrained demand port.** `IsCDemandOracle` adds to `IsInstanceOracle` the port
  `3, κ, Val, 1_A`, answered by `1_D` for a set `D` maximizing `v − κ c` over
  `{S ⊆ A : v(S) ≤ Val}` (p. 11, PDF 12), whenever that family is nonempty. With `Val ≥ v(A')`
  for every `A'` this is a demand oracle, so a constrained demand oracle also offers port `0`.
* **Oracle families.** A mechanism is run on the oracle of the *reported* profile `c`: a family
  `orc : Profile → Oracle`. The paper's demand oracle "takes `q ∈ C`, `κ ≥ 0` as input" (p. 11), so
  its answer is a function of the question; `IsLocalOracleFamily` says exactly that the answer to a
  (constrained) demand question over `A` depends only on the price function on subsets of `A`
  (`c(S)` for `S ⊆ A`), not on how the oracle was reached. Values and costs are determined by
  correctness (`IsInstanceOracle`). Correctness is required on every rational profile of `C`.
* **Outputs.** A run outputs the outcome `(S, p)` as the list `1_S` followed by the `k` payments
  (`IsOutcomeList`). A randomized mechanism is *realized* on input `c` when every run halts within
  the bound and the law of the output list equals the law of `(alloc, pay)` of the mechanism
  (`Realizes`): for a finite mixture, outcome `ω` with probability `prob ω`; for a lottery, outcome
  `S` with probability `prob c S` and payment vector `pay c S`. Equality of the probability of
  every single output list is equality of the two laws.
* **Single-player mechanisms** (Theorem 5.10) output `1_S`, the payment, and the flag `1`/`0`
  (`IsSingleOutList`), deterministically.
* **Explicit additive data** (Theorems 4.16, 5.7, 5.8): no oracle; the input lists the item values
  `a_e` and the item costs `b_e` (`additiveInput`), and the size is the input's bit length.
* `xosGenApxAlloc` is the modified XOS-Gen of §5.2.2 with step 2's `V₁ = V*₁` replaced by a
  `β`-approximation computed from `N₁`'s reports (`IsKnapApprox`), as Algorithm Additive does
  (p. 27, PDF 28, change 1) and Mechanism `M2` of Theorem 8.2 does; it is used only in the
  polytime clause of Theorem 5.11 (see that item).
-/

/-- `O` also answers constrained demand questions `3, κ, Val, 1_A` (p. 11, PDF 12). -/
def IsCDemandOracle {n k : ℕ} (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ)
    (c : Profile n k) (O : Oracle) : Prop :=
  IsInstanceOracle owner v c O ∧
  ∀ (κ Val : ℚ) (A : Finset (Fin n)), 0 ≤ κ → (∃ T, T ⊆ A ∧ v T ≤ Val) →
    ∃ D : Finset (Fin n), O (3 :: κ :: Val :: encSet A) = encSet D ∧
      IsCDemandMax owner v c A (κ : ℝ) (Val : ℝ) D

/-- Two profiles give the same price function on the subsets of `A`. -/
def SameOn {n k : ℕ} (owner : Fin n → Fin k) (c c' : Profile n k) (A : Finset (Fin n)) : Prop :=
  ∀ S, S ⊆ A → totalCost owner c S = totalCost owner c' S

/-- The answer to a (constrained) demand question over `A` is a function of the question: it
depends on the reported profile only through the price function on the subsets of `A`. -/
def IsLocalOracleFamily {n k : ℕ} (owner : Fin n → Fin k) (orc : Profile n k → Oracle) : Prop :=
  (∀ (c c' : Profile n k) (κ : ℚ) (A : Finset (Fin n)), SameOn owner c c' A →
      orc c (0 :: κ :: encSet A) = orc c' (0 :: κ :: encSet A)) ∧
  (∀ (c c' : Profile n k) (κ Val : ℚ) (A : Finset (Fin n)), SameOn owner c c' A →
      orc c (3 :: κ :: Val :: encSet A) = orc c' (3 :: κ :: Val :: encSet A))

/-- A local family of correct (demand, value, cost) oracles, one per rational profile of `C`. -/
def IsDemandOracleFamily {n k : ℕ} (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n))
    (v : Finset (Fin n) → ℝ) (orc : Profile n k → Oracle) : Prop :=
  IsLocalOracleFamily owner orc ∧
    ∀ c, InClass C c → (∃ σ, IsRatInstance σ v c) → IsInstanceOracle owner v c (orc c)

/-- A local family of correct constrained-demand oracles, one per rational profile of `C`. -/
def IsCDemandOracleFamily {n k : ℕ} (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n))
    (v : Finset (Fin n) → ℝ) (orc : Profile n k → Oracle) : Prop :=
  IsLocalOracleFamily owner orc ∧
    ∀ c, InClass C c → (∃ σ, IsRatInstance σ v c) → IsCDemandOracle owner v c (orc c)

/-- The input of a mechanism: header `n, k, σ`, owners, then the budget `B`. -/
def mechInput {n k : ℕ} (owner : Fin n → Fin k) (σ : ℕ) (B : ℚ) : List ℚ :=
  headerInput owner σ ++ [B]

/-- The input of a single-player mechanism `M⁽ʲ⁾ᵢ`: header, `B`, the player `i`, the target `Val`. -/
def singleInput {n k : ℕ} (owner : Fin n → Fin k) (σ : ℕ) (B : ℚ) (i : Fin k) (Val : ℚ) :
    List ℚ :=
  headerInput owner σ ++ [B, ((i : ℕ) : ℚ), Val]

/-- The explicit input of an additive instance: header (with `σ = 0`), `B`, the item values
`a_0, …, a_{n−1}`, then the item costs `b_0, …, b_{n−1}` (`b_e` is the cost of `e` to its owner). -/
def additiveInput {n k : ℕ} (owner : Fin n → Fin k) (B : ℚ) (a b : Fin n → ℚ) : List ℚ :=
  headerInput owner 0 ++ (B :: (List.ofFn a ++ List.ofFn b))

/-- The additive valuation `v(S) = Σ_{e ∈ S} a_e`. -/
noncomputable def addVal {n : ℕ} (a : Fin n → ℚ) : Finset (Fin n) → ℝ :=
  fun S => ∑ e ∈ S, (a e : ℝ)

/-- The profile is the additive one with item costs `b`: `c_i(S) = Σ_{e ∈ S ∩ G_i} b_e`. -/
def IsAddProfile {n k : ℕ} (owner : Fin n → Fin k) (b : Fin n → ℚ) (c : Profile n k) : Prop :=
  ∀ i S, c i S = ∑ e ∈ S ∩ G owner i, (b e : ℝ)

/-- `l` is the output list of the outcome `(S, pay)`: `1_S` followed by the `k` payments. -/
def IsOutcomeList {n k : ℕ} (S : Finset (Fin n)) (pay : Fin k → ℝ) (l : List ℚ) : Prop :=
  ∃ q : Fin k → ℚ, l = encSet S ++ List.ofFn q ∧ ∀ i, ((q i : ℚ) : ℝ) = pay i

open Classical in
/-- The probability that the outcome law `x ↦ (alloc x, pay x)` with weights `w` outputs `l`. -/
noncomputable def outcomeLaw {n k : ℕ} {X : Type*} [Fintype X] (w : X → ℝ)
    (alloc : X → Finset (Fin n)) (pay : X → Fin k → ℝ) (l : List ℚ) : ℝ :=
  ∑ x, w x * (if IsOutcomeList (alloc x) (pay x) l then 1 else 0)

/-- Every run of `P` (oracle `O`, on `input`) halts within work `b`, and the output list has the
law of the outcome `(alloc x, pay x)` drawn with weights `w`. -/
def Realizes {n k : ℕ} {X : Type*} [Fintype X] (P : Program) (O : Oracle) (input : List ℚ)
    (b : ℕ) (w : X → ℝ) (alloc : X → Finset (Fin n)) (pay : X → Fin k → ℝ) : Prop :=
  HaltsWithin P O input b ∧
    ∀ l : List ℚ, outProb P O input b (fun l' => l' = l) = outcomeLaw w alloc pay l

/-- `P` runs the finite mixture `M` on the report `c`. -/
def RealizesMix {n k : ℕ} {Ω : Type*} [Fintype Ω] (P : Program) (O : Oracle) (input : List ℚ)
    (b : ℕ) (M : FinMixMech n k Ω) (c : Profile n k) : Prop :=
  Realizes P O input b M.prob (fun ω => (M.mech ω).alloc c) (fun ω => (M.mech ω).pay c)

/-- `P` runs the lottery `M` on the report `c`. -/
def RealizesLottery {n k : ℕ} (P : Program) (O : Oracle) (input : List ℚ) (b : ℕ)
    (M : LotteryMech n k) (c : Profile n k) : Prop :=
  Realizes P O input b (M.prob c) (fun S => S) (M.pay c)

/-- `l` is the output list of a single-player outcome: `1_S`, the payment, the flag (`1`/`0`). -/
def IsSingleOutList {n : ℕ} (S : Finset (Fin n)) (pay : ℝ) (flag : Bool) (l : List ℚ) : Prop :=
  ∃ q : ℚ, l = encSet S ++ [q, if flag then 1 else 0] ∧ (q : ℝ) = pay

/-- The deterministic program `P` runs the single-player mechanism `M` on the report `ci`. -/
def RealizesSingle {n : ℕ} (P : Program) (O : Oracle) (input : List ℚ) (b : ℕ)
    (M : SingleMech n) (ci : CostFn n) : Prop :=
  HaltsWithin P O input b ∧
    AllOutputs P O input b (IsSingleOutList (M.alloc ci) (M.pay ci) (M.flag ci))

/-- Step-3 specification of the modified XOS-Gen with approximate `V₁ = knap ω c`: whenever
`V₁ > 0`, `sel ω c ∈ argmax {v(S) − (λV₁/B) c(S) : S ⊆ U₂, v(S) ≤ λV₁}`. -/
def IsXOSGenApxSel {n k : ℕ} (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n))
    (v : Finset (Fin n) → ℝ) (B lam : ℝ) (knap : Split k → Profile n k → ℝ)
    (sel : Split k → Profile n k → Finset (Fin n)) : Prop :=
  ∀ ω c, InClass C c → 0 < knap ω c →
    IsCDemandMax owner v c (U2 owner ω) (lam * knap ω c / B) (lam * knap ω c) (sel ω c)

/-- The allocation of the modified XOS-Gen (2ndOpt-CDemd in step 4) with step 2's `V₁` a
`β`-approximation `knap` of `V*₁`, on the outcome `(ω, coin, (ω', j))`. -/
noncomputable def xosGenApxAlloc {n k : ℕ} (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ)
    (B : ℝ) (knap : Split k → Profile n k → ℝ) (sel : Split k → Profile n k → Finset (Fin n))
    (apx : Fin k → CostFn n → ℝ) (m1sel : Fin k → ℝ → CostFn n → Finset (Fin n))
    (m2sel : Fin k → ℝ → CostFn n → Fin n) :
    Split k × Bool × (Split k × Bool) → Profile n k → Finset (Fin n) :=
  fun x c => if x.2.1 then (if 0 < knap x.1 c then sel x.1 c else ∅)
    else (cdemdMech owner v B apx m1sel m2sel x.2.2).alloc c

end MultidimBFM


