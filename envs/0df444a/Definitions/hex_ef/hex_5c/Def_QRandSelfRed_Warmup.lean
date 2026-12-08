-- Prove2me | Definitions.hex_ef.hex_5c.Def_QRandSelfRed_Warmup
-- name    : QRandSelfRed_Warmup
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:25:44.719354+00:00
-- url     : https://prove2.me/theorems/ef5c3bc6-5b7c-5554-89cf-6cbd3d25fabb
-- title:
--   Error-less oracles (Definition 2.3) and the warm-up algorithm: Correct, Repair, rounds, with Appendix A parameters
-- statement:
--   Definition 2.3 (p. 8): $\mathcal O:\mathbb F^n\to\mathbb F^n\cup\{\bot\}$ (`Option`, $\bot=$ `none`) is `ErrorLess M 𝒪 ε` if $\mathcal O(z)\in\{Mz,\bot\}$ for all $z$ and $\Pr_z[\mathcal O(z)=Mz]\ge\varepsilon$.
--
--   The warm-up algorithm of Section 2.1 (pp. 8-9), as a classical procedure over any finite field (Appendix A, pp. 34-35). `correctProg`: sample a fresh table for $G$, query the $2t$ points of every candidate through the error-less oracle, discard candidates with a $\bot$ answer, return the first remaining candidate or $\bot$. `repairProg`: if $\mathrm{wt}(v)\le1$, read $Mv$ from one column of $M$ and append $(v,Mv)$; else split $v=v_0+v_1$ ($v_0$ = the first $\lceil\mathrm{wt}(v)/2\rceil$ support coordinates), correct both children with fresh tables, recurse on the first child answered $\bot$, or append $(v,y_0+y_1)$. `warmup call C₀ C₁ ε x`: $G\leftarrow\emptyset$, then $L$ rounds of Correct on $x$ (output it if not $\bot$) followed by Repair$(G,x)$; output $\bot$ if all rounds fail. Parameters: $t=\lceil\log_2(1/\varepsilon)/2\rceil+1$, $L=\lceil C_0\log_2(1/\varepsilon)\rceil$, $Q=L(2(\lceil\log_2n\rceil+1)+1)$, $R=\lceil(C_1/\varepsilon^{2t+1})\log_2(Q+2)\rceil$. `errorlessCall` calls an error-less oracle; `verifiedCall` builds $\mathcal O_\bot$ from one call to an error-prone $\mathcal O$ and one call to a verifier (proof of Corollary 2.5, p. 35); `perfectVerifier M z y` $=[y=Mz]$.
--
--   **Formalization Note** The paper leaves "split into halves" and "return any such candidate" unspecified; the definition fixes the first-half split and the first candidate.
-- source:
--   Asadi, Hirahara, Shimizu, Improved Quantum Random Self-Reduction for Linear Problems, arXiv:2609.39823v1, Definition 2.3, Section 2.1 and Appendix A, p. 8

import Definitions.hex_c8.hex_0c.Def_QRandSelfRed_Classical

/-!
# Error-less oracles and the warm-up algorithm (Section 2.1, Appendix A)

arXiv:2609.39823v1, Definition 2.3 (p. 8), the procedures `Correct_{G,Ω}`, `Repair` and the
warm-up algorithm (pp. 8-9), and Appendix A (pp. 34-35), over any finite field `𝔽 = 𝔽_q`.

* Error-less oracle with agreement `≥ ε` (Definition 2.3): `𝒪 : 𝔽^n → 𝔽^n ∪ {⊥}` (here
  `Option`, `none = ⊥`) with `𝒪(z) ∈ {Mz, ⊥}` for every `z` and `Pr_z[𝒪(z) = Mz] ≥ ε`.
* `Correct_{G,Ω}(v)`: sample a fresh BR table `Ω` for `G` (one operation per field entry);
  for every `(α, r)` in the fixed enumeration, query the `2t` points of the candidate
  (through `call`, the error-less oracle), discard the candidate if an answer is `⊥`;
  return the first remaining candidate `Σ 𝒪(a) − Σ 𝒪(b) + h_α`, or `⊥` if none remains.
* `Repair(G, v)`: if `wt(v) ≤ 1`, compute `Mv` from one column of `M` (`n` entry queries
  when `wt v = 1`, none when `v = 0`) and append `(v, Mv)`; otherwise split
  `v = v_0 + v_1` (`v_0` keeps the first `⌈wt(v)/2⌉` support coordinates), run
  `Correct` on both children with fresh tables; recurse on the first child answered `⊥`;
  if both are answered append `(v, y_0 + y_1)`.
* Warm-up: `G ← ∅`; repeat `L` rounds: `y ← Correct_{G,Ω}(x)`; output `y` if `y ≠ ⊥`, else
  `Repair(G, x)`. If all `L` rounds fail the output is `⊥`.
* Parameters (Lemma 3.1, Appendix A): `t = ⌈log₂(1/ε)/2⌉ + 1` (so `t ≥ log(1/ε)/2 + 1`),
  `L = ⌈C₀ log₂(1/ε)⌉`, `Q = L (2(⌈log₂ n⌉ + 1) + 1)` (an upper bound on the number of
  correction calls), `R = ⌈(C₁/ε^{2t+1}) log₂(Q + 2)⌉`, for universal constants `C₀, C₁`.
-/

namespace QRandSelfRed

open Matrix

variable {𝔽 : Type} [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽] {n : ℕ}

/-- Definition 2.3 (p. 8): `𝒪` is error-less for `M` with agreement at least `ε`. -/
def ErrorLess (M : Matrix (Fin n) (Fin n) 𝔽) (O : (Fin n → 𝔽) → Option (Fin n → 𝔽))
    (ε : ℝ) : Prop :=
  (∀ z, O z = some (M *ᵥ z) ∨ O z = none) ∧
    unifProb (fun z : Fin n → 𝔽 => O z = some (M *ᵥ z)) ≥ ε

/-- The first half `v_0` of `v`: the first `⌈wt(v)/2⌉` coordinates of `supp v`. -/
def splitLo (v : Fin n → 𝔽) : Fin n → 𝔽 :=
  fun j => if (Finset.univ.filter (fun j' : Fin n => j' < j ∧ v j' ≠ 0)).card < (wt v + 1) / 2
    then v j else 0

/-- The second half `v_1 = v − v_0`. -/
def splitHi (v : Fin n → 𝔽) : Fin n → 𝔽 := v - splitLo v

/-- Sample a uniform function `ι → 𝔽`, one operation per entry. -/
def sampleFun {Ans ι : Type} [DecidableEq ι] : List ι → (ι → 𝔽) → CProg 𝔽 n Ans (ι → 𝔽)
  | [], f => .ret f
  | i :: is, f => .sample (fun c => .tick 1 (sampleFun is (Function.update f i c)))

/-- Apply an answer procedure to every point of a list. -/
def callAllWith {Ans β : Type} (call : (Fin n → 𝔽) → CProg 𝔽 n Ans β) :
    List (Fin n → 𝔽) → CProg 𝔽 n Ans (List β)
  | [] => .ret []
  | z :: zs => (call z).bind (fun y => (callAllWith call zs).bind (fun ys => .ret (y :: ys)))

/-- The error-less candidates of the pairs in `ps`: `none` if an answer is `⊥`. -/
def correctAux {Ans : Type} (call : (Fin n → 𝔽) → CProg 𝔽 n Ans (Option (Fin n → 𝔽)))
    (G : List ((Fin n → 𝔽) × (Fin n → 𝔽))) {t R : ℕ} (Ω : Table 𝔽 n G.length t R)
    (v : Fin n → 𝔽) :
    List ((Fin G.length → 𝔽) × Fin R) → CProg 𝔽 n Ans (List (Option (Fin n → 𝔽)))
  | [] => .ret []
  | p :: ps =>
      .tick ((2 * t + 2 * G.length + 2) * n) <|
        (callAllWith call (queryPoints G Ω v p.1 p.2)).bind fun ys =>
          .tick (2 * t * n) <|
            (correctAux call G Ω v ps).bind fun rest =>
              .ret ((match ys.mapM id with
                | some zs => some ((zs.take t).sum - (zs.drop t).sum + hAlpha G p.1)
                | none => none) :: rest)

/-- `Correct_{G,Ω}(v)` with a freshly sampled table (Section 2.1, p. 8). -/
noncomputable def correctProg {Ans : Type}
    (call : (Fin n → 𝔽) → CProg 𝔽 n Ans (Option (Fin n → 𝔽))) (t R : ℕ)
    (G : List ((Fin n → 𝔽) × (Fin n → 𝔽))) (v : Fin n → 𝔽) :
    CProg 𝔽 n Ans (Option (Fin n → 𝔽)) :=
  (sampleFun (Finset.univ : Finset (TabIdx 𝔽 n G.length t R)).toList (fun _ => 0)).bind
    fun Ω => (correctAux call G Ω v (pairList G.length R)).bind
      fun cs => .tick cs.length (.ret (cs.findSome? id))

/-- `Mv` for `wt v ≤ 1`, read from one column of `M` (no query when `v = 0`). -/
def columnProg {Ans : Type} (v : Fin n → 𝔽) : CProg 𝔽 n Ans (Fin n → 𝔽) :=
  match (List.finRange n).find? (fun j => decide (v j ≠ 0)) with
  | none => .ret 0
  | some j =>
      (sampleCol j (List.finRange n) (fun _ => 0)).bind fun col => .ret (v j • col)
where
  /-- Read the column `j` of `M` entry by entry. -/
  sampleCol (j : Fin n) : List (Fin n) → (Fin n → 𝔽) → CProg 𝔽 n Ans (Fin n → 𝔽)
    | [], f => .ret f
    | i :: is, f => .entry i j (fun m => .tick 1 (sampleCol j is (Function.update f i m)))

/-- `Repair(G, v)` with recursion fuel (`n + 1` suffices: the weight halves). Returns the
new list `G`. -/
noncomputable def repairProg {Ans : Type}
    (call : (Fin n → 𝔽) → CProg 𝔽 n Ans (Option (Fin n → 𝔽))) (t R : ℕ) :
    ℕ → List ((Fin n → 𝔽) × (Fin n → 𝔽)) → (Fin n → 𝔽) →
      CProg 𝔽 n Ans (List ((Fin n → 𝔽) × (Fin n → 𝔽)))
  | 0, G, _ => .ret G
  | f + 1, G, v =>
      if wt v ≤ 1 then (columnProg v).bind fun y => .ret (G ++ [(v, y)])
      else
        .tick (2 * n) <|
          (correctProg call t R G (splitLo v)).bind fun y0 =>
            (correctProg call t R G (splitHi v)).bind fun y1 =>
              match y0, y1 with
              | none, _ => repairProg call t R f G (splitLo v)
              | some _, none => repairProg call t R f G (splitHi v)
              | some a, some b => .tick n (.ret (G ++ [(v, a + b)]))

/-- The warm-up rounds: `r` remaining rounds with current list `G` (Section 2.1, p. 9). -/
noncomputable def warmupRounds {Ans : Type}
    (call : (Fin n → 𝔽) → CProg 𝔽 n Ans (Option (Fin n → 𝔽))) (t R : ℕ) (x : Fin n → 𝔽) :
    ℕ → List ((Fin n → 𝔽) × (Fin n → 𝔽)) → CProg 𝔽 n Ans (Option (Fin n → 𝔽))
  | 0, _ => .ret none
  | r + 1, G =>
      (correctProg call t R G x).bind fun y =>
        match y with
        | some y => .ret (some y)
        | none => (repairProg call t R (n + 1) G x).bind fun G' => warmupRounds call t R x r G'

/-- `t = ⌈log₂(1/ε)/2⌉ + 1` (Lemma 3.1's `t ≥ log(1/ε)/2 + 1`). -/
noncomputable def tPar (ε : ℝ) : ℕ := ⌈Real.logb 2 (1 / ε) / 2⌉₊ + 1

/-- `L = ⌈C₀ log₂(1/ε)⌉` rounds. -/
noncomputable def LPar (C₀ ε : ℝ) : ℕ := ⌈C₀ * Real.logb 2 (1 / ε)⌉₊

/-- `Q = L (2(⌈log₂ n⌉ + 1) + 1)`, an upper bound on the number of correction calls. -/
noncomputable def QPar (C₀ ε : ℝ) (n : ℕ) : ℕ := LPar C₀ ε * (2 * (Nat.clog 2 n + 1) + 1)

/-- `R = ⌈(C₁/ε^{2t+1}) log₂(Q + 2)⌉` (Appendix A, p. 34). -/
noncomputable def RPar (C₀ C₁ ε : ℝ) (n : ℕ) : ℕ :=
  ⌈C₁ / ε ^ (2 * tPar ε + 1) * Real.logb 2 ((QPar C₀ ε n : ℝ) + 2)⌉₊

/-- The warm-up algorithm on input `x` with error-less oracle calls `call`, with the
parameters of Appendix A for the constants `C₀, C₁`. -/
noncomputable def warmup {Ans : Type}
    (call : (Fin n → 𝔽) → CProg 𝔽 n Ans (Option (Fin n → 𝔽))) (C₀ C₁ ε : ℝ)
    (x : Fin n → 𝔽) : CProg 𝔽 n Ans (Option (Fin n → 𝔽)) :=
  warmupRounds call (tPar ε) (RPar C₀ C₁ ε n) x (LPar C₀ ε) []

/-- A call to an error-less oracle `𝒪 : 𝔽^n → 𝔽^n ∪ {⊥}` (Theorem 2.4). -/
def errorlessCall (z : Fin n → 𝔽) : CProg 𝔽 n (Option (Fin n → 𝔽)) (Option (Fin n → 𝔽)) :=
  .callO z .ret

/-- The error-less oracle `𝒪_⊥` built from an error-prone oracle and a verifier (proof of
Corollary 2.5, p. 35): evaluate `𝒪(z)` once, return it if `𝒱_M(z, 𝒪(z))` accepts, else `⊥`. -/
def verifiedCall (z : Fin n → 𝔽) : CProg 𝔽 n (Fin n → 𝔽) (Option (Fin n → 𝔽)) :=
  .callO z (fun y => .callV z y (fun ok => .ret (if ok then some y else none)))

/-- The perfect verifier `𝒱_M(z, y) = [y = Mz]` (Corollary 2.5). -/
def perfectVerifier (M : Matrix (Fin n) (Fin n) 𝔽) (z y : Fin n → 𝔽) : Bool :=
  decide (y = M *ᵥ z)

end QRandSelfRed


