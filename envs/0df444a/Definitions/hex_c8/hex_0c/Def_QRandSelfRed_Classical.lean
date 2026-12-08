-- Prove2me | Definitions.hex_c8.hex_0c.Def_QRandSelfRed_Classical
-- name    : QRandSelfRed_Classical
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:25:17.686249+00:00
-- url     : https://prove2.me/theorems/c80c7beb-7908-5e7a-86e8-8873ca826b23
-- title:
--   Classical procedures with operation counts; tournament selection Select(v, ℒ); generation of ℒ_{G,Ω}(v) (Lemmas 3.3, 3.4)
-- statement:
--   `CProg 𝔽 n Ans α` is a randomized classical procedure in the unit-cost field-operation model, with primitives: a uniform field element, a call to the oracle $\mathcal O$ (answer of type `Ans`), a call to a verifier, an entry query $M_{ij}$, and $c$ elementary operations. `CProg.prob` is the probability of an event of the result; `CProg.cost … wO wV wE wT` is the worst case over the random choices of a weighted count (oracle calls, verifier calls, entry queries, operations).
--
--   `select M v ℒ` is Select$(v,\mathcal L)$ of the proof of Lemma 3.3 (p. 13): survivor $y^*:=y^{(1)}$; for each next candidate $y\ne y^*$ take the least coordinate $r$ where they differ, compute $(Mv)_r=\sum_{j\in\mathrm{supp}\,v}M_{rj}v_j$, keep $y^*$ if $y^*_r=(Mv)_r$, else replace it by $y$. `selectProg` is the same procedure with its entry queries and operations ($n$ per comparison scan, one entry query and two field operations per support index, one comparison). `genListProg G Ω v` generates $\mathcal L_{G,\Omega}(v)$ as in the proof of Lemma 3.4: per pair $(\alpha,r)$, $(2t+2d+2)n$ operations to form $w_\alpha,h_\alpha,b_{\alpha,r,t}(v)$, the $2t$ oracle calls, and $2tn$ operations to add the answers.
-- source:
--   Asadi, Hirahara, Shimizu, Improved Quantum Random Self-Reduction for Linear Problems, arXiv:2609.39823v1, Lemmas 3.3 and 3.4 and their proofs, p. 13

import Definitions.hex_d9.hex_ea.Def_QRandSelfRed_BR

/-!
# Classical procedures with operation counts; tournament selection; list generation

arXiv:2609.39823v1, Lemma 3.3 and its proof (pp. 13-14), Lemma 3.4 and its proof (p. 14).

`CProg 𝔽 n Ans α` is a randomized classical procedure with result type `α` in the unit-cost
field-operation model: its primitives are a uniform field element (`sample`), a call to the
oracle `𝒪` on `z ∈ 𝔽^n` with answer of type `Ans` (`callO`), a call to a verifier on a
proposed pair `(z, y)` (`callV`), an entry query `M_{ij}` (`entry`), and `c` elementary
operations (`tick c`). The procedures of this file are concrete programs whose `tick`s count
their field and index operations (a vector operation on `𝔽^n` costs `n`); `CProg.cost`
is the worst case over the random choices of a weighted count (calls to `𝒪` weighted `wO`,
to the verifier `wV`, entry queries `wE`, operations `wT`), `CProg.prob` the probability of an
event of the result.

* `select M v ℒ` is the paper's `Select(v, ℒ)` (proof of Lemma 3.3, p. 13): survivor
  `y* := y^{(1)}`; for `k = 2..K`, if `y^{(k)} ≠ y*` take the least coordinate `r` where they
  differ, compute `(Mv)_r = Σ_{j ∈ supp v} M_{rj} v_j`, keep `y*` if `y*_r = (Mv)_r`, else
  `y* := y^{(k)}`; output `y*`. `selectProg v ℒ` is the same procedure with its entry queries
  and operation counts.
* `genListProg 𝒪 G Ω v` generates `ℒ_{G,Ω}(v)` (proof of Lemma 3.4): for each `(α, r)` it
  forms `w_α, h_α` and `b_{α,r,t}(v)` (`(2t + 2d + 2) n` operations), makes the `2t` oracle
  calls, and adds up the answers (`2t n` operations).
-/

namespace QRandSelfRed

open Matrix

/-- Randomized classical procedures over `𝔽` with oracle answers of type `Ans`. -/
inductive CProg (𝔽 : Type) (n : ℕ) (Ans : Type) (α : Type) where
  | ret (a : α)
  | sample (k : 𝔽 → CProg 𝔽 n Ans α)
  | callO (z : Fin n → 𝔽) (k : Ans → CProg 𝔽 n Ans α)
  | callV (z y : Fin n → 𝔽) (k : Bool → CProg 𝔽 n Ans α)
  | entry (i j : Fin n) (k : 𝔽 → CProg 𝔽 n Ans α)
  | tick (c : ℕ) (k : CProg 𝔽 n Ans α)

variable {𝔽 : Type} {n : ℕ} {Ans : Type}

/-- Sequential composition. -/
def CProg.bind {α β : Type} : CProg 𝔽 n Ans α → (α → CProg 𝔽 n Ans β) → CProg 𝔽 n Ans β
  | .ret a, f => f a
  | .sample k, f => .sample (fun c => (k c).bind f)
  | .callO z k, f => .callO z (fun y => (k y).bind f)
  | .callV z y k, f => .callV z y (fun b => (k b).bind f)
  | .entry i j k, f => .entry i j (fun m => (k m).bind f)
  | .tick c k, f => .tick c (k.bind f)

instance : Monad (CProg 𝔽 n Ans) where
  pure := CProg.ret
  bind := CProg.bind

open Classical in
/-- Probability that the result satisfies `P`, when the oracle answers `O`, the verifier
answers `Vf`, the entries are those of `M`, and every `sample` is a uniform field element. -/
noncomputable def CProg.prob [Fintype 𝔽] {α : Type} (O : (Fin n → 𝔽) → Ans)
    (Vf : (Fin n → 𝔽) → (Fin n → 𝔽) → Bool) (M : Matrix (Fin n) (Fin n) 𝔽) (P : α → Prop) :
    CProg 𝔽 n Ans α → ℝ
  | .ret a => if P a then 1 else 0
  | .sample k => (∑ c, (k c).prob O Vf M P) / (Fintype.card 𝔽 : ℝ)
  | .callO z k => (k (O z)).prob O Vf M P
  | .callV z y k => (k (Vf z y)).prob O Vf M P
  | .entry i j k => (k (M i j)).prob O Vf M P
  | .tick _ k => k.prob O Vf M P

/-- Worst case, over the random choices, of the weighted resource count of one run:
`wO` per oracle call, `wV` per verifier call, `wE` per entry query, `wT` per operation. -/
noncomputable def CProg.cost [Fintype 𝔽] {α : Type} (O : (Fin n → 𝔽) → Ans)
    (Vf : (Fin n → 𝔽) → (Fin n → 𝔽) → Bool) (M : Matrix (Fin n) (Fin n) 𝔽)
    (wO wV wE wT : ℕ) : CProg 𝔽 n Ans α → ℕ
  | .ret _ => 0
  | .sample k => Finset.univ.sup (fun c => (k c).cost O Vf M wO wV wE wT)
  | .callO z k => wO + (k (O z)).cost O Vf M wO wV wE wT
  | .callV z y k => wV + (k (Vf z y)).cost O Vf M wO wV wE wT
  | .entry i j k => wE + (k (M i j)).cost O Vf M wO wV wE wT
  | .tick c k => wT * c + k.cost O Vf M wO wV wE wT

/-! ### Tournament selection (Lemma 3.3) -/

variable [Field 𝔽] [DecidableEq 𝔽]

/-- `(Mv)_r = Σ_{j ∈ supp v} M_{rj} v_j`. -/
def rowVal (M : Matrix (Fin n) (Fin n) 𝔽) (v : Fin n → 𝔽) (r : Fin n) : 𝔽 :=
  ∑ j ∈ supp v, M r j * v j

/-- The least coordinate on which `y` and `y'` differ, if any. -/
def firstDiff (y y' : Fin n → 𝔽) : Option (Fin n) :=
  (List.finRange n).find? (fun r => decide (y r ≠ y' r))

/-- One comparison of the tournament: survivor `y*` against the next candidate `y`. -/
def selectStep (M : Matrix (Fin n) (Fin n) 𝔽) (v : Fin n → 𝔽) (ystar y : Fin n → 𝔽) :
    Fin n → 𝔽 :=
  match firstDiff y ystar with
  | none => ystar
  | some r => if ystar r = rowVal M v r then ystar else y

/-- `Select(v, ℒ)` (proof of Lemma 3.3, p. 13); the empty list gives `0`. -/
def select (M : Matrix (Fin n) (Fin n) 𝔽) (v : Fin n → 𝔽) : List (Fin n → 𝔽) → Fin n → 𝔽
  | [] => 0
  | y :: ys => ys.foldl (selectStep M v) y

/-- The support of `v` in increasing order. -/
def suppList (v : Fin n → 𝔽) : List (Fin n) :=
  (List.finRange n).filter (fun j => decide (v j ≠ 0))

/-- Computing `(Mv)_r` with one entry query and two field operations per support index. -/
def rowValProg (r : Fin n) (v : Fin n → 𝔽) : List (Fin n) → 𝔽 → CProg 𝔽 n Ans 𝔽
  | [], acc => .ret acc
  | j :: js, acc => .entry r j (fun m => .tick 2 (rowValProg r v js (acc + m * v j)))

/-- One tournament comparison with its costs: a scan of `n` coordinates, then (if the vectors
differ) the computation of `(Mv)_r` and one comparison. -/
def selectStepProg (v : Fin n → 𝔽) (ystar y : Fin n → 𝔽) : CProg 𝔽 n Ans (Fin n → 𝔽) :=
  .tick n <|
    match firstDiff y ystar with
    | none => .ret ystar
    | some r => (rowValProg r v (suppList v) 0).bind
        (fun s => .tick 1 (.ret (if ystar r = s then ystar else y)))

/-- The tournament over the remaining candidates, with current survivor. -/
def selectLoop (v : Fin n → 𝔽) : List (Fin n → 𝔽) → (Fin n → 𝔽) → CProg 𝔽 n Ans (Fin n → 𝔽)
  | [], ystar => .ret ystar
  | y :: ys, ystar => (selectStepProg v ystar y).bind (selectLoop v ys)

/-- The procedure `Select(v, ℒ)` with its entry queries and operation counts. -/
def selectProg (v : Fin n → 𝔽) : List (Fin n → 𝔽) → CProg 𝔽 n Ans (Fin n → 𝔽)
  | [] => .ret 0
  | y :: ys => selectLoop v ys y

/-! ### Candidate-list generation (Lemma 3.4) -/

/-- Calls the oracle on every point of a list, returning the answers in order. -/
def callAll : List (Fin n → 𝔽) → CProg 𝔽 n Ans (List Ans)
  | [] => .ret []
  | z :: zs => .callO z (fun y => (callAll zs).bind (fun ys => .ret (y :: ys)))

/-- The `2t` query points `a_{α,r,1..t}, b_{α,r,1..t−1}, b_{α,r,t}(v)` of the candidate
`(α, r)`. -/
def queryPoints [Fintype 𝔽] (G : List ((Fin n → 𝔽) × (Fin n → 𝔽))) {t R : ℕ}
    (Ω : Table 𝔽 n G.length t R) (v : Fin n → 𝔽) (α : Fin G.length → 𝔽) (r : Fin R) :
    List (Fin n → 𝔽) :=
  List.ofFn (Ω.a α r) ++ (List.ofFn (Ω.b α r) ++ [tabLast G Ω v α r])

/-- Generating the candidates of the pairs in `ps` (proof of Lemma 3.4). -/
def genListAux [Fintype 𝔽] (G : List ((Fin n → 𝔽) × (Fin n → 𝔽))) {t R : ℕ}
    (Ω : Table 𝔽 n G.length t R) (v : Fin n → 𝔽) :
    List ((Fin G.length → 𝔽) × Fin R) → CProg 𝔽 n (Fin n → 𝔽) (List (Fin n → 𝔽))
  | [] => .ret []
  | p :: ps =>
      .tick ((2 * t + 2 * G.length + 2) * n) <|
        (callAll (queryPoints G Ω v p.1 p.2)).bind fun ys =>
          .tick (2 * t * n) <|
            (genListAux G Ω v ps).bind fun rest =>
              .ret (((ys.take t).sum - (ys.drop t).sum + hAlpha G p.1) :: rest)

/-- The procedure generating `ℒ_{G,Ω}(v)` from the table `Ω` (Lemma 3.4). -/
noncomputable def genListProg [Fintype 𝔽] (G : List ((Fin n → 𝔽) × (Fin n → 𝔽))) {t R : ℕ}
    (Ω : Table 𝔽 n G.length t R) (v : Fin n → 𝔽) :
    CProg 𝔽 n (Fin n → 𝔽) (List (Fin n → 𝔽)) :=
  genListAux G Ω v (pairList G.length R)

end QRandSelfRed


