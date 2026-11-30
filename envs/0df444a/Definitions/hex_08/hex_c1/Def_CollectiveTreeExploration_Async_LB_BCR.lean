-- Prove2me | Definitions.hex_08.hex_c1.Def_CollectiveTreeExploration_Async_LB_BCR
-- name    : CollectiveTreeExploration_Async_LB_BCR
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T20:33:54.837466+00:00
-- url     : https://prove2.me/theorems/08c12c5e-a648-5925-8a4f-3beaa2c5d7d2
-- title:
--   Hard instance families for the $\Omega(w^2)$ layered tree traversal lower bound
-- statement:
--   This file sets up the objects used in the Bubeck–Coester–Rabani lower bound of $\Omega(w^2)$ for width-$w$ fractional layered tree traversal. All instances, layers and costs are those of `Def_CollectiveTreeExploration_Async_LB_Traversal`.
--
--   1. **Random instances.** A finite random instance is a process $r\in\mathrm{Adv}(\alpha)$. It either stops with a result, or emits one elementary update $u=(\ell,c)$, or chooses $i\in\{0,\dots,n\}$ uniformly at random. Sequential composition is `bind`. The operation $\mathrm{embed}_\ell$ runs a process with relative addresses inside the subtree of the leaf $\ell$, so the update $(a,c)$ becomes $(\ell\cdot a,c)$. A *path* of $r$ is one realization: its list of emitted updates together with its result.
--
--   2. **Expected cost.** For a step cost $c(H,u)$ and a terminal value $g$, $E_{c,g}(r,H)$ is the expected sum of the step costs along a realization of $r$ started from the history $H$, plus $g$ at the end.
--
--   3. **Escape-price cost.** For a fractional configuration map $y$, let $\tau_y(h)=\sum_{v\in L(h)}y_h(v)$ be the mass inside the instance. One update costs
--   $$\mathrm{scost}_P(y,h,u)=\mathrm{OT}\big(y(h),y(hu)\big)+P\,\big|\tau_y(hu)-\tau_y(h)\big| .$$
--   A map $y$ is *sub-feasible* for width $w$ if, on every well-formed history of width at most $w$, $y$ is nonnegative, is supported on the current layer, and has total mass at most $1$.
--
--   4. **Hard families.** $\mathrm{Hard}(w,C,D,G)$ means the following for every scale $s\ge 1$. First, every realization of $G(s)$ is a well-formed instance of width at most $w$, ends with a single leaf at depth $sD$, and never has a layer node deeper than $sD$. Second, every sub-feasible $y$ pays in expectation at least $C\cdot sD\cdot\tau_y(\emptyset)$ under escape price $P=C\,sD$.
--
--   5. **The construction.** `gen1` is a path of length $s$. `genSucc` is the recursive two-branch construction of BCR23 §3 with the alternating stage 1 of §3.6. It consists of a fork, two chains of length $s(1+e)-1$, and $m^2$ alternating pairs of copies at scale $s$. Then come $m$ random phases, each advancing one side by a copy at scale $sm$. Finally, the side that advanced more is deleted, and copies are run on the survivor until it has advanced $2m$ copies in stages 2–3. `Gf` is the expected number of remaining copies, `mOf`, `eOf`, `Dnext`, `Cnext` are the parameters of the recursion, and $\gamma=1/2112$.
-- source:
--   Bubeck–Coester–Rabani, 'The Randomized k-Server Conjecture Is False!' (STOC 2023, arXiv:2211.05753), §3.1–3.6 (pp. 8–11)

import Mathlib
import Definitions.hex_da.hex_d6.Def_CollectiveTreeExploration_Async_LB_Traversal

namespace CollectiveTreeExploration.Async.LB.BCR

open scoped BigOperators

noncomputable section

open Classical

/-- Finite random processes emitting traversal updates: `ret` stops with a result, `emit u r`
emits the update `u`, `unif n f` chooses `i : Fin (n+1)` uniformly at random. -/
inductive Adv (α : Type) : Type where
  | ret : α → Adv α
  | emit : Update → Adv α → Adv α
  | unif : (n : ℕ) → (Fin (n + 1) → Adv α) → Adv α

namespace Adv

/-- Sequential composition. -/
def bind {α β : Type} : Adv α → (α → Adv β) → Adv β
  | ret a, f => f a
  | emit u r, f => emit u (bind r f)
  | unif n g, f => unif n (fun i => bind (g i) f)

/-- Expected accumulated step cost `c` plus terminal value `g`, started from history `H`. -/
def E {α : Type} (c : List Update → Update → ℝ) (g : α → List Update → ℝ) :
    Adv α → List Update → ℝ
  | ret a, H => g a H
  | emit u r, H => c H u + E c g r (H ++ [u])
  | unif n f, H => (∑ i, E c g (f i) H) / ((n : ℝ) + 1)

/-- The realizations of a process: emitted update list and result. -/
inductive Path {α : Type} : Adv α → List Update → α → Prop where
  | ret (a : α) : Path (ret a) [] a
  | emit (u : Update) {r : Adv α} {us : List Update} {a : α} :
      Path r us a → Path (emit u r) (u :: us) a
  | unif {n : ℕ} {f : Fin (n + 1) → Adv α} (i : Fin (n + 1)) {us : List Update} {a : α} :
      Path (f i) us a → Path (unif n f) us a

/-- Translate an update to the subtree of `ℓ`. -/
def embedU (ℓ : List ℕ) (u : Update) : Update := (ℓ ++ u.1, u.2)

/-- Run a relative process inside the subtree of the leaf `ℓ`. -/
def embed (ℓ : List ℕ) : Adv (List ℕ) → Adv (List ℕ)
  | ret t => ret (ℓ ++ t)
  | emit u r => emit (embedU ℓ u) (embed ℓ r)
  | unif n f => unif n (fun i => embed ℓ (f i))

end Adv

/-- Accumulated step cost along an update list. -/
def pathsum (c : List Update → Update → ℝ) : List Update → List Update → ℝ
  | _, [] => 0
  | H, u :: us => c H u + pathsum c (H ++ [u]) us

/-- Mass inside the instance. -/
def tau (y : FracAlg) (h : List Update) : ℝ := ∑ v ∈ layer h, y h v

/-- Transport cost of one update plus the escape price `P` times the change of the inner mass. -/
def scost (P : ℝ) (y : FracAlg) (h : List Update) (u : Update) : ℝ :=
  transport (layer h ∪ layer (h ++ [u])) (y h) (y (h ++ [u])) + P * |tau y (h ++ [u]) - tau y h|

/-- Sub-feasibility on width-`w` histories: nonnegative, supported on the layer, mass `≤ 1`. -/
def SubFeas (w : ℕ) (y : FracAlg) : Prop :=
  ∀ h, WellFormed h → HasWidth w h →
    (∀ v, 0 ≤ y h v) ∧ (∀ v, v ∉ layer h → y h v = 0) ∧ tau y h ≤ 1

/-- Structural properties of a random instance of width `w` and depth `D`. -/
def Good (w D : ℕ) (r : Adv (List ℕ)) : Prop :=
  ∀ us t, Adv.Path r us t → WellFormed us ∧ HasWidth w us ∧ layer us = {t} ∧ t.length = D ∧
    ∀ p, p <+: us → ∀ v ∈ layer p, v.length ≤ D

/-- `G` is a hard family of width `w` with ratio `C` and depth `D` at every scale (with escape price). -/
def Hard (w : ℕ) (C : ℝ) (D : ℕ) (G : ℕ → Adv (List ℕ)) : Prop :=
  ∀ s : ℕ, 1 ≤ s → Good w (s * D) (G s) ∧
    ∀ y, SubFeas w y →
      C * ((s * D : ℕ) : ℝ) * tau y [] ≤
        Adv.E (scost (C * ((s * D : ℕ) : ℝ)) y) (fun _ _ => 0) (G s) []

/-- A chain of `n` unary forks below `ℓ`. -/
def chain : List ℕ → ℕ → Adv (List ℕ)
  | ℓ, 0 => Adv.ret ℓ
  | ℓ, n + 1 => Adv.emit (ℓ, 1) (chain (ℓ ++ [0]) n)

/-- Level 1: a chain of length `s`. -/
def gen1 (s : ℕ) : Adv (List ℕ) := chain [] s

/-- Stage 1: `n` pairs of copies (left then right) of `G s`. -/
def stage1 (G : ℕ → Adv (List ℕ)) (s : ℕ) : ℕ → List ℕ → List ℕ → Adv (List ℕ × List ℕ)
  | 0, a, b => Adv.ret (a, b)
  | n + 1, a, b =>
      (Adv.embed a (G s)).bind fun a' => (Adv.embed b (G s)).bind fun b' => stage1 G s n a' b'

/-- Stage 3: `k` copies of `G s` on the surviving leaf. -/
def stage3 (G : ℕ → Adv (List ℕ)) (s : ℕ) : ℕ → List ℕ → Adv (List ℕ)
  | 0, ℓ => Adv.ret ℓ
  | k + 1, ℓ => (Adv.embed ℓ (G s)).bind fun ℓ' => stage3 G s k ℓ'

/-- Stage 2 (`r` random phases left, advance counts `nL`, `nR`), followed by the kill and stage 3. -/
def stage2 (G : ℕ → Adv (List ℕ)) (s m : ℕ) : ℕ → List ℕ → List ℕ → ℕ → ℕ → Adv (List ℕ)
  | 0, a, b, nL, nR =>
      if nR ≤ nL then Adv.emit (a, 0) (stage3 G s (2 * m - nR) b)
      else Adv.emit (b, 0) (stage3 G s (2 * m - nL) a)
  | r + 1, a, b, nL, nR =>
      Adv.unif 1 fun i =>
        if i = 0 then (Adv.embed a (G s)).bind fun a' => stage2 G s m r a' b (nL + 1) nR
        else (Adv.embed b (G s)).bind fun b' => stage2 G s m r a b' nL (nR + 1)

/-- Level `w+1` at scale `s` built from the level-`w` family `G`. -/
def genSucc (G : ℕ → Adv (List ℕ)) (m e : ℕ) (s : ℕ) : Adv (List ℕ) :=
  Adv.emit ([], 2) <|
    (chain [0] (s * (1 + e) - 1)).bind fun a =>
      (chain [1] (s * (1 + e) - 1)).bind fun b =>
        (stage1 G s (m * m) a b).bind fun p => stage2 G (s * m) m m p.1 p.2 0 0

/-- Stage-2/3 value coefficient (expected remaining number of copies paid per unit mass). -/
def Gf (m : ℕ) : ℕ → ℕ → ℕ → ℝ
  | 0, nL, nR => 2 * (m : ℝ) - (min nL nR : ℕ)
  | r + 1, nL, nR => 1 / 2 + (Gf m r (nL + 1) nR + Gf m r nL (nR + 1)) / 2

/-- Parameters of the recursion. -/
def mOf (C : ℝ) : ℕ := ⌈C⌉₊ + 1024
def eOf (C : ℝ) (D : ℕ) : ℕ := ⌈C * D⌉₊
def Dnext (C : ℝ) (D : ℕ) : ℕ := 1 + eOf C D + 3 * (mOf C * mOf C) * D
def Cnext (C : ℝ) (D : ℕ) : ℝ :=
  C * D * ((mOf C * mOf C : ℕ) + (mOf C : ℝ) * Gf (mOf C) (mOf C) 0 0) / (Dnext C D : ℝ)

/-- The constant of the recursion `C' ≥ C + γ √C`. -/
def γ : ℝ := 1 / 2112

end

end CollectiveTreeExploration.Async.LB.BCR


