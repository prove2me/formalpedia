-- Prove2me | Definitions.hex_ff.hex_2d.Def_ProperEqExtensive_PPADRed_Circ
-- name    : ProperEqExtensive_PPADRed_Circ
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T08:25:47.680829+00:00
-- url     : https://prove2.me/theorems/ff2d9556-a78f-5670-8c36-0e756e8d0d77
-- title:
--   PPAD circuit for polymatrix sequence-form games
-- statement:
--   This file defines the arithmetic circuit $C_\Gamma$ used in the PPAD-membership part of Theorem 5.7. The circuit is built for a game $\Gamma$ in sequence form whose players $i$ have tree-form decision problems with sequence sets $\Sigma_i$, $|\Sigma_i| = m_i$, and $d = \sum_i m_i$. The fixed points of $C_\Gamma$ are $\hat\varepsilon$-sequentially proper equilibria, with $\hat\varepsilon = \hat\varepsilon(\Gamma)$ the parameter `ppadEps`.
--
--   The circuit has $N = 1 + d$ inputs and $N$ outputs. Input $1 + \mathrm{off}_i + \sigma$ holds player $i$'s sequence-form coordinate $x_i[\sigma]$, and coordinate $0$ is a dummy whose output is the constant $0$. For each player $i$ the circuit computes the following quantities.
--
--   1. **Linearised utilities.** Let $r$ be the reference profile in which every player always picks the first action. The circuit computes
--   $$\tilde u_i(x) = \sum_{j \ne i} u_i(x_j, r_{-ij}) - (n-2)\, u_i(r_{-i}),$$
--   which is affine in $x$ with rational coefficients. For polymatrix games, $\langle \tilde u_i(x), y\rangle = \langle u_i(x), y\rangle$ for all $x \in \prod_j X_j$ and $y \in X_i$.
--   2. **Values $u^*$ by max-plus dynamic programming.** The circuit runs $m_i$ rounds of
--   $$W(\tau) \leftarrow \tilde u_i(\tau) + \sum_{j:\, p_j = \tau} \max_{a \in A_j} W(a),$$
--   then sets $V(j) = \max_{a \in A_j} W(a)$ and
--   $$u^*(\sigma) = W(\varnothing) - \sum_{\tau \preceq \sigma,\ \tau = ja} \bigl(V(j) - W(\tau)\bigr).$$
--   3. **One projected step for LP (4).** The rows $a_r \cdot x \le b_r$ are: the sequence-form equations $x[\varnothing] = 1$ and $x[p_j] = \sum_{a \in A_j} x[ja]$ (each as two inequalities), the floors $x[\sigma] \ge (\hat\varepsilon/2)^{m_i}$, and the conditional rows $x[\sigma] - \hat\varepsilon\, x[\sigma'] \le 0$. The activity weight is $h_r = 1$ for the first three kinds and $h_r = u^*(\sigma') - u^*(\sigma)$ for a conditional row. The output block is
--   $$x_i \mapsto \operatorname{clamp}_{[0,1]}\Bigl(x_i - \sum_r \min\bigl([h_r]^+, [a_r\cdot x_i - b_r]^+\bigr)\, a_r\Bigr).$$
--
--   Every multiplication gate multiplies by a constant gate, so the circuit is piecewise linear, and it maps $[0,1]^N$ into itself. The gate list is produced by a small builder: `emit` appends a gate, `lin` computes affine combinations, `fmax` running maxima, and `mapB` loops. Only data encoded in $\langle\Gamma\rangle$ enters the construction; the depth witness of the decision problems is never used.
--
--   **Formalization Note** `gen Γ` is the circuit; `genB Γ` is the underlying gate-list builder. The ancestor relation and the reference strategy are defined with classical decidability.
-- source:
--   arXiv:2602.10096v1 (Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 5, proof of Theorem 5.7 (PPAD membership for polymatrix games), LP (4) p. 10 and the CLF gadget; reference-point linearisation of polymatrix utilities

import Mathlib
import Definitions.hex_0f.hex_81.Def_ProperEqExtensive_PPADRed

noncomputable section

namespace ProperEqExtensive.PPADRed

open ProperEqExtensive Classical

/-- A circuit-building step: appends gates to the current gate list and returns a result
(typically the position of a gate). -/
abbrev Bld (α : Type) : Type := List Gate → α × List Gate

/-- Append one gate; returns its position. -/
def emit (g : Gate) : Bld ℕ := fun gs => (gs.length, gs ++ [g])

/-- Sequential composition of building steps. -/
def bnd {β γ : Type} (b1 : Bld β) (b2 : β → Bld γ) : Bld γ := fun gs => b2 (b1 gs).1 (b1 gs).2

/-- Multiply the gate at position `a` by the rational constant `q`. -/
def mulc (q : ℚ) (a : ℕ) : Bld ℕ := fun gs =>
  let r := emit (.const q) gs
  emit (.mul r.1 a) r.2

/-- `v[base] + ∑ q * v[s]` over the list of pairs `(q, s)`. -/
def lin (base : ℕ) : List (ℚ × ℕ) → Bld ℕ
  | [] => fun gs => (base, gs)
  | t :: ts => fun gs =>
    let r1 := mulc t.1 t.2 gs
    let r2 := emit (.add base r1.1) r1.2
    lin r2.1 ts r2.2

/-- Running maximum `max(… max(v[acc], v[s₁]) …, v[s_k])`. -/
def fmax (acc : ℕ) : List ℕ → Bld ℕ
  | [] => fun gs => (acc, gs)
  | s :: ss => fun gs =>
    let r := emit (.max acc s) gs
    fmax r.1 ss r.2

/-- Run a builder for every element of a list; returns the results as a function. -/
def mapB {α β : Type} [DecidableEq α] [Inhabited β] (f : α → Bld β) : List α → Bld (α → β)
  | [] => fun gs => (fun _ => default, gs)
  | a :: l => fun gs =>
    let r1 := f a gs
    let r2 := mapB f l r1.2
    (fun b => if b = a then r1.1 else r2.1 b, r2.2)

/-- The actions of decision point `j`, in increasing order. -/
def actL (T : TFDP) (j : Fin T.k) : List (Fin T.m) :=
  (List.finRange T.m).filter (fun σ => T.dec σ = some j)

/-- The decision points directly below the sequence `τ`. -/
def kidL (T : TFDP) (τ : Fin T.m) : List (Fin T.k) :=
  (List.finRange T.k).filter (fun j => T.parent j = τ)

/-- The sequences on the root-to-`σ` path. -/
def ancL (T : TFDP) (σ : Fin T.m) : List (Fin T.m) :=
  (List.finRange T.m).filter (fun τ => T.Anc τ σ)

/-- The first action of decision point `j`. -/
def act0 (T : TFDP) (j : Fin T.k) : Fin T.m := (actL T j).headD T.root

/-- The reference pure strategy: always play the first action. -/
def refStrat (T : TFDP) (τ : Fin T.m) : ℚ :=
  if ∀ τ', T.Anc τ' τ → ∀ j, T.dec τ' = some j → τ' = act0 T j then 1 else 0

/-- The input position of coordinate `τ` of player `j`. -/
def xslot (Γ : EFG) (j : Fin Γ.n) (τ : Fin (Γ.T j).m) : ℕ := 1 + Γ.off j + τ

/-- Constant part of the reference-point linearisation `ũ_i(x)[σ]`. -/
def utConst (Γ : EFG) (i : Fin Γ.n) (σ : Fin (Γ.T i).m) : ℚ :=
  ((Γ.terms.filter (fun t => t.seq i = σ)).map (fun t =>
    -((Γ.n : ℚ) - 2) * t.pay i * ∏ l ∈ Finset.univ.erase i, refStrat (Γ.T l) (t.seq l))).sum

/-- Linear part of `ũ_i(x)[σ]`: pairs (coefficient, coordinate `(j, τ)`). -/
def utTerms (Γ : EFG) (i : Fin Γ.n) (σ : Fin (Γ.T i).m) :
    List (ℚ × (Σ j : Fin Γ.n, Fin (Γ.T j).m)) :=
  (Γ.terms.filter (fun t => t.seq i = σ)).flatMap (fun t =>
    ((List.finRange Γ.n).filter (fun j => j ≠ i)).map (fun j =>
      (t.pay i * ∏ l ∈ (Finset.univ.erase i).erase j, refStrat (Γ.T l) (t.seq l),
        (⟨j, t.seq j⟩ : Σ j : Fin Γ.n, Fin (Γ.T j).m))))

/-- A linear constraint `a · x ≤ b`, active with weight `h = 1` (`hs = none`) or
`h = u*(σ') − u*(σ)` (`hs = some (σ, σ')`). -/
structure Row (m : ℕ) where
  a : Fin m → ℚ
  b : ℚ
  hs : Option (Fin m × Fin m)

instance (m : ℕ) : Inhabited (Row m) := ⟨⟨fun _ => 0, 0, none⟩⟩

/-- Unit vector. -/
def eV {m : ℕ} (σ : Fin m) : Fin m → ℚ := fun l => if l = σ then 1 else 0

/-- The constraints of LP (4): `x ∈ X` (two inequalities per equation), the floor
`x[σ] ≥ (ε/2)^m`, and the conditional constraints `x[σ] − ε x[σ'] ≤ 0`. -/
def rowsOf (T : TFDP) (ε : ℚ) : List (Row T.m) :=
  [⟨eV T.root, 1, none⟩, ⟨fun l => -eV T.root l, -1, none⟩] ++
  (List.finRange T.k).flatMap (fun j =>
    [⟨fun l => eV (T.parent j) l - (if T.dec l = some j then 1 else 0), 0, none⟩,
     ⟨fun l => -(eV (T.parent j) l - (if T.dec l = some j then 1 else 0)), 0, none⟩]) ++
  (List.finRange T.m).map (fun σ => ⟨fun l => -eV σ l, -(ε / 2) ^ T.m, none⟩) ++
  (List.finRange T.m).flatMap (fun σ => (List.finRange T.m).map (fun σ' =>
    ⟨fun l => eV σ l - ε * eV σ' l, 0, some (σ, σ')⟩))

/-- Stage 1: the reference-point linearised utility vector `ũ_i(x)` (affine in `x`). -/
def stU (Γ : EFG) (i : Fin Γ.n) (X : ℕ → ℕ) : Bld (Fin (Γ.T i).m → ℕ) :=
  mapB (fun σ : Fin (Γ.T i).m => bnd (emit (.const (utConst Γ i σ))) (fun c =>
      lin c ((utTerms Γ i σ).map (fun p => (p.1, X (xslot Γ p.2.1 p.2.2))))))
    (List.finRange (Γ.T i).m)

/-- `V(j) = max_{a ∈ A_j} W(a)`. -/
def stV (T : TFDP) (W : Fin T.m → ℕ) : Bld (Fin T.k → ℕ) :=
  mapB (fun j => fmax (W (act0 T j)) ((actL T j).map W)) (List.finRange T.k)

/-- `t` rounds of the max-plus recursion `W(τ) ← ũ(τ) + ∑_{j below τ} max_{a ∈ A_j} W(a)`. -/
def rounds (T : TFDP) (U : Fin T.m → ℕ) : ℕ → (Fin T.m → ℕ) → Bld (Fin T.m → ℕ)
  | 0, W => fun gs => (W, gs)
  | t + 1, W => fun gs =>
    let rV := stV T W gs
    let rW := mapB (fun τ => lin (U τ) ((kidL T τ).map (fun j => (1, rV.1 j))))
      (List.finRange T.m) rV.2
    rounds T U t rW.1 rW.2

/-- The loss gate of sequence `τ`: `0` at the root, `V(j) − W(τ)` for `τ ∈ A_j`. -/
def dgate (T : TFDP) (zs : ℕ) (V : Fin T.k → ℕ) (W : Fin T.m → ℕ) (τ : Fin T.m) :
    Option (Fin T.k) → Bld ℕ
  | none => fun gs => (zs, gs)
  | some j => emit (.sub (V j) (W τ))

/-- The losses `V(j) − W(ja)` of the non-root sequences. -/
def stD (T : TFDP) (zs : ℕ) (V : Fin T.k → ℕ) (W : Fin T.m → ℕ) : Bld (Fin T.m → ℕ) :=
  mapB (fun τ : Fin T.m => dgate T zs V W τ (T.dec τ)) (List.finRange T.m)

/-- `u*(σ) = W(∅) − ∑_{τ ⪰ σ} (V(dec τ) − W(τ))`. -/
def stS (T : TFDP) (W D : Fin T.m → ℕ) : Bld (Fin T.m → ℕ) :=
  mapB (fun σ : Fin T.m => lin (W T.root) ((ancL T σ).map (fun τ => (-1, D τ))))
    (List.finRange T.m)

/-- The activity weight of a row: the constant gate `1`, or `u*(σ') − u*(σ)`. -/
def hgate {m : ℕ} (os : ℕ) (S : Fin m → ℕ) : Option (Fin m × Fin m) → Bld ℕ
  | none => fun gs => (os, gs)
  | some p => emit (.sub (S p.2) (S p.1))

/-- The weight `λ_r = min([h_r]⁺, [a_r · x − b_r]⁺)` of row `ρ` of LP (4). -/
def rowB (Γ : EFG) (i : Fin Γ.n) (zs os : ℕ) (X : ℕ → ℕ) (S : Fin (Γ.T i).m → ℕ) (ρ : ℕ) :
    Bld ℕ :=
  let row := (rowsOf (Γ.T i) (ppadEps Γ)).getD ρ default
  bnd (emit (.const (-row.b))) fun c =>
  bnd (lin c ((List.finRange (Γ.T i).m).map (fun l => (row.a l, X (xslot Γ i l))))) fun g =>
  bnd (emit (.max g zs)) fun gp =>
  bnd (hgate os S row.hs) fun h =>
  bnd (emit (.max h zs)) fun hp =>
  emit (.min hp gp)

/-- The row weights of player `i`. -/
def stL (Γ : EFG) (i : Fin Γ.n) (zs os : ℕ) (X : ℕ → ℕ) (S : Fin (Γ.T i).m → ℕ) : Bld (ℕ → ℕ) :=
  mapB (rowB Γ i zs os X S) (List.range (rowsOf (Γ.T i) (ppadEps Γ)).length)

/-- Output gate of coordinate `σ`: `clamp_{[0,1]}(x[σ] − ∑_r λ_r a_r[σ])`. -/
def outB (Γ : EFG) (i : Fin Γ.n) (zs os : ℕ) (X : ℕ → ℕ) (L : ℕ → ℕ) (σ : Fin (Γ.T i).m) :
    Bld ℕ :=
  let rows := rowsOf (Γ.T i) (ppadEps Γ)
  bnd (lin zs ((List.range rows.length).map (fun ρ => ((rows.getD ρ default).a σ, L ρ)))) fun s =>
  bnd (emit (.sub (X (xslot Γ i σ)) s)) fun d =>
  bnd (emit (.min d os)) fun e =>
  emit (.max e zs)

/-- One clamped projected step for player `i`. -/
def stO (Γ : EFG) (i : Fin Γ.n) (zs os : ℕ) (X : ℕ → ℕ) (L : ℕ → ℕ) : Bld (Fin (Γ.T i).m → ℕ) :=
  mapB (outB Γ i zs os X L) (List.finRange (Γ.T i).m)

/-- The gates for player `i`: the linearised utility vector, `u*` by max-plus dynamic
programming, the LP (4) row weights, and one clamped projected step. Returns the output gate
of each coordinate. -/
def player (Γ : EFG) (i : Fin Γ.n) (zs os : ℕ) (X : ℕ → ℕ) : Bld (ℕ → ℕ) :=
  bnd (stU Γ i X) fun U =>
  bnd (rounds (Γ.T i) U (Γ.T i).m U) fun W =>
  bnd (stV (Γ.T i) W) fun V =>
  bnd (stD (Γ.T i) zs V W) fun D =>
  bnd (stS (Γ.T i) W D) fun S =>
  bnd (stL Γ i zs os X S) fun L =>
  bnd (stO Γ i zs os X L) fun O =>
  fun gs => (fun σ => if h : σ < (Γ.T i).m then O ⟨σ, h⟩ else zs, gs)

/-- The player owning coordinate `p ≥ 1` of the circuit (coordinate `0` is a dummy). -/
def decodeP (Γ : EFG) (p : ℕ) : Option (Fin Γ.n) :=
  (List.finRange Γ.n).find? (fun i => 1 + Γ.off i ≤ p ∧ p < 1 + Γ.off i + (Γ.T i).m)

/-- All gates of the PPAD circuit: the constant `0`, the inputs `1, …, d`, the constant `1`, and
the gates of every player; returns the zero gate and the players' output gates. -/
def genB (Γ : EFG) : Bld (ℕ × (Fin Γ.n → ℕ → ℕ)) :=
  bnd (emit (.const 0)) fun zs =>
  bnd (mapB (fun p : ℕ => emit (.input p)) (List.range' 1 Γ.dim)) fun X =>
  bnd (emit (.const 1)) fun os =>
  bnd (mapB (fun i : Fin Γ.n => player Γ i zs os X) (List.finRange Γ.n)) fun O =>
  fun gs => ((zs, O), gs)

/-- The PPAD circuit of a game `Γ`: `N = 1 + d` inputs/outputs; output `0` is the constant `0`,
outputs `1 + off_i + σ` are the clamped projected step for player `i`'s LP (4) with `ε = ε̂(Γ)`
and the reference-point linearised utilities. -/
def gen (Γ : EFG) : Circuit :=
  let r := genB Γ []
  { nIn := 1 + Γ.dim, gates := r.2,
    outs := (List.range (1 + Γ.dim)).map (fun p => match decodeP Γ p with
      | some i => r.1.2 i (p - 1 - Γ.off i)
      | none => r.1.1) }

end ProperEqExtensive.PPADRed


