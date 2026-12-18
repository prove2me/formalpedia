-- Prove2me | Definitions.hex_59.hex_3d.Def_ProperEqExtensive_PPADRed_Ext
-- name    : ProperEqExtensive_PPADRed_Ext
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T08:18:56.98732+00:00
-- url     : https://prove2.me/theorems/593d50f6-ae3f-586f-bb8e-c822c8e05db4
-- title:
--   Extraction LP for the PPAD reduction (proper equilibrium)
-- statement:
--   Definitions for the **extraction step** of the PPAD membership proof for exact normal-form proper equilibria of polymatrix extensive-form games (arXiv:2602.10096, Theorem 5.7 via Lemma 5.4). Given a rational vector $z$ whose profile $x$ is a floor $\hat\varepsilon$-sequentially proper equilibrium, $\hat\varepsilon = 2^{-(|\langle\Gamma\rangle|+10)^6}$, the extraction algorithm freezes the combinatorial pattern of $x$ into a linear program whose vertices can be rounded to an exact proper equilibrium.
--
--   1. **Reference-point linearisation.** With $r$ the pure profile that always plays the first action, player $i$'s linearised utility vector is
--   $$\tilde u_i(x)[\sigma] = \sum_{j\ne i} u_i(x_j, r_{-ij})[\sigma] - (n-2)\, u_i(r_{-i})[\sigma],$$
--   which is affine in $x$ (`utConst`, `utTerms`, `utVec`). For polymatrix games it agrees with $u_i(x)$ on sequence-form strategies.
--   2. **Frozen best actions.** A dynamic program (`Sstep`, `Sf`, `bestF`, `bestAct`) picks a best action $b(j)$ at every decision point for the utility $\tilde u_i(x)$. The frozen pure strategy $s_\sigma$ (`frz`) follows the root path to $\sigma$ and plays $b$ elsewhere; at $x$ its value $\langle \tilde u_i(x), s_\sigma\rangle$ equals $u^*(\sigma)$.
--   3. **The extraction polyhedron** $Q(\varepsilon)$ (`playerRows`, `extRowsT`, `extRows`, `extPoly`), in flat coordinates (sequence $\sigma$ of player $i$ is coordinate $\mathrm{off}_i+\sigma$). Its rows are:
--      - the sequence-form equations;
--      - the floor $x_i[\sigma] \ge (\varepsilon/2)^{m_i}$;
--      - Bellman rows $\langle \tilde u_i(x), s_a - s_{b(j)}\rangle \le 0$ for every action $a$ of every decision point $j$;
--      - the order of the frozen values $\langle \tilde u_i(x), s_\sigma\rangle$ observed at the input profile;
--      - the ratio rows $x_i[\sigma] \le \varepsilon\, x_i[\sigma']$ for every strictly ordered pair.
--
--      Every row has the form $(a + \varepsilon a')\cdot x \le \beta + \beta' \varepsilon^{e}$ (`RowT`, `evalRow`), so the polyhedron depends polynomially on $\varepsilon$. There are polynomially many rows.
--   4. **Output.** `zProf` reads the input profile from coordinates $1,\dots,d$ of $z$. `extOut` rounds each coordinate of an LP vertex to the closest continued-fraction convergent with denominator at most `qBound` $= 2^{(|\langle\Gamma\rangle|+10)^3}$, using `ratRound`.
--
--   **Formalization Note.** `bestAct` falls back to the root when the dynamic program returns an out-of-range index; this never happens for a well-formed tree.
-- source:
--   arXiv:2602.10096v1, Theorem 5.7 (PPAD membership via Lemma 5.4, LP (4), Lemma 4.1 dynamic program)

import Mathlib
import Definitions.hex_0f.hex_81.Def_ProperEqExtensive_PPADRed
import Definitions.hex_df.hex_f7.Def_ProperEqExtensive_PPADRed_RatRound

noncomputable section

namespace ProperEqExtensive.PPADRed.Ext

open ProperEqExtensive Classical

/-! ### Tree helpers -/

/-- The actions of decision point `j`, in increasing order. -/
def actL (T : TFDP) (j : Fin T.k) : List (Fin T.m) :=
  (List.finRange T.m).filter (fun σ => T.dec σ = some j)

/-- The first action of decision point `j`. -/
def act0 (T : TFDP) (j : Fin T.k) : Fin T.m := (actL T j).headD T.root

/-- The pure sequence-form strategy (a `0/1` vector) that plays action `c j` at every decision
point `j`: a sequence is played iff every action on its root path is the chosen one. -/
def pureOf (T : TFDP) (c : Fin T.k → Fin T.m) (τ : Fin T.m) : ℚ :=
  if ∀ τ', T.Anc τ' τ → ∀ j, T.dec τ' = some j → τ' = c j then 1 else 0

/-- The reference pure strategy: always play the first action. -/
def refStrat (T : TFDP) : Fin T.m → ℚ := pureOf T (act0 T)

/-- The choice function that follows the root path to `σ` and plays `b` everywhere else. -/
def pathChoice (T : TFDP) (b : Fin T.k → Fin T.m) (σ : Fin T.m) (j : Fin T.k) : Fin T.m :=
  if h : ∃ a ∈ T.acts j, T.Anc a σ then h.choose else b j

/-- The frozen pure strategy through `σ`: follow the root path to `σ`, play `b` elsewhere. -/
def frz (T : TFDP) (b : Fin T.k → Fin T.m) (σ : Fin T.m) : Fin T.m → ℚ :=
  pureOf T (pathChoice T b σ)

/-! ### Reference-point linearisation of the utilities -/

/-- Constant part of `ũ_i(x)[σ] = ∑_{j ≠ i} u_i(x_j, r_{-ij})[σ] − (n − 2) u_i(r_{-i})[σ]`. -/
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

/-- The linearised utility vector `ũ_i(x)` of player `i` at a rational profile `x`. -/
def utVec (Γ : EFG) (x : ∀ j, Fin (Γ.T j).m → ℚ) (i : Fin Γ.n) (σ : Fin (Γ.T i).m) : ℚ :=
  utConst Γ i σ + ((utTerms Γ i σ).map (fun p => p.1 * x p.2.1 p.2.2)).sum

/-! ### Dynamic programming for `u*` (frozen best actions) -/

/-- Tree data: root, parents, decision points (`0` = none, `j + 1` = `some j`), utilities. -/
abbrev Data := ℕ × List ℕ × List ℕ × List ℚ

/-- Value of a support set. -/
def valS (us : List ℚ) (s : List Bool) : ℚ :=
  (((List.range us.length).filter (fun i => s.getD i false)).map (fun i => us.getD i 0)).sum

/-- The first action of maximum value. -/
def bestOf (us : List ℚ) (S : List (List Bool)) (as : List ℕ) : ℕ :=
  (as.find? (fun a => as.all (fun b => decide (valS us (S.getD b []) ≤ valS us (S.getD a []))))).getD 0

/-- One round of the frozen-support recursion `S(τ) = {τ} ∪ ⋃_{j below τ} S(best j)`. -/
def Sstep (p : List ℚ × List (List ℕ) × List (List ℕ)) (S : List (List Bool)) :
    List (List Bool) :=
  (List.range p.1.length).map (fun τ => (List.range p.1.length).map (fun i =>
    i == τ || (p.2.2.getD τ []).any (fun j =>
      (S.getD (bestOf p.1 S (p.2.1.getD j [])) []).getD i false)))

section
variable (d : Data)

/-- Number of sequences. -/
def M : ℕ := d.2.2.2.length
/-- Number of decision points. -/
def K : ℕ := d.2.1.length
/-- Decision point code of a sequence. -/
def decOf (σ : ℕ) : ℕ := d.2.2.1.getD σ 0
/-- Parent sequence of a decision point. -/
def parOf (j : ℕ) : ℕ := d.2.1.getD j 0
/-- Actions of every decision point. -/
def actsL : List (List ℕ) :=
  (List.range (K d)).map (fun j => (List.range (M d)).filter (fun a => decOf d a == j + 1))
/-- Decision points below every sequence. -/
def kidsJ : List (List ℕ) :=
  (List.range (M d)).map (fun τ => (List.range (K d)).filter (fun j => parOf d j == τ))
/-- The frozen supports after `M` rounds. -/
def Sf : List (List Bool) := (Sstep (d.2.2.2, actsL d, kidsJ d))^[M d] []
/-- The best action of decision point `j`. -/
def bestF (j : ℕ) : ℕ := bestOf d.2.2.2 (Sf d) ((actsL d).getD j [])

end

/-- Code of an optional decision point. -/
def decN {k : ℕ} : Option (Fin k) → ℕ
  | none => 0
  | some j => j.val + 1

/-- The data of a tree-form decision problem with utility vector `u`. -/
def dataOf (T : TFDP) (u : Fin T.m → ℚ) : Data :=
  ((T.root : ℕ), List.ofFn (fun j => (T.parent j : ℕ)), List.ofFn (fun σ => decN (T.dec σ)),
    List.ofFn u)

/-- A best action at every decision point for the utility vector `u` (dynamic programming). -/
def bestAct (T : TFDP) (u : Fin T.m → ℚ) (j : Fin T.k) : Fin T.m :=
  if h : bestF (dataOf T u) j < T.m then ⟨bestF (dataOf T u) j, h⟩ else T.root

/-! ### The extraction polyhedron -/

/-- A row template `(a, a', β, β', e)`: the constraint `(a + ε a') · x ≤ β + β' ε^e` on flat
profile vectors `x ∈ ℝ^d` (coordinate `off_i + σ` is player `i`'s sequence `σ`). -/
abbrev RowT (Γ : EFG) : Type := (Fin Γ.dim → ℚ) × (Fin Γ.dim → ℚ) × ℚ × ℚ × ℕ

/-- The unit vector of player `i`'s sequence `σ` in flat coordinates. -/
def unitR (Γ : EFG) (i : Fin Γ.n) (σ : Fin (Γ.T i).m) : Fin Γ.dim → ℚ :=
  fun c => if (c : ℕ) = Γ.off i + σ then 1 else 0

/-- The row `⟨ũ_i(x), v⟩ ≤ 0`, linear in the flat profile `x`. -/
def utRow (Γ : EFG) (i : Fin Γ.n) (v : Fin (Γ.T i).m → ℚ) : RowT Γ :=
  (fun c => ∑ σ, v σ * (((utTerms Γ i σ).filter
      (fun p => Γ.off p.2.1 + (p.2.2 : ℕ) = (c : ℕ))).map Prod.fst).sum,
   0, -∑ σ, v σ * utConst Γ i σ, 0, 0)

/-- The trivial row `0 ≤ 0`. -/
def zeroRow (Γ : EFG) : RowT Γ := (0, 0, 0, 0, 0)

/-- Player `i`'s rows, frozen at the pattern of the rational profile `xq`: sequence-form
equations, floor `x[σ] ≥ (ε/2)^{m_i}`, Bellman rows (the frozen best action at every decision
point is optimal), the order of the frozen values `u*(σ) = ⟨ũ_i(x), s_σ⟩`, and the ratio rows
`x[σ] ≤ ε x[σ']` for strictly ordered pairs. -/
def playerRows (Γ : EFG) (xq : ∀ j, Fin (Γ.T j).m → ℚ) (i : Fin Γ.n) : List (RowT Γ) :=
  let T := Γ.T i
  let u := utVec Γ xq i
  let b := bestAct T u
  let s := frz T b
  let val : Fin T.m → ℚ := fun σ => ∑ τ, u τ * s σ τ
  [(unitR Γ i T.root, 0, 1, 0, 0), (-unitR Γ i T.root, 0, -1, 0, 0)] ++
  (List.finRange T.k).flatMap (fun j =>
    [(unitR Γ i (T.parent j) - ∑ a ∈ T.acts j, unitR Γ i a, 0, 0, 0, 0),
     (-(unitR Γ i (T.parent j) - ∑ a ∈ T.acts j, unitR Γ i a), 0, 0, 0, 0)]) ++
  (List.finRange T.m).map (fun σ => (-unitR Γ i σ, 0, 0, -(1 / 2) ^ T.m, T.m)) ++
  (List.finRange T.m).map (fun σ => match T.dec σ with
    | none => zeroRow Γ
    | some j => utRow Γ i (s σ - s (b j))) ++
  (List.finRange T.m).flatMap (fun σ => (List.finRange T.m).flatMap (fun σ' =>
    [if val σ ≤ val σ' then utRow Γ i (s σ - s σ') else zeroRow Γ,
     if val σ' ≤ val σ then utRow Γ i (s σ' - s σ) else zeroRow Γ,
     if val σ < val σ' then (unitR Γ i σ, -unitR Γ i σ', 0, 0, 0) else zeroRow Γ]))

/-- All row templates. -/
def extRowsT (Γ : EFG) (xq : ∀ j, Fin (Γ.T j).m → ℚ) : List (RowT Γ) :=
  (List.finRange Γ.n).flatMap (playerRows Γ xq)

/-- A row template evaluated at `ε`: `(a + ε a', β + β' ε^e)`. -/
def evalRow {Γ : EFG} (ε : ℚ) (r : RowT Γ) : (Fin Γ.dim → ℚ) × ℚ :=
  (fun c => r.1 c + ε * r.2.1 c, r.2.2.1 + r.2.2.2.1 * ε ^ r.2.2.2.2)

/-- The rows `a · x ≤ β` of the extraction LP at `ε`. -/
def extRows (Γ : EFG) (xq : ∀ j, Fin (Γ.T j).m → ℚ) (ε : ℚ) : List ((Fin Γ.dim → ℚ) × ℚ) :=
  (extRowsT Γ xq).map (evalRow ε)

/-- The real polyhedron of the extraction LP. -/
def extPoly (Γ : EFG) (xq : ∀ j, Fin (Γ.T j).m → ℚ) (ε : ℚ) : Set (Fin Γ.dim → ℝ) :=
  {x | ∀ r ∈ extRows Γ xq ε, ∑ c, (r.1 c : ℝ) * x c ≤ (r.2 : ℝ)}

/-- The rational profile stored in coordinates `1, …, d` of a rational vector `z`. -/
def zProf (Γ : EFG) {N : ℕ} (z : Fin N → ℚ) : ∀ i, Fin (Γ.T i).m → ℚ :=
  fun i σ => if h : 1 + Γ.off i + σ < N then z ⟨1 + Γ.off i + σ, h⟩ else 0

/-- The denominator bound used for rounding: `2^{(|⟨Γ⟩| + 10)^3}`. -/
def qBound (Γ : EFG) : ℕ := 2 ^ ((Γ.enc.length + 10) ^ 3)

/-- The extracted profile: coordinate `off_i + σ` of the LP vertex `l`, rounded to the closest
continued-fraction convergent with denominator at most `qBound Γ`. -/
def extOut (Γ : EFG) (l : List ℚ) : ∀ i, Fin (Γ.T i).m → ℚ :=
  fun i σ => ratRound (l.getD (Γ.off i + σ) 0) (qBound Γ)

end ProperEqExtensive.PPADRed.Ext


