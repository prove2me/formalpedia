-- Prove2me | Definitions.hex_df.hex_a1.Def_ProperEqExtensive_L54G
-- name    : ProperEqExtensive_L54G
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T10:18:07.453787+00:00
-- url     : https://prove2.me/theorems/dfa16396-84d1-56b8-b8c1-249b827235b8
-- title:
--   Lemma 5.4 circuit with an exact polymatrix test
-- statement:
--   This definition gives the arithmetic circuit of Lemma 5.4 for an extensive-form game $\Gamma$ with $n$ players and total sequence-form dimension $d=\sum_i d_i$, together with an exact deterministic test that decides which branch of the circuit to use.
--
--   **Circuit.** The circuit $F:[0,1]\times[0,1]^d\to[0,1]^d$ (`genW`) takes the parameter $\varepsilon$ (input $0$) and a profile $x$ (inputs $1,\dots,d$). For each player $i$ it computes the following.
--
--   1. The utility vector $u_i(x)$. In the linearised branch this is the reference-point linearisation $\tilde u_i(x)$ (`utLin`), which is affine in $x$. In the general branch it is the exact multilinear vector $u_i(x)[\sigma]=\sum_{t:\sigma_i(t)=\sigma}\mathrm{pay}_i(t)\prod_{l\ne i}x_l[\sigma_l(t)]$.
--   2. The values $u^*(\sigma)$, by a max-plus dynamic program over the player's tree.
--   3. The floor $(\varepsilon/2)^{d_i}$, by repeated multiplication with $\varepsilon/2$.
--   4. The rows of LP (4): the sequence-form equalities, the floor constraints $x[\sigma]\ge(\varepsilon/2)^{d_i}$, and the conditional constraints $x[\sigma]-\varepsilon x[\sigma']\le0$, the last active with weight $[u^*(\sigma')-u^*(\sigma)]^+$.
--   5. One clamped projected step $\mathrm{clamp}_{[0,1]}\bigl(x-\sum_r\lambda_r a_r\bigr)$ with $\lambda_r=\min([h_r]^+,[a_r\cdot x-b_r]^+)$.
--
--   In the linearised branch, every multiplication has an operand that is a rational constant or depends only on $\varepsilon$.
--
--   **Test.** For each sequence $\rho$, the canonical pure strategy $c_\rho$ (`canon`) plays towards $\rho$ and plays the first action everywhere else. Let $D_i(x)=u_i(x)-\langle\tilde u_i(x),x_i\rangle$, a sum of terms $c\prod_p x_p[s_p]$ (`dTerms`). The test (`polyTest`) checks, for every player $i$, the exact rational identity
--
--   $$\sum_{\vec\rho}D_i(c_{\vec\rho})^2=\sum_{k,k'}c_kc_{k'}\prod_p M_p[s_{k,p},s_{k',p}]=0,\qquad M_p[\sigma,\tau]=\sum_\rho c_\rho[\sigma]\,c_\rho[\tau].$$
--
--   The circuit `gen` uses the linearised branch exactly when the test passes.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Lemma 5.4 and its proof, p. 14 (PDF p. 16); LP (4), p. 10.

import Mathlib
import Definitions.hex_ff.hex_2d.Def_ProperEqExtensive_PPADRed_Circ

noncomputable section

namespace ProperEqExtensive.L54G

open ProperEqExtensive ProperEqExtensive.PPADRed Classical

/-! ### An exact deterministic polymatrix test -/

/-- The canonical pure strategy through `ρ`: play towards `ρ` at the decision points on the
root-to-`ρ` path and the first action everywhere else. Coordinate `τ` is `1` iff every action on
the root-to-`τ` path is the one this strategy chooses. -/
def canon (T : TFDP) (ρ τ : Fin T.m) : ℚ :=
  if ∀ τ' ∈ ancL T τ, ∀ j, T.dec τ' = some j →
      (τ' ∈ ancL T ρ ∨ ((∀ b ∈ actL T j, b ∉ ancL T ρ) ∧ τ' = act0 T j)) then 1 else 0

/-- Second moments of the canonical pure strategies: `∑_ρ c_ρ[σ] c_ρ[τ]`. -/
def mom (T : TFDP) (σ τ : Fin T.m) : ℚ :=
  ((List.finRange T.m).map (fun ρ => canon T ρ σ * canon T ρ τ)).sum

/-- The root profile: every player at the root sequence. -/
def rootSeq (Γ : EFG) : ∀ p : Fin Γ.n, Fin (Γ.T p).m := fun p => (Γ.T p).root

/-- The terms of `D_i(x) = u_i(x) − ⟨ũ_i(x), x_i⟩`, the difference between player `i`'s utility
and its reference-point linearisation; each term is `c · ∏_p x_p[s_p]`. -/
def dTerms (Γ : EFG) (i : Fin Γ.n) : List (ℚ × (∀ p : Fin Γ.n, Fin (Γ.T p).m)) :=
  Γ.terms.map (fun t => (t.pay i, t.seq)) ++
  Γ.terms.map (fun t => (((Γ.n : ℚ) - 2) * t.pay i *
      ∏ l ∈ Finset.univ.erase i, refStrat (Γ.T l) (t.seq l),
      Function.update (rootSeq Γ) i (t.seq i))) ++
  Γ.terms.flatMap (fun t => ((List.finRange Γ.n).filter (fun j => j ≠ i)).map (fun j =>
      (-(t.pay i * ∏ l ∈ (Finset.univ.erase i).erase j, refStrat (Γ.T l) (t.seq l)),
       Function.update (Function.update (rootSeq Γ) i (t.seq i)) j (t.seq j))))

/-- `∑_{ρ⃗} D_i(c_{ρ⃗})²`, summed over all profiles of canonical pure strategies, expanded
through the second moments. -/
def testSum (Γ : EFG) (i : Fin Γ.n) : ℚ :=
  ((dTerms Γ i).flatMap (fun a => (dTerms Γ i).map (fun b =>
    a.1 * b.1 * ∏ p : Fin Γ.n, mom (Γ.T p) (a.2 p) (b.2 p)))).sum

/-- The polymatrix test: every `D_i` vanishes on all profiles of canonical pure strategies. -/
def polyTest (Γ : EFG) : Bool := decide (∀ i : Fin Γ.n, testSum Γ i = 0)

/-- The reference-point linearised utility vector `ũ_i(x)[σ]` computed by the polymatrix branch
of the circuit (`PPADRed.stU`): `utConst + ∑ coef · x_j[τ]`. -/
def utLin (Γ : EFG) (i : Fin Γ.n) (x : Γ.Profile) (σ : Fin (Γ.T i).m) : ℝ :=
  (utConst Γ i σ : ℝ) + ((utTerms Γ i σ).map (fun p => (p.1 : ℝ) * x p.2.1 p.2.2)).sum

/-- The linearisation is exact on the product of the sequence-form polytopes (as a linear
functional on player `i`'s polytope). -/
def LinExact (Γ : EFG) : Prop :=
  ∀ (i : Fin Γ.n) (x : Γ.Profile), (∀ j, x j ∈ (Γ.T j).seqPoly) →
    ∀ y ∈ (Γ.T i).seqPoly, ip (Γ.uvec i x) y = ip (utLin Γ i x) y

/-! ### The circuit of Lemma 5.4 -/

/-- `acc · e^k` by `k` multiplications. -/
def powB (e : ℕ) : ℕ → ℕ → Bld ℕ
  | acc, 0 => fun gs => (acc, gs)
  | acc, k + 1 => bnd (emit (.mul acc e)) (fun g => powB e g k)

/-- The product `v[acc] · ∏ v[s]` over a list of gates. -/
def prodB : ℕ → List ℕ → Bld ℕ
  | acc, [] => fun gs => (acc, gs)
  | acc, s :: ss => bnd (emit (.mul acc s)) (fun g => prodB g ss)

/-- `v[acc] + ∑_t pay_i(t) ∏_{l ≠ i} x_l[t.seq l]` over a list of terms. -/
def termsB (Γ : EFG) (i : Fin Γ.n) (os : ℕ) (X : ℕ → ℕ) : ℕ → List (EFGTerm Γ.n Γ.T) → Bld ℕ
  | acc, [] => fun gs => (acc, gs)
  | acc, t :: ts =>
    bnd (prodB os (((List.finRange Γ.n).filter (fun l => l ≠ i)).map
      (fun l => X (xslot Γ l (t.seq l))))) fun g =>
    bnd (lin acc [(t.pay i, g)]) fun acc' => termsB Γ i os X acc' ts

/-- Stage 1 for general games: the exact utility vector `u_i(x)[σ]` (multilinear). -/
def stUg (Γ : EFG) (i : Fin Γ.n) (zs os : ℕ) (X : ℕ → ℕ) : Bld (Fin (Γ.T i).m → ℕ) :=
  mapB (fun σ : Fin (Γ.T i).m => termsB Γ i os X zs (Γ.terms.filter (fun t => t.seq i = σ)))
    (List.finRange (Γ.T i).m)

/-- A row `a · x + ε (ae · x) ≤ b − [bf] (ε/2)^m` of LP (4), active with weight `1`
(`hs = none`) or `u*(σ') − u*(σ)` (`hs = some (σ, σ')`). -/
structure Row (m : ℕ) where
  a : Fin m → ℚ
  ae : Fin m → ℚ
  b : ℚ
  bf : Bool
  hs : Option (Fin m × Fin m)

instance (m : ℕ) : Inhabited (Row m) := ⟨⟨fun _ => 0, fun _ => 0, 0, false, none⟩⟩

/-- The rows of LP (4) with `ε` symbolic: `x ∈ X` (two inequalities per equation), the floor
`x[σ] ≥ (ε/2)^m`, and the conditional constraints `x[σ] − ε x[σ'] ≤ 0`. -/
def rows (T : TFDP) : List (Row T.m) :=
  [⟨eV T.root, fun _ => 0, 1, false, none⟩, ⟨fun l => -eV T.root l, fun _ => 0, -1, false, none⟩] ++
  (List.finRange T.k).flatMap (fun j =>
    [⟨fun l => eV (T.parent j) l - (if T.dec l = some j then 1 else 0), fun _ => 0, 0, false, none⟩,
     ⟨fun l => -(eV (T.parent j) l - (if T.dec l = some j then 1 else 0)), fun _ => 0, 0, false,
       none⟩]) ++
  (List.finRange T.m).map (fun σ => ⟨fun l => -eV σ l, fun _ => 0, 0, true, none⟩) ++
  (List.finRange T.m).flatMap (fun σ => (List.finRange T.m).map (fun σ' =>
    ⟨eV σ, fun l => -eV σ' l, 0, false, some (σ, σ')⟩))

/-- The weight `λ_r = min([h_r]⁺, [a_r · x + ε (ae_r · x) − b_r + [bf_r] F]⁺)` of row `ρ`, where
`eg` is the gate of `ε` and `F` the gate of `(ε/2)^m`. -/
def rowB (Γ : EFG) (i : Fin Γ.n) (zs os eg F : ℕ) (X : ℕ → ℕ) (S : Fin (Γ.T i).m → ℕ) (ρ : ℕ) :
    Bld ℕ :=
  let row := (rows (Γ.T i)).getD ρ default
  bnd (emit (.const (-row.b))) fun c =>
  bnd (lin c ((List.finRange (Γ.T i).m).map (fun l => (row.a l, X (xslot Γ i l))))) fun g =>
  bnd (lin zs ((List.finRange (Γ.T i).m).map (fun l => (row.ae l, X (xslot Γ i l))))) fun ge =>
  bnd (emit (.mul eg ge)) fun gem =>
  bnd (emit (.add g gem)) fun g2 =>
  bnd (if row.bf then emit (.add g2 F) else fun gs => (g2, gs)) fun g3 =>
  bnd (emit (.max g3 zs)) fun gp =>
  bnd (hgate os S row.hs) fun h =>
  bnd (emit (.max h zs)) fun hp =>
  emit (.min hp gp)

/-- The row weights of player `i`. -/
def stL (Γ : EFG) (i : Fin Γ.n) (zs os eg F : ℕ) (X : ℕ → ℕ) (S : Fin (Γ.T i).m → ℕ) :
    Bld (ℕ → ℕ) :=
  mapB (rowB Γ i zs os eg F X S) (List.range (rows (Γ.T i)).length)

/-- Output gate of coordinate `σ`: `clamp_{[0,1]}(x[σ] − ∑_r λ_r (a_r[σ] + ε ae_r[σ]))`. -/
def outB (Γ : EFG) (i : Fin Γ.n) (zs os eg : ℕ) (X : ℕ → ℕ) (L : ℕ → ℕ) (σ : Fin (Γ.T i).m) :
    Bld ℕ :=
  let rs := rows (Γ.T i)
  bnd (lin zs ((List.range rs.length).map (fun ρ => ((rs.getD ρ default).a σ, L ρ)))) fun s =>
  bnd (lin zs ((List.range rs.length).map (fun ρ => ((rs.getD ρ default).ae σ, L ρ)))) fun se =>
  bnd (emit (.mul eg se)) fun sem =>
  bnd (emit (.add s sem)) fun tot =>
  bnd (emit (.sub (X (xslot Γ i σ)) tot)) fun d =>
  bnd (emit (.min d os)) fun e =>
  emit (.max e zs)

/-- One clamped projected step for player `i`. -/
def stO (Γ : EFG) (i : Fin Γ.n) (zs os eg : ℕ) (X : ℕ → ℕ) (L : ℕ → ℕ) :
    Bld (Fin (Γ.T i).m → ℕ) :=
  mapB (outB Γ i zs os eg X L) (List.finRange (Γ.T i).m)

/-- The gates for player `i`: the utility vector (linearised if the polymatrix test passes,
exact multilinear otherwise), `u*` by max-plus dynamic programming, the floor `(ε/2)^m`, the
LP (4) row weights, and one clamped projected step. -/
def player (Γ : EFG) (pl : Bool) (i : Fin Γ.n) (zs os eg hh : ℕ) (X : ℕ → ℕ) : Bld (ℕ → ℕ) :=
  bnd (if pl then stU Γ i X else stUg Γ i zs os X) fun U =>
  bnd (rounds (Γ.T i) U (Γ.T i).m U) fun W =>
  bnd (stV (Γ.T i) W) fun V =>
  bnd (stD (Γ.T i) zs V W) fun D =>
  bnd (stS (Γ.T i) W D) fun S =>
  bnd (powB hh os (Γ.T i).m) fun F =>
  bnd (stL Γ i zs os eg F X S) fun L =>
  bnd (stO Γ i zs os eg X L) fun O =>
  fun gs => (fun σ => if h : σ < (Γ.T i).m then O ⟨σ, h⟩ else zs, gs)

/-- All gates: the constant `0`, the parameter `ε` (input `0`), the inputs `1, …, d`, the
constant `1`, the gate `ε/2`, and the gates of every player. -/
def genB (Γ : EFG) (pl : Bool) : Bld (ℕ × (Fin Γ.n → ℕ → ℕ)) :=
  bnd (emit (.const 0)) fun zs =>
  bnd (emit (.input 0)) fun eg =>
  bnd (mapB (fun p : ℕ => emit (.input p)) (List.range' 1 Γ.dim)) fun X =>
  bnd (emit (.const 1)) fun os =>
  bnd (mulc (1 / 2) eg) fun hh =>
  bnd (mapB (fun i : Fin Γ.n => player Γ pl i zs os eg hh X) (List.finRange Γ.n))
    fun O =>
  fun gs => ((zs, O), gs)

/-- The circuit of Lemma 5.4 with the utility branch `pl` (linearised if `true`): inputs `(ε, x)`
(`1 + d` of them), outputs the `d` coordinates of the clamped projected step of every player's
LP (4) at parameter `ε`. -/
def genW (Γ : EFG) (pl : Bool) : Circuit :=
  let r := genB Γ pl []
  { nIn := 1 + Γ.dim, gates := r.2,
    outs := (List.range Γ.dim).map (fun o => match decodeP Γ (1 + o) with
      | some i => r.1.2 i (o - Γ.off i)
      | none => r.1.1) }

/-- The circuit of Lemma 5.4: the linearised branch exactly when the polymatrix test passes. -/
def gen (Γ : EFG) : Circuit := genW Γ (polyTest Γ)

end ProperEqExtensive.L54G


