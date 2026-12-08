-- Prove2me | Definitions.hex_a8.hex_42.Def_WeldedTreeHard_Escape
-- name    : WeldedTreeHard_Escape
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:56:28.798475+00:00
-- url     : https://prove2.me/theorems/a842609d-31b5-585e-b2b5-5bd9e68b7578
-- title:
--   The fixed-seed escape model: κ, valid color sequences, µ_H, descriptions 𝒟, goodness, I_ϕ, |g_D⟩, Π^unif, query types, assignment groups, ξ, I_⊥ and ζ_b
-- statement:
--   For a weld record $\rho$, direction $\sigma$ and $T$:
--   - $\kappa_\beta$ ((62), extended by $1[v=\perp]$ off $V_{mid}$), valid color sequences, $H_h$, $\mu_H(\phi)=1[\phi(\epsilon)=r]\prod_{\tau\beta\in H}\kappa_\beta(\phi(\tau),\phi(\tau\beta))$ (63) and $\Pr_{\mu_H}$.
--   - Descriptions $D=(H,P,C^{out})\in\mathcal D$ (p. 32), $|D|=|P|+|C^{out}|+|H|$, $L^{out}$, $N(v)$, goodness $G_D$ (64), $\delta=256(T+1)^2/\sqrt N$.
--   - $j_\phi$, $\theta_{\tau\beta}(\phi)$, $I_\phi=(L_\phi,C_\phi)$ ((68)-(69)); $|g_D\rangle$, $p_D$, $\Pi^{unif}_j=\sum_{D\in\mathcal D,|D|\le j}|g_D\rangle\langle g_D|/p_D$.
--   - The primitives, query types (i)-(iv) and assignment groups $B_{V,a,j}$ (pp. 34-35), the sets $\mathcal Z$, extensions $D_z$, available sets $\mathcal Z_\phi$, $m_\phi$, the states $|\xi_y(\phi)\rangle$ (75), $I_\perp(V,a,I)$ (79), the coefficients $c'$ (89) and $\zeta_b$, $\zeta'_b$ (90).
--
--   **Formalization Note** Color sequences are lists ($\tau\beta=\tau$ ++ $[\beta]$); a map $\phi:H\to V_n\cup\{\perp\}$ ranges over `↥H → Option (Fin |V_n|)` and is used as a total function ($\perp$ off $H$). "$C^{out}$ forms a valid instance which can be created using $\widetilde{cpWT}$" is read as: the logical graph of $C^{out}\cup\{\rho\}$ is a forest. Databases from record sets are built by inserting the records one at a time (the records are exactly the given set when it is a partial injection).
-- source:
--   Miloschewsky and Podder, arXiv:2609.20651v1, Section 4.3, pp. 30-43

import Mathlib
import Definitions.hex_ae.hex_6b.Def_WeldedTreeHard_Fresh
import Definitions.hex_69.hex_48.Def_WeldedPath_Supplement_projGood

set_option autoImplicit false

/-!
# The fixed-seed escape model (Section 4.3)

Miloschewsky and Podder, *Hardness of Pathfinding in a Welded Tree*, arXiv:2609.20651v1,
pp. 30–43. Throughout, a weld record `ρ = (α, e, f)` and a direction `σ` (`true` for `→`) are fixed,
with root `r = r_{ρ,σ}` (`rootOf`), and `T` is the number of steps. `V_mid` and `κ_α` ((62), p. 30) are
the published `Vmid n l` and `kappa l G` at `l = n/2`.

Encodings:
* a color sequence `τ = (τ_1, …, τ_k)` is a list; `τβ` (concatenation of `β` with `τ`) is `τ ++ [β]`;
* a map `ϕ : H → V_n ∪ {⊥}` is an element of `PhiH H = ↥H → Option (Fin |V_n|)`; it is used through the
  total function `toTotal ϕ : List (Fin 3) → Option ℕ` (`⊥` is `none`, and sequences outside `H` are
  sent to `⊥`); `Pr_{ϕ ∼ µ_H}` is the sum over `PhiH H` weighted by `µ_H`;
* a location of `𝒫 = (([0, M] \ {r}) × {o}) ∪ (H × {i})` is `Sum.inl u` (the outside point `(u, o)`) or
  `Sum.inr τ` (the inside point `(τ, i)`); the injective map `P : 𝒫 ⇀ [0, M]` is its set of pairs.
-/

namespace WeldedTreeHard

open WeldedPath WeldedPath.Supplement QAlgorithms WeldedInstance

variable {n : ℕ}

/-! ### Assignment probabilities and color sequences -/

/-- The edge-assignment probability (62), p. 30, extended as on p. 31: for `u ∈ V_mid`,
`κ_β(u, v)` (published `kappa`) for a vertex `v` and `0` for `v = ⊥`; "after a path has left `V_mid`,
the distribution on those nodes is `κ_β(u, v) = 1[v = ⊥]`" (also for `u = ⊥`). -/
noncomputable def kap (l : ℕ) (G : WeldedInstance n) (β : Fin 3) (u v : Option ℕ) : ℝ :=
  match u with
  | some u =>
    if u ∈ Vmid n l then
      (match v with
        | some v => kappa l G β u v
        | none => 0)
    else if v = none then 1 else 0
  | none => if v = none then 1 else 0

/-- A valid color sequence for the weld color `α` (p. 30): the empty sequence `ϵ`, or
`(α_1, …, α_k)` with `α_1 ≠ α` and `α_i ≠ α_{i+1}`. -/
def IsValidSeq (α : Fin 3) (τ : List (Fin 3)) : Prop :=
  (∀ a, τ.head? = some a → a ≠ α) ∧ τ.IsChain (· ≠ ·)

/-- `H_h` (p. 30): the valid color sequences of length at most `h`. -/
def InHh (α : Fin 3) (h : ℕ) (τ : List (Fin 3)) : Prop := IsValidSeq α τ ∧ τ.length ≤ h

/-- A set `H` of valid color sequences containing `ϵ` and all prefixes of its sequences (p. 31: "We
assume that `H` must contain `ϵ` and all prefixes of its sequences"). -/
def IsColorTree (α : Fin 3) (H : Finset (List (Fin 3))) : Prop :=
  [] ∈ H ∧ (∀ τ ∈ H, ∀ i, τ.take i ∈ H) ∧ ∀ τ ∈ H, IsValidSeq α τ

/-- The maps `ϕ : H → V_n ∪ {⊥}`. -/
abbrev PhiH (n : ℕ) (H : Finset (List (Fin 3))) := ↥H → Option (Fin (numV n))

/-- A map `ϕ : H → V_n ∪ {⊥}` as a total function on color sequences (`⊥` outside `H`). -/
def toTotal {H : Finset (List (Fin 3))} (ϕ : PhiH n H) : List (Fin 3) → Option ℕ :=
  fun τ => if h : τ ∈ H then (ϕ ⟨τ, h⟩).map Fin.val else none

/-- `µ_H(ϕ) := 1[ϕ(ϵ) = r_{ρ,σ}] Π_{τβ ∈ H} κ_β(ϕ(τ), ϕ(τβ))` ((63), p. 31). -/
noncomputable def muH (l : ℕ) (G : WeldedInstance n) (ρ : Fin 3 × Edge × Edge) (σ : Bool)
    (H : Finset (List (Fin 3))) (ϕ : List (Fin 3) → Option ℕ) : ℝ :=
  (if ϕ [] = some (rootOf (n := n) ρ σ) then 1 else 0) *
    ∏ s ∈ H.filter (· ≠ []), kap l G (s.getLast?.getD 0) (ϕ s.dropLast) (ϕ s)

/-- `Pr_{ϕ ∼ µ_H}[E] = Σ_ϕ µ_H(ϕ) 1[E(ϕ)]` (p. 31). -/
noncomputable def probMu (l : ℕ) (G : WeldedInstance n) (ρ : Fin 3 × Edge × Edge) (σ : Bool)
    (H : Finset (List (Fin 3))) (E : (List (Fin 3) → Option ℕ) → Prop) : ℝ :=
  open Classical in
  ∑ ϕ : PhiH n H, muH l G ρ σ H (toTotal ϕ) * (if E (toTotal ϕ) then 1 else 0)

/-! ### Descriptions (p. 32) -/

/-- A location of `𝒫`: `Sum.inl u` is `(u, o)`, `Sum.inr τ` is `(τ, i)`. -/
abbrev PLoc := ℕ ⊕ List (Fin 3)

/-- A description `D = (H, P, C^out)` (p. 32): a set of color sequences, the pairs of the injective map
`P : 𝒫 ⇀ [0, M]`, and an edge database `C^out`. -/
structure Desc (l : ℕ) (G : WeldedInstance n) where
  /-- The color sequences `H`. -/
  H : Finset (List (Fin 3))
  /-- The pairs `(x, P(x))`, `x ∈ Dom(P)`. -/
  P : Finset (PLoc × ℕ)
  /-- The outside edge database `C^out`. -/
  Cout : EdgeDb l G

/-- `|D| = |P| + |C^out| + |H|` (p. 34). -/
def Desc.size {l : ℕ} {G : WeldedInstance n} (D : Desc l G) : ℕ :=
  D.P.card + edgeSize D.Cout + D.H.card

/-- `Dom(P)`. -/
def Desc.domP {l : ℕ} {G : WeldedInstance n} (D : Desc l G) : Finset PLoc := D.P.image Prod.fst

/-- `Im(P)`. -/
def Desc.imP {l : ℕ} {G : WeldedInstance n} (D : Desc l G) : Finset ℕ := D.P.image Prod.snd

/-- `x ∈ 𝒫` for the root `r` and the color sequences `H`. -/
def InLocs (n r : ℕ) (H : Finset (List (Fin 3))) : PLoc → Prop
  | Sum.inl u => u ≤ labelBound n ∧ u ≠ r
  | Sum.inr τ => τ ∈ H

/-- The records of `C^out ∪ {ρ}`. -/
noncomputable def Desc.outRecs {l : ℕ} {G : WeldedInstance n} (D : Desc l G)
    (ρ : Fin 3 × Edge × Edge) : Finset (Edge × Edge) :=
  insert (ρ.2.1, ρ.2.2) (recs D.Cout)

/-- `Dom(L^out)`, `L^out(u) = P(u, o)` on `[M]` (p. 32). -/
def Desc.domLout {l : ℕ} {G : WeldedInstance n} (D : Desc l G) : Finset ℕ :=
  D.P.biUnion fun p => match p.1 with
    | Sum.inl u => if u = 0 then ∅ else {u}
    | Sum.inr _ => ∅

/-- `Supp(L^out, C^out ∪ {ρ})` ((41) and (64), p. 32). -/
noncomputable def Desc.suppOut {l : ℕ} {G : WeldedInstance n} (D : Desc l G)
    (ρ : Fin 3 × Edge × Edge) : Finset ℕ :=
  suppOf l G D.domLout (D.outRecs ρ)

/-- `D ∈ 𝒟` (p. 32) for the weld record `ρ = (α, e, f)`, the direction `σ` and `T` steps:
1. `H` is a set of valid color sequences containing `ϵ` and all prefixes;
2. `P` is an injective map from `𝒫 = (([0, M] \ {r}) × {o}) ∪ (H × {i})` to `[0, M]` with `P(0, o) = 0`;
3. no record of `C^out` touches the root (`r ∉ E(θ)` for `θ ∈ C^out`), `C^out ∪ {ρ}` is an injective
   database, and `C^out ∪ {ρ}` is a valid instance of the kind `c̃pWT` creates: its logical graph is a
   forest;
4. `|P| + |C^out| + |H| ≤ T + 1`.

**Formalization Note.** "`C^out` forms a valid instance which can be created using `c̃pWT`" is read as
the forest property of Lemma 4.7, the only property of it the proofs use (proof of Lemma 4.17, p. 33). -/
def ValidDesc (l : ℕ) (G : WeldedInstance n) (ρ : Fin 3 × Edge × Edge) (σ : Bool) (T : ℕ)
    (D : Desc l G) : Prop :=
  IsColorTree ρ.1 D.H ∧
    (∀ p ∈ D.P, ∀ p' ∈ D.P, p.1 = p'.1 → p = p') ∧ (∀ p ∈ D.P, ∀ p' ∈ D.P, p.2 = p'.2 → p = p') ∧
    (∀ p ∈ D.P, p.2 ≤ labelBound n ∧ InLocs n (rootOf (n := n) ρ σ) D.H p.1) ∧
    (Sum.inl 0, 0) ∈ D.P ∧
    (∀ θ ∈ recs D.Cout, rootOf (n := n) ρ σ ≠ θ.1.tail ∧ rootOf (n := n) ρ σ ≠ θ.2.head n) ∧
    (∀ θ ∈ recs D.Cout, θ.1 ≠ ρ.2.1 ∧ θ.2 ≠ ρ.2.2) ∧
    (graphOf (logEdgesOf n (D.outRecs ρ))).IsAcyclic ∧
    D.size ≤ T + 1

/-! ### Goodness (64) -/

open Classical in
/-- The neighborhood `N(v) = {v} ∪ {u : {u, v} ∈ E_n}` (p. 32). -/
noncomputable def nbhd (G : WeldedInstance n) (v : ℕ) : Finset ℕ :=
  insert v ((G.edges.filter fun e => e.Incident n v).biUnion fun e => {e.tail, e.head n})

/-- `N(v)` for `v ∈ V_n ∪ {⊥}`, with `N(⊥) = ∅` (p. 32). -/
noncomputable def nbhdO (G : WeldedInstance n) : Option ℕ → Finset ℕ
  | some v => nbhd G v
  | none => ∅

/-- The goodness indicator `G_D(ϕ)` ((64), p. 32): `ϕ(H) ⊆ V_mid`, `N(ϕ(τ)) ∩ N(ϕ(ν)) = ∅` for
`τ ≠ ν`, `N(ϕ(τ)) ∩ Supp(L^out, C^out ∪ {ρ}) = ∅` for `τ ∈ H \ {ϵ}`, and `µ_H(ϕ) > 0`. -/
def Good (l : ℕ) (G : WeldedInstance n) (ρ : Fin 3 × Edge × Edge) (σ : Bool) (D : Desc l G)
    (ϕ : List (Fin 3) → Option ℕ) : Prop :=
  (∀ τ ∈ D.H, ∃ u, ϕ τ = some u ∧ u ∈ Vmid n l) ∧
    (∀ τ ∈ D.H, ∀ ν ∈ D.H, τ ≠ ν → Disjoint (nbhdO G (ϕ τ)) (nbhdO G (ϕ ν))) ∧
    (∀ τ ∈ D.H, τ ≠ [] → Disjoint (nbhdO G (ϕ τ)) (D.suppOut ρ)) ∧
    0 < muH l G ρ σ D.H ϕ

/-- `δ := 256 (T + 1)² / √N`, `N = 2^n` (Lemma 4.16, p. 32). -/
noncomputable def deltaT (n T : ℕ) : ℝ := 256 * ((T : ℝ) + 1) ^ 2 / Real.sqrt (2 ^ n)

/-! ### The represented database `I_ϕ` ((68)–(69), p. 33) -/

/-- `j_ϕ : 𝒫 ⇀ [0, M]`, `j_ϕ(u, o) = u`, `j_ϕ(τ, i) = ϕ(τ)` (p. 33). -/
def jphi (ϕ : List (Fin 3) → Option ℕ) : PLoc → Option ℕ
  | Sum.inl u => some u
  | Sum.inr τ => ϕ τ

/-- The label records `{(j_ϕ(x), P(x)) : x ∈ Dom(P), x ≠ (0, o)}` of `L_ϕ` ((68), p. 33; `L(0) = 0` is not a
record). -/
def Lpairs {l : ℕ} {G : WeldedInstance n} (D : Desc l G) (ϕ : List (Fin 3) → Option ℕ) :
    Finset (ℕ × ℕ) :=
  (D.P.filter fun p => p.1 ≠ Sum.inl 0).biUnion fun p =>
    match jphi ϕ p.1 with
    | some j => {(j, p.2)}
    | none => ∅

/-- `θ_{τβ}(ϕ)` (p. 33), for `u = ϕ(τ)`, `w = ϕ(τβ)`: `(e_β(u), e_β(w))` if `u = tail(e_β(u))`, and
`(e_β(w), e_β(u))` if `u = head(e_β(u))` (`none` if an edge is missing). -/
noncomputable def thetaRec (G : WeldedInstance n) (β : Fin 3) (u w : Option ℕ) :
    Option (Edge × Edge) :=
  match u, w with
  | some u, some w =>
    match G.eAlpha u β, G.eAlpha w β with
    | some e₁, some e₂ => some (if u = e₁.tail then (e₁, e₂) else (e₂, e₁))
    | _, _ => none
  | _, _ => none

/-- The edge records `C^out ∪ {ρ} ∪ {θ_{τβ}(ϕ) : τβ ∈ H}` of `C_ϕ` ((69), p. 33). -/
noncomputable def Cpairs {l : ℕ} {G : WeldedInstance n} (D : Desc l G) (ρ : Fin 3 × Edge × Edge)
    (ϕ : List (Fin 3) → Option ℕ) : Finset (Edge × Edge) :=
  D.outRecs ρ ∪ (D.H.filter (· ≠ [])).biUnion fun s =>
    (thetaRec G (s.getLast?.getD 0) (ϕ s.dropLast) (ϕ s)).toFinset

/-- A set of pairs is a partial injection: functional and injective. -/
def IsPartialInj {α β : Type*} (S : Finset (α × β)) : Prop :=
  (∀ p ∈ S, ∀ p' ∈ S, p.1 = p'.1 → p = p') ∧ (∀ p ∈ S, ∀ p' ∈ S, p.2 = p'.2 → p = p')

/-- The label database with the records `S` (numbers in `[M]`), obtained by adding them one at a time
with `L[x → y]`.

**Formalization Note.** For a partial injection `S ⊆ [M]²` this is the database whose records are
exactly `S` (the order of insertion does not matter); otherwise the value is not used. -/
noncomputable def labelDbOf (S : Finset (ℕ × ℕ)) : LabelDb n :=
  S.toList.foldl (fun L p => match toIdx n p.1, toIdx n p.2 with
    | some i, some j => L.addPair i j
    | _, _ => L) ⊥

/-- The edge database with the records `S` (each within one class `E_b`), obtained by adding them one
at a time with `C[e → f]`; as for `labelDbOf`, its records are `S` when `S` is a partial injection within
the classes. -/
noncomputable def edgeDbOf (l : ℕ) (G : WeldedInstance n) (S : Finset (Edge × Edge)) :
    EdgeDb l G :=
  fun b => S.toList.foldl (fun I p =>
    if h : p.1 ∈ G.classEdges l b.1 ∧ p.2 ∈ G.classEdges l b.1 then
      I.addPair (edgeIdx l G b ⟨p.1, h.1⟩) (edgeIdx l G b ⟨p.2, h.2⟩)
    else I) ⊥

/-- The represented database `I_ϕ = (L_ϕ, C_ϕ)` ((68)–(69), p. 33). -/
noncomputable def Iphi {l : ℕ} {G : WeldedInstance n} (D : Desc l G) (ρ : Fin 3 × Edge × Edge)
    (ϕ : List (Fin 3) → Option ℕ) : Db l G :=
  (labelDbOf (Lpairs D ϕ), edgeDbOf l G (Cpairs D ρ ϕ))

/-- The records `{(v, L(v)) : v ∈ Dom(L)}` of a label database, as numbers in `[M]`. -/
def labRecs (L : LabelDb n) : Finset (ℕ × ℕ) :=
  ((Finset.univ ×ˢ Finset.univ).filter fun ij : Fin (labelBound n) × Fin (labelBound n) =>
      L ij.1 = some ij.2).image fun ij => (ij.1.1 + 1, ij.2.1 + 1)

/-- The image `ϕ(H)`. -/
def imgH (H : Finset (List (Fin 3))) (ϕ : List (Fin 3) → Option ℕ) : Set ℕ :=
  {u | ∃ τ ∈ H, ϕ τ = some u}

/-- The logical edges `{{ϕ(τ), ϕ(τβ)} : τβ ∈ H}` of the tree described by `H` (Lemma 4.17, p. 33). -/
def treeEdgesH (H : Finset (List (Fin 3))) (ϕ : List (Fin 3) → Option ℕ) : Set (Sym2 ℕ) :=
  {s | ∃ t ∈ H, t ≠ [] ∧ ∃ u w, ϕ t.dropLast = some u ∧ ϕ t = some w ∧ s = s(u, w)}

/-! ### Canonical good vectors and the uniform projector (p. 34) -/

open Classical in
/-- `|g_D⟩ := Σ_{ϕ : G_D(ϕ) = 1} √µ_H(ϕ) |L_ϕ, C_ϕ⟩_{LC}` (p. 34). -/
noncomputable def gVec (l : ℕ) (G : WeldedInstance n) (ρ : Fin 3 × Edge × Edge) (σ : Bool)
    (D : Desc l G) : Hil (Db l G) :=
  ∑ ϕ : PhiH n D.H, if Good l G ρ σ D (toTotal ϕ) then
    ((Real.sqrt (muH l G ρ σ D.H (toTotal ϕ)) : ℝ) : ℂ) • WeldedPath.ket (Iphi D ρ (toTotal ϕ))
    else 0

/-- `p_D := Σ_ϕ µ_H(ϕ) G_D(ϕ)` (p. 34). -/
noncomputable def pDesc (l : ℕ) (G : WeldedInstance n) (ρ : Fin 3 × Edge × Edge) (σ : Bool)
    (D : Desc l G) : ℝ :=
  probMu l G ρ σ D.H (Good l G ρ σ D)

/-- The uniform projector `Π^{unif}_j := Σ_{D ∈ 𝒟 : |D| ≤ j} |g_D⟩⟨g_D| / p_D` (p. 34), on the database
register.

**Formalization Note.** The descriptions with `|D| ≤ j` form a finite set (`|H| ≤ j` bounds the
sequence lengths, `|P| ≤ j` with values in `[0, M]`, and the edge databases are finitely many), so the
`finsum` is the finite sum of the source. -/
noncomputable def projUnif (l : ℕ) (G : WeldedInstance n) (ρ : Fin 3 × Edge × Edge) (σ : Bool)
    (T j : ℕ) : Hil (Db l G) →L[ℂ] Hil (Db l G) :=
  ∑ᶠ D ∈ {D : Desc l G | ValidDesc l G ρ σ T D ∧ D.size ≤ j},
    (((pDesc l G ρ σ D)⁻¹ : ℝ) : ℂ) • ketBra (gVec l G ρ σ D) (gVec l G ρ σ D)

/-- `Π^{unif}_j` tensored with the identity on the algorithm registers `X ⊗ Y ⊗ W`. -/
noncomputable def projUnifA (l : ℕ) (G : WeldedInstance n) (ρ : Fin 3 × Edge × Edge) (σ : Bool)
    (W : Type*) [Fintype W] [DecidableEq W] (T j : ℕ) :
    Hil ((QReg n × W) × Db l G) →L[ℂ] Hil ((QReg n × W) × Db l G) :=
  liftLast (projUnif l G ρ σ T j)

/-! ### Primitives, query types and assignment groups (pp. 34–36) -/

/-- The compression primitives `pC^{inv}_lab`, `pC^{for}_lab`, `p̃C_edg`. -/
inductive Prim
  | invLab
  | forLab
  | edge
  deriving DecidableEq

/-- The operator of a compression primitive, on `X ⊗ Y ⊗ I`. -/
noncomputable def primOp (l : ℕ) (G : WeldedInstance n) :
    Prim → (Hil (QReg n × Db l G) →L[ℂ] Hil (QReg n × Db l G))
  | .invLab => pCinvLab l G
  | .forLab => pCforLab l G
  | .edge => pCedgFresh l G

/-- The operator of a compression primitive on `X ⊗ Y ⊗ W ⊗ I` (identity on the workspace). -/
noncomputable def primOpA (l : ℕ) (G : WeldedInstance n) (W : Type*) [Fintype W] [DecidableEq W]
    (V : Prim) : Hil ((QReg n × W) × Db l G) →L[ℂ] Hil ((QReg n × W) × Db l G) :=
  liftOracle (primOp l G V)

/-- A primitive step of the decomposition (p. 25): an algorithm unitary `A_i`, the XOR operator `P`, or
one of the compression operators `pC^{inv}_lab`, `pC^{for}_lab`, `p̃C_edg` (each with the identity on the
other registers). -/
def IsStepPrim (l : ℕ) (G : WeldedInstance n) (W : Type*) [Fintype W] [DecidableEq W]
    (V : Hil ((QReg n × W) × Db l G) →L[ℂ] Hil ((QReg n × W) × Db l G)) : Prop :=
  (∃ U ∈ Matrix.unitaryGroup (QReg n × W) ℂ, V = liftAlgU U) ∨ V = liftOracle (xorP l G) ∨
    ∃ P : Prim, V = primOpA l G W P

/-- An assignment value `z`: a location (type (i)), a label (type (ii)), an edge (types (iii), (iv)), or
the single extension `1` of a type (iv) group. -/
inductive AVal
  | loc (x : PLoc)
  | lab (z : ℕ)
  | edge (z : Edge)
  | one
  deriving DecidableEq

/-- An assignment group (p. 34) given by its base `D_⊥` and type: (i) inverse labels; (ii) forward
labels, with the queried location `w`; (iii) outside edges; (iv) inside edges, with the source
location `τ ∈ H`. -/
inductive AGroup (l : ℕ) (G : WeldedInstance n)
  | inv (D : Desc l G)
  | forw (D : Desc l G) (w : PLoc)
  | outE (D : Desc l G)
  | inE (D : Desc l G) (τ : List (Fin 3))

/-- The base `D_⊥` of a group. -/
def AGroup.base {l : ℕ} {G : WeldedInstance n} : AGroup l G → Desc l G
  | .inv D => D
  | .forw D _ => D
  | .outE D => D
  | .inE D _ => D

/-- The compression operator `V` fixed by the type of a group. -/
def AGroup.prim {l : ℕ} {G : WeldedInstance n} : AGroup l G → Prim
  | .inv _ => .invLab
  | .forw _ _ => .forLab
  | .outE _ => .edge
  | .inE _ _ => .edge

/-- The queried label `l` of an algorithm basis state `a` (the number its `(2n+1)`-bit string encodes). -/
def qLab {W : Type*} (a : QReg n × W) : ℕ := bitsToNat a.1.1.1

/-- The queried color `β` of an algorithm basis state `a`. -/
def qCol {W : Type*} (a : QReg n × W) : Fin 3 := a.1.1.2

/-- The outside points `u` with `P(u, o) = x`. -/
def Desc.outPre {l : ℕ} {G : WeldedInstance n} (D : Desc l G) (x : ℕ) : Finset ℕ :=
  D.P.biUnion fun p => if p.2 = x then (match p.1 with
    | Sum.inl u => {u}
    | Sum.inr _ => ∅) else ∅

/-- The outside point `u` with `P(u, o) = x` (unique when `P` is injective), if any. -/
noncomputable def Desc.outSrc {l : ℕ} {G : WeldedInstance n} (D : Desc l G) (x : ℕ) : Option ℕ :=
  (D.outPre x).toList.head?

/-- The structural source `v` of an edge query of a group: `u` with `l = P(u, o)` for type (iii),
`ϕ(τ)` for type (iv). -/
noncomputable def AGroup.src {l : ℕ} {G : WeldedInstance n} {W : Type*} (a : QReg n × W)
    (ϕ : List (Fin 3) → Option ℕ) : AGroup l G → Option ℕ
  | .outE D => D.outSrc (qLab a)
  | .inE _ τ => ϕ τ
  | _ => none

/-- The endpoints of the root edges `F_H = {e_γ(r) : γ ∈ H, |γ| = 1}` (p. 35). -/
noncomputable def rootEdgeEnds (G : WeldedInstance n) (r : ℕ) (H : Finset (List (Fin 3))) :
    Finset ℕ :=
  (H.filter fun s => s.length = 1).biUnion fun s =>
    match G.eAlpha r (s.headD 0) with
    | some e => {e.tail, e.head n}
    | none => ∅

/-- The image `Im(L)` as a set of numbers in `[M]`. -/
def imL (L : LabelDb n) : Finset ℕ :=
  (Finset.univ.filter fun j : Fin (labelBound n) => (L.symm j).isSome).image fun j => j.1 + 1

/-- The conditions for `b` to be an assignment group in `B_{V,a,j}` (pp. 34–35), for the query
`(l, β)` of `a`: the base `D_⊥ ∈ 𝒟` has `|D_⊥| ≤ j`, `V` is the operator of the type, and
* (i) `V = pC^{inv}_lab`, `l ≠ 0` and `l ∈ [M] \ Im(P)`;
* (ii) `V = pC^{for}_lab`, `w ∈ 𝒫 \ Dom(P)` and, for every good map `ϕ`, with `v = L_ϕ^{-1}(l)`,
  `v' = sF(l, β, L_ϕ, C_ϕ) = j_ϕ(w)` and `v' ∉ Dom(L_ϕ) ∪ {0, ⊥, v}`;
* (iii) `V = p̃C_edg`, `l = P(u, o)` for some `u ≠ r_{ρ,σ}` with `l ≠ 0`, `h = e_β(u) ≠ ⊥`,
  `b = b_edg(h) ∈ B_edg`, and the queried assignment is absent from `(C^out ∪ {ρ})_b`;
* (iv) `V = p̃C_edg`, `l = P(τ, i)` for a location `τ ∈ H`, `τβ ∉ H`, `β ≠ α` if `τ = ϵ` and `β ≠ γ` if
  `τ = νγ`, and at each good base map `h = e_β(ϕ(τ)) ≠ ⊥` with `b_edg(h) ∈ B_edg`. -/
def IsGroup (l : ℕ) (G : WeldedInstance n) (ρ : Fin 3 × Edge × Edge) (σ : Bool) (T : ℕ)
    {W : Type*} (V : Prim) (a : QReg n × W) (j : ℕ) (g : AGroup l G) : Prop :=
  ValidDesc l G ρ σ T g.base ∧ g.base.size ≤ j ∧ g.prim = V ∧
  match g with
  | .inv D => qLab a ≠ 0 ∧ qLab a ≤ labelBound n ∧ qLab a ∉ D.imP
  | .forw D w =>
      InLocs n (rootOf (n := n) ρ σ) D.H w ∧ w ∉ D.domP ∧
      ∀ ϕ, Good l G ρ σ D ϕ →
        let I := Iphi D ρ ϕ
        let v' := sF l G (qLab a) (qCol a) I.1 I.2
        v' = jphi ϕ w ∧ v' ≠ none ∧ v' ≠ invL I.1 (qLab a) ∧
          ∀ u, v' = some u → u ∉ domL I.1 ∧ u ≠ 0
  | .outE D =>
      ∃ u, u ≠ rootOf (n := n) ρ σ ∧ (Sum.inl u, qLab a) ∈ D.P ∧ qLab a ≠ 0 ∧
        ∃ b h isTail, permData l G u (qCol a) = some ⟨b, h, isTail⟩ ∧
          ∀ θ ∈ D.outRecs ρ, (if isTail then θ.1 ≠ h.1 else θ.2 ≠ h.1)
  | .inE D τ =>
      τ ∈ D.H ∧ (Sum.inr τ, qLab a) ∈ D.P ∧ τ ++ [qCol a] ∉ D.H ∧
        (τ = [] → qCol a ≠ ρ.1) ∧ (∀ γ, τ.getLast? = some γ → qCol a ≠ γ) ∧
        ∀ ϕ, Good l G ρ σ D ϕ → ∃ v, ϕ τ = some v ∧ permData l G v (qCol a) ≠ none

/-- The assignment set `𝒵` of a group (pp. 35–36): (i) `𝒫 \ Dom(P)`; (ii) `[M] \ Im(P)`; (iii) (71), the
edges `z ∈ A^ς_{h,b,I^out}` (fresh for `I^out = (L^out, C^out ∪ {ρ})`) whose `head(z)` (ς = →) or `tail(z)`
(ς = ←) avoids the root edges `F_H`; (iv) the single extension `1`. -/
noncomputable def AGroup.Zset (l : ℕ) (G : WeldedInstance n) (ρ : Fin 3 × Edge × Edge) (σ : Bool)
    {W : Type*} (a : QReg n × W) : AGroup l G → Finset AVal
  | .inv D =>
      ((Finset.range (labelBound n + 1)).filter fun u =>
          u ≠ rootOf (n := n) ρ σ ∧ Sum.inl u ∉ D.domP).image (fun u => AVal.loc (Sum.inl u)) ∪
        (D.H.filter fun τ => Sum.inr τ ∉ D.domP).image (fun τ => AVal.loc (Sum.inr τ))
  | .forw D _ =>
      ((Finset.Icc 1 (labelBound n)).filter fun z => z ∉ D.imP).image AVal.lab
  | .outE D =>
      match D.outSrc (qLab a) with
      | some u =>
        match permData l G u (qCol a) with
        | some ⟨b, _, isTail⟩ =>
          ((G.classEdges l b.1).filter fun z =>
              (∀ θ ∈ D.outRecs ρ, θ.1 ≠ z ∧ θ.2 ≠ z) ∧
              (if isTail then z.head n else z.tail) ∉ D.suppOut ρ ∧
              (if isTail then z.head n else z.tail) ∉
                rootEdgeEnds G (rootOf (n := n) ρ σ) D.H).image AVal.edge
        | none => ∅
      | none => ∅
  | .inE _ _ => {AVal.one}

/-- The extension `D_z` of a group by the assignment `z` (pp. 35–36): (i) `(H, P[z → l], C^out)`;
(ii) `(H, P[w → z], C^out)`; (iii) `(H, P, C^out[h → z])` (ς = →) or `(H, P, C^out[z → h])` (ς = ←);
(iv) `D_1 = (H ∪ {τβ}, P, C^out)`. (Values on assignments outside `𝒵` are not used.) -/
noncomputable def AGroup.ext (l : ℕ) (G : WeldedInstance n) {W : Type*} (a : QReg n × W) :
    AGroup l G → AVal → Desc l G
  | .inv D, .loc x => { D with P := insert (x, qLab a) D.P }
  | .forw D w, .lab z => { D with P := insert (w, z) D.P }
  | .outE D, .edge z =>
      match D.outSrc (qLab a) with
      | some u =>
        match permData l G u (qCol a) with
        | some ⟨b, h, isTail⟩ =>
          if hz : z ∈ G.classEdges l b.1 then
            { D with Cout := if isTail then addRec D.Cout b h ⟨z, hz⟩ else addRec D.Cout b ⟨z, hz⟩ h }
          else D
        | none => D
      | none => D
  | .inE D τ, .one => { D with H := insert (τ ++ [qCol a]) D.H }
  | g, _ => g.base

/-- `L[x → y]` for numbers `x, y ∈ [M]`. -/
def addLab (L : LabelDb n) (x y : ℕ) : LabelDb n :=
  match toIdx n x, toIdx n y with
  | some i, some j => L.addPair i j
  | _, _ => L

/-- The available assignments `𝒵_ϕ` in the represented database (75), p. 36: (i)
`𝒵 \ {(ϕ(ν), o) : ν ∈ H \ {ϵ}}`; (ii) `[M] \ Im(L_ϕ)`; (iii), (iv) `A^ς_{h,b,I_ϕ}`. -/
noncomputable def AGroup.Zphi (l : ℕ) (G : WeldedInstance n) (ρ : Fin 3 × Edge × Edge) (σ : Bool)
    {W : Type*} (a : QReg n × W) (g : AGroup l G) (ϕ : List (Fin 3) → Option ℕ) : Finset AVal :=
  match g with
  | .inv D => g.Zset l G ρ σ a \ (D.H.filter (· ≠ [])).biUnion fun ν =>
      match ϕ ν with
      | some u => {AVal.loc (Sum.inl u)}
      | none => ∅
  | .forw D _ =>
      ((Finset.Icc 1 (labelBound n)).filter fun z => z ∉ imL (Iphi D ρ ϕ).1).image AVal.lab
  | .outE D | .inE D _ =>
      match g.src a ϕ with
      | some v =>
        match permData l G v (qCol a) with
        | some ⟨b, _, isTail⟩ => (avail (Iphi D ρ ϕ) b isTail).image fun z => AVal.edge z.1
        | none => ∅
      | none => ∅

/-- `m_ϕ := |𝒵_ϕ|` (p. 36). -/
noncomputable def AGroup.mphi (l : ℕ) (G : WeldedInstance n) (ρ : Fin 3 × Edge × Edge) (σ : Bool)
    {W : Type*} (a : QReg n × W) (g : AGroup l G) (ϕ : List (Fin 3) → Option ℕ) : ℕ :=
  (g.Zphi l G ρ σ a ϕ).card

/-- The database states (75), p. 36: `|ξ_⊥(ϕ)⟩ = |a, L_ϕ, C_ϕ⟩` (`y = none`) and, for `z ∈ 𝒵_ϕ`,
(i) `|a, L_ϕ[j_ϕ(z) → l], C_ϕ⟩`; (ii) `|a, L_ϕ[j_ϕ(w) → z], C_ϕ⟩`; (iii), (iv) `|a, L_ϕ, C_ϕ[h → z]⟩`
(ς = →) or `|a, L_ϕ, C_ϕ[z → h]⟩` (ς = ←). (Values on assignments outside `𝒵_ϕ` are not used.) -/
noncomputable def AGroup.xi (l : ℕ) (G : WeldedInstance n) (ρ : Fin 3 × Edge × Edge)
    {W : Type*} [DecidableEq W] (a : QReg n × W) (g : AGroup l G) (ϕ : List (Fin 3) → Option ℕ) :
    Option AVal → Hil ((QReg n × W) × Db l G) :=
  let I := Iphi g.base ρ ϕ
  fun y => match g, y with
  | _, none => WeldedPath.ket (a, I)
  | .inv _, some (.loc x) =>
      match jphi ϕ x with
      | some j => WeldedPath.ket (a, (addLab I.1 j (qLab a), I.2))
      | none => WeldedPath.ket (a, I)
  | .forw _ w, some (.lab z) =>
      match jphi ϕ w with
      | some j => WeldedPath.ket (a, (addLab I.1 j z, I.2))
      | none => WeldedPath.ket (a, I)
  | .outE _, some (.edge z) | .inE _ _, some (.edge z) =>
      match g.src a ϕ with
      | some v =>
        match permData l G v (qCol a) with
        | some ⟨b, h, isTail⟩ =>
          if hz : z ∈ G.classEdges l b.1 then
            WeldedPath.ket (a, (I.1, if isTail then addRec I.2 b h ⟨z, hz⟩ else addRec I.2 b ⟨z, hz⟩ h))
          else WeldedPath.ket (a, I)
        | none => WeldedPath.ket (a, I)
      | none => WeldedPath.ket (a, I)
  | _, _ => WeldedPath.ket (a, I)

/-- `I[x ↛]`: the database `I` with the record at `x` removed. -/
noncomputable def eraseDom {s : ℕ} (I : InjDb s) (x : Fin s) : InjDb s :=
  open Classical in (PEquiv.ofSet {u : Fin s | u ≠ x}).trans I

/-- The database `I` with the record whose image is `y` removed. -/
noncomputable def eraseIm {s : ℕ} (I : InjDb s) (y : Fin s) : InjDb s :=
  open Classical in I.trans (PEquiv.ofSet {v : Fin s | v ≠ y})

/-- The base database `I_⊥(V, a, I)` ((79), p. 36): the queried assignment removed: for
`V = pC^{inv}_lab` with `l ≠ 0`, `(L \ {(z, l)}, C)`; for `V = pC^{for}_lab` with `v' = sF(l, β, L, C) ∉ {⊥, 0, v}`
(`v = L^{-1}(l)`), `(L \ {(v', z)}, C)`; for `V = p̃C_edg`, with `v = L^{-1}(l)`, `h = e_β(v)`,
`b = b_edg(h) ∈ B_edg`, `(L, C \ {(h, z)})` (ς = →) or `(L, C \ {(z, h)})` (ς = ←); otherwise `I`. -/
noncomputable def botDb (l : ℕ) (G : WeldedInstance n) {W : Type*} (V : Prim) (a : QReg n × W)
    (I : Db l G) : Db l G :=
  match V with
  | .invLab =>
      match toIdx n (qLab a) with
      | some y => (eraseIm I.1 y, I.2)
      | none => I
  | .forLab =>
      match sF l G (qLab a) (qCol a) I.1 I.2 with
      | some v' =>
        if v' ≠ 0 ∧ some v' ≠ invL I.1 (qLab a) then
          (match toIdx n v' with
            | some i => (eraseDom I.1 i, I.2)
            | none => I)
        else I
      | none => I
  | .edge =>
      if qLab a = 0 then I
      else
        match invL I.1 (qLab a) with
        | some v =>
          match permData l G v (qCol a) with
          | some ⟨b, h, isTail⟩ =>
            (I.1, Function.update I.2 b
              (if isTail then eraseDom (I.2 b) (edgeIdx l G b h)
                else eraseIm (I.2 b) (edgeIdx l G b h)))
          | none => I
        | none => I

/-! ### The compared vectors (88)–(90), p. 38 -/

/-- `c'_⊥ := |𝒵|^{-1/2} Σ_{z ∈ 𝒵} c_z` ((89), p. 38). -/
noncomputable def cPrimeBot (Z : Finset AVal) (c : AVal → ℂ) : ℂ :=
  ((Real.sqrt (Z.card : ℝ))⁻¹ : ℂ) * ∑ z ∈ Z, c z

/-- `c'_z := c_z + (c_⊥ − c'_⊥) / |𝒵|^{1/2}` ((89), p. 38). -/
noncomputable def cPrime (Z : Finset AVal) (c₀ : ℂ) (c : AVal → ℂ) (z : AVal) : ℂ :=
  c z + (c₀ - cPrimeBot Z c) / (Real.sqrt (Z.card : ℝ) : ℂ)

/-- `ζ_b := |a⟩_A (c_⊥ |g_{D_⊥}⟩ + Σ_{z ∈ 𝒵} c_z |g_{D_z}⟩)` ((90), p. 38; for type (iv), `𝒵 = {1}` and
`D_1` is the extension). -/
noncomputable def zeta (l : ℕ) (G : WeldedInstance n) (ρ : Fin 3 × Edge × Edge) (σ : Bool)
    {W : Type*} [DecidableEq W] (a : QReg n × W) (g : AGroup l G) (c₀ : ℂ) (c : AVal → ℂ) :
    Hil ((QReg n × W) × Db l G) :=
  ketTensor (WeldedPath.ket a)
    (c₀ • gVec l G ρ σ g.base + ∑ z ∈ g.Zset l G ρ σ a, c z • gVec l G ρ σ (g.ext l G a z))

/-- `ζ'_b := |a⟩_A (c'_⊥ |g_{D_⊥}⟩ + Σ_{z ∈ 𝒵} c'_z |g_{D_z}⟩)` ((89)–(90), p. 38). For type (iv) (`𝒵 = {1}`)
this is `c'_⊥ = c_1`, `c'_1 = c_⊥` (Lemma 4.23, p. 40). -/
noncomputable def zetaP (l : ℕ) (G : WeldedInstance n) (ρ : Fin 3 × Edge × Edge) (σ : Bool)
    {W : Type*} [DecidableEq W] (a : QReg n × W) (g : AGroup l G) (c₀ : ℂ) (c : AVal → ℂ) :
    Hil ((QReg n × W) × Db l G) :=
  ketTensor (WeldedPath.ket a)
    (cPrimeBot (g.Zset l G ρ σ a) c • gVec l G ρ σ g.base +
      ∑ z ∈ g.Zset l G ρ σ a, cPrime (g.Zset l G ρ σ a) c₀ c z • gVec l G ρ σ (g.ext l G a z))

/-- The kind of a group: (i), (ii) or (iii) (`true`), or (iv) (`false`). -/
def AGroup.IsTypeI_III {l : ℕ} {G : WeldedInstance n} : AGroup l G → Prop
  | .inE _ _ => False
  | _ => True

end WeldedTreeHard


