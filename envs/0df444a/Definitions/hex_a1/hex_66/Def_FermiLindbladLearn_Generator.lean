-- Prove2me | Definitions.hex_a1.hex_66.Def_FermiLindbladLearn_Generator
-- name    : FermiLindbladLearn_Generator
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:37:23.66401+00:00
-- url     : https://prove2.me/theorems/a166a747-7f09-589b-b3d1-55498a17c5d8
-- title:
--   The cone $\mathbb L_k$ (Definition 3.1), canonical coefficients $(h,G)$, $\|\cdot\|_{\mathrm{loc},1}$, $\deg$, internal markers $b_i$, $s_{ij}$, $\Lambda^{R|i}$, $d_{q,t}$
-- statement:
--   Local parity-covariant GKSL terms and the cone $\mathbb L_k$. A decomposition assigns to every mode set $e$ the data of one local term $\mathcal L_e$ of (13): real Hamiltonian coefficients $h_A$ on the nonempty even labels $A\subseteq\mathcal M(e)$ (so $H_e=\sum h_A\Gamma_A$ is even, Hermitian, traceless and supported on $e$) and Kossakowski blocks $K^{(e,p)}$ on $\mathcal I_{e,p}$ (11). $\mathcal L\in\mathbb L_k$ iff it is the sum of the terms of a decomposition whose terms with $|e|>k$ vanish and whose blocks are PSD (a witness). The module defines the twisted terms $\mathcal K^{\langle q\rangle}$ (52), the weighted strength bound $\alpha(\{\mathcal L_e\})\le\bar\alpha$ (21), the index sets of (14), (15), (18), the canonical coefficients $h_A=\tfrac i2(\chi_{A,\emptyset}-\chi_{\emptyset,A})$, $G_{A,B}=\chi_{A,B}$ (19)–(20), entrywise closeness, the model class $\mathcal L_{H,G}$, the local coefficient one-norm and degree (77), the approximate-degree condition (78), termwise separation, $\mathcal K_i^{\langle q\rangle}$, the marker scalar $b_i$ (54), $O_{ij}$, $s_{ij}$ (55), the internal dressing $J_i$, $\Lambda^{R|i}_{C,D}$ (60), the curves (66)–(67), the indicator $1\{\pi(C)=\pi(D)=1\}\delta_{C,D}$, the prediction error bound $d_{q,t}\le x$ (89), reduced states on $U$, and the canonical restriction $\mathcal L^{\mathrm{can}}_B$ (92).
--
--   **Formalization Note** $b_i$ is computed with the normalized trace of the full $m$-mode algebra; for an operator supported on $Y_i$ it equals $2^{-|Y_i|}\mathrm{tr}_{Y_i}$. A decomposition is indexed by all mode sets (one term per region), as in (12).
-- source:
--   Möbus, Stilck França, Rouzé, Learning Local Fermionic Lindbladians under Parity Superselection, arXiv:2610.00448v1, Definition 3.1 and eqs. (11)–(15), (18)–(21), pp. 6–7; eqs. (52), (54)–(55), (60), (66)–(67), pp. 16–19; eqs. (77)–(78), p. 25; eq. (89), p. 30; eq. (92), p. 31

import Mathlib
import Definitions.hex_c0.hex_20.Def_FermiLindbladLearn_Basic

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder Classical

/-!
# The local parity-covariant GKSL cone `L_k`, canonical coefficients and internal markers

Möbus, Stilck França, Rouzé, arXiv:2610.00448v1: Definition 3.1 and eqs. (11)–(15), (18)–(21)
(pp. 6–7); the twisted local terms (52) and internal markers (54)–(55), (60) (pp. 16–18); the
local coefficient norm and degree (77)–(78) (p. 25); the model class `L_{H,G}` (pp. 6–7) and
the canonical restriction (92) (p. 31); the prediction error (89) (p. 30).

A witness decomposition assigns to every mode set `e` the data of one local term `L_e`
(eq. (13)): real Hamiltonian coefficients `h_A` on the nonempty even labels `A ⊆ ℳ(e)` (so `H_e`
is automatically even, Hermitian, traceless and supported on `e`) and the two Kossakowski blocks
`K^{(e,p)}` indexed by `𝓘_{e,p}`; entries outside these index sets are ignored.
-/

noncomputable section

namespace FermiLindbladLearn

open LindbladTolerant.Testing

variable {m : ℕ}

/-- `𝓘_{e,p} = {A ⊆ ℳ(e) : A ≠ ∅, π(A) = p}`, eq. (11). -/
def Iep (e : Finset (Fin m)) (p : ℕ) : Finset (Lab m) :=
  (Mset e).powerset.filter (fun A => A ≠ ∅ ∧ par A = p)

/-- The data of one local term: Hamiltonian coefficients and two Kossakowski blocks. Only the
values on `𝓘_{e,0}` (Hamiltonian) and on `𝓘_{e,p} × 𝓘_{e,p}` (block `p`) are used. -/
structure TermData (m : ℕ) where
  /-- real Hamiltonian coefficients `h_A` -/
  h : Lab m → ℝ
  /-- Kossakowski blocks `K^{(p)}_{A,B}`, `p ∈ {0, 1}` -/
  K : Fin 2 → Lab m → Lab m → ℂ

/-- The local Hamiltonian `H_e = Σ_{A ∈ 𝓘_{e,0}} h_A Γ_A`. -/
def termHam (e : Finset (Fin m)) (τ : TermData m) : MOp m :=
  ∑ A ∈ Iep e 0, ((τ.h A : ℝ) : ℂ) • Gam m A

/-- The Hamiltonian superoperator `−i[H, ·]`. -/
def hamSuper (H : MOp m) : SOp m := (-Complex.I) • (lr H 1 - lr 1 H)

/-- The normalized dissipator basis map `ρ ↦ Γ_A ρ Γ_B − ½{Γ_B Γ_A, ρ}` (eq. (13)). -/
def dissBasis (A B : Lab m) : SOp m :=
  lr (Gam m A) (Gam m B) - (1 / 2 : ℂ) • (lr (Gam m B * Gam m A) 1 + lr 1 (Gam m B * Gam m A))

/-- The remote-parity twisted local term `K^{⟨q⟩}(X) = −i[H, X] +
Σ_p Σ_{A,B ∈ 𝓘_p} K^{(p)}_{A,B}((−1)^{pq} Γ_A X Γ_B − ½{Γ_B Γ_A, X})`, eq. (52); `q = 0` is the
local term `L_e` of eq. (13). -/
def termTwist (e : Finset (Fin m)) (τ : TermData m) (q : ℕ) : SOp m :=
  hamSuper (termHam e τ) +
    ∑ p : Fin 2, ∑ A ∈ Iep e p.val, ∑ B ∈ Iep e p.val,
      τ.K p A B • (((-1 : ℂ) ^ (p.val * q)) • lr (Gam m A) (Gam m B) -
        (1 / 2 : ℂ) • (lr (Gam m B * Gam m A) 1 + lr 1 (Gam m B * Gam m A)))

/-- The local term `L_e` of eq. (13). -/
def termSuper (e : Finset (Fin m)) (τ : TermData m) : SOp m := termTwist e τ 0

/-- Each Kossakowski block `K^{(e,p)}`, restricted to `𝓘_{e,p}`, is positive semidefinite. -/
def TermPSD (e : Finset (Fin m)) (τ : TermData m) : Prop :=
  ∀ p : Fin 2, (Matrix.of fun (A B : Iep e p.val) => τ.K p A.1 B.1).PosSemidef

/-- A decomposition `{L_e}`: the data of the local term on every mode set `e`. -/
abbrev Decomp (m : ℕ) : Type := Finset (Fin m) → TermData m

/-- The local term `L_e` of a decomposition. -/
def Decomp.term (D : Decomp m) (e : Finset (Fin m)) : SOp m := termSuper e (D e)

/-- The generator `L = Σ_e L_e` of a decomposition, eq. (12). -/
def gen (D : Decomp m) : SOp m := ∑ e, D.term e

/-- `D` is a witness for membership in `L_k` (Definition 3.1): every term with `|e| > k` vanishes
and every Kossakowski block is positive semidefinite. -/
def IsWitness (k : ℕ) (D : Decomp m) : Prop :=
  (∀ e : Finset (Fin m), k < e.card → D.term e = 0) ∧ ∀ e, TermPSD e (D e)

/-- `L ∈ L_k`: `L` admits a local PSD decomposition (Definition 3.1). -/
def InLk (k : ℕ) (L : SOp m) : Prop := ∃ D : Decomp m, IsWitness k D ∧ gen D = L

/-- The weighted interaction strength bound `α({L_e}) = max_u Σ_{e ∋ u} ‖L_e†‖_{2→2} ≤ ᾱ`,
eq. (21). -/
def StrengthLE (D : Decomp m) (abar : ℝ) : Prop :=
  ∀ u : Fin m, ∑ e ∈ Finset.univ.filter (fun e : Finset (Fin m) => u ∈ e),
    norm22 (adjHS (D.term e)) ≤ abar

/-! ## Coefficient index sets and canonical coefficients -/

/-- Hamiltonian indices: nonempty even `A` with `|supp_f A| ≤ k` (eq. (14)). -/
def hIdx (m k : ℕ) : Finset (Lab m) :=
  Finset.univ.filter (fun A : Lab m => A ≠ ∅ ∧ par A = 0 ∧ (suppF A).card ≤ k)

/-- Kossakowski indices: nonempty parity-compatible `(A, B)` with `|supp_f(A,B)| ≤ k` (eq. (15)). -/
def GIdx (m k : ℕ) : Finset (Lab m × Lab m) :=
  Finset.univ.filter (fun p : Lab m × Lab m =>
    p.1 ≠ ∅ ∧ p.2 ≠ ∅ ∧ par p.1 = par p.2 ∧ (suppF2 p.1 p.2).card ≤ k)

/-- `𝓘^χ_k = {(A, B) : π(A) = π(B), 1 ≤ |supp_f(A,B)| ≤ k}`, eq. (18). -/
def chiIdx (m k : ℕ) : Finset (Lab m × Lab m) :=
  Finset.univ.filter (fun p : Lab m × Lab m =>
    par p.1 = par p.2 ∧ 1 ≤ (suppF2 p.1 p.2).card ∧ (suppF2 p.1 p.2).card ≤ k)

/-- Coefficient arrays `x = (h, G)`: `x.1 A = h_A`, `x.2 A B = G_{A,B}`. -/
abbrev CoeffArray (m : ℕ) : Type := (Lab m → ℂ) × (Lab m → Lab m → ℂ)

/-- The canonical coefficients of a map: `h_A = (i/2)(χ_{A,∅} − χ_{∅,A})` and `G_{A,B} = χ_{A,B}`,
eqs. (19)–(20); for `L ∈ L_k` these are the `h`, `G` of eqs. (14)–(15). -/
def coeffs (L : SOp m) : CoeffArray m :=
  (fun A => (Complex.I / 2) * (chi L A ∅ - chi L ∅ A), fun A B => chi L A B)

/-- Entrywise closeness on all Hamiltonian and Kossakowski indices of support size `≤ k`. -/
def CoeffClose (k : ℕ) (ε : ℝ) (x y : CoeffArray m) : Prop :=
  (∀ A ∈ hIdx m k, ‖x.1 A - y.1 A‖ ≤ ε) ∧ ∀ p ∈ GIdx m k, ‖x.2 p.1 p.2 - y.2 p.1 p.2‖ ≤ ε

/-- The generator `L_{H,G}` of coefficient arrays (eqs. (13)–(15)): `H = Σ_{A ≠ ∅, π(A)=0} h_A Γ_A`
and `L_{H,G} = −i[H, ·] + Σ_{A,B ≠ ∅, π(A)=π(B)} G_{A,B}(Γ_A · Γ_B − ½{Γ_B Γ_A, ·})`. -/
def genHG (x : CoeffArray m) : SOp m :=
  hamSuper (∑ A ∈ Finset.univ.filter (fun A : Lab m => A ≠ ∅ ∧ par A = 0), x.1 A • Gam m A) +
    ∑ p ∈ Finset.univ.filter (fun p : Lab m × Lab m => p.1 ≠ ∅ ∧ p.2 ≠ ∅ ∧ par p.1 = par p.2),
      x.2 p.1 p.2 • dissBasis p.1 p.2

/-- The local coefficient one-norm `‖x‖_{loc,1} = max_j Σ_{v : j ∈ S_v} |x_v|`, eq. (77), over the
parity-compatible coordinates with nonempty support of size `≤ k` (`S_v = supp_f(A)` for `h_A`,
`supp_f(A,B)` for `G_{A,B}`). -/
def locNorm (k : ℕ) (x : CoeffArray m) : ℝ :=
  ⨆ j : Fin m, ((∑ A ∈ (hIdx m k).filter (fun A => j ∈ suppF A), ‖x.1 A‖) +
    ∑ p ∈ (GIdx m k).filter (fun p => j ∈ suppF2 p.1 p.2), ‖x.2 p.1 p.2‖)

/-- The coefficient degree `deg(x) = max_j #{v : j ∈ S_v, x_v ≠ 0}`, eq. (77). -/
def cdeg (k : ℕ) (x : CoeffArray m) : ℕ :=
  Finset.univ.sup (fun j : Fin m =>
    ((hIdx m k).filter (fun A => j ∈ suppF A ∧ x.1 A ≠ 0)).card +
      ((GIdx m k).filter (fun p => j ∈ suppF2 p.1 p.2 ∧ x.2 p.1 p.2 ≠ 0)).card)

/-- The approximate coefficient-degree condition (78): some (unknown, not necessarily physical)
array `x^big` on the same index set has `deg(x^big) ≤ d` and `‖x − x^big‖_{loc,1} ≤ b`. -/
def ApproxDeg (k d : ℕ) (b : ℝ) (x : CoeffArray m) : Prop :=
  ∃ xbig : CoeffArray m, cdeg k xbig ≤ d ∧ locNorm k (x - xbig) ≤ b

/-- The local one-norm of an array indexed by `𝓘^χ_k` (support `supp_f(A,B)`), eq. (77). -/
def locNormChi (k : ℕ) (z : Lab m → Lab m → ℂ) : ℝ :=
  ⨆ j : Fin m, ∑ p ∈ (chiIdx m k).filter (fun p => j ∈ suppF2 p.1 p.2), ‖z p.1 p.2‖

/-! ## Internal markers (Section 5.3–5.4) -/

/-- Disjoint mode sets `U`, `V` are termwise separated relative to the decomposition: every
nonzero local term meets at most one of them (p. 17). -/
def TermwiseSep (D : Decomp m) (U V : Finset (Fin m)) : Prop :=
  ∀ e : Finset (Fin m), D.term e ≠ 0 → Disjoint e U ∨ Disjoint e V

/-- `K_i^{⟨q⟩} = Σ_{e : L_e ≠ 0, e ∩ X ≠ ∅} L_e^{⟨q⟩}`, the twist applied termwise (p. 17). -/
def Ktwist (D : Decomp m) (X : Finset (Fin m)) (q : ℕ) : SOp m :=
  ∑ e ∈ Finset.univ.filter (fun e : Finset (Fin m) => D.term e ≠ 0 ∧ ¬ Disjoint e X),
    termTwist e (D e) q

/-- The remote-odd marker scalar `b_i = 2^{−|Y_i|} tr_{Y_i}[η_i K_i^{⟨1⟩}(η_i)]`, eq. (54), for the
marker Majorana `η_i = γ_a` on the marker mode `x_i = mode(a)`, computed with the normalized
trace of the full `m`-mode algebra (equal to the normalized trace on `Y_i`, since the operator is
supported on `Y_i`). -/
def bMarker (D : Decomp m) (a : Fin (2 * m)) : ℂ :=
  ((2 : ℂ) ^ m)⁻¹ * (gam m a * app (Ktwist D {modeOf a} 1) (gam m a)).trace

/-- The marker-pair observable `O_ij = i η_i η_j`, eq. (55). -/
def Omark (a b : Fin (2 * m)) : MOp m := Complex.I • (gam m a * gam m b)

/-- The pair calibration derivative `s_ij = 2^{−m} tr[O_ij L(O_ij)]`, eq. (55). -/
def sPair (L : SOp m) (a b : Fin (2 * m)) : ℂ :=
  ((2 : ℂ) ^ m)⁻¹ * (Omark a b * app L (Omark a b)).trace

/-- The internal dressing `J_i(Γ_C) = Γ_C` (`π(C) = 0`), `i Γ_C η_i` (`π(C) = 1`), eq. (23) with
the internal marker Majorana `η_i = γ_a`. -/
def Jint (a : Fin (2 * m)) (C : Lab m) : MOp m :=
  if par C = 0 then Gam m C else Complex.I • (Gam m C * gam m a)

/-- The internal-marker derivative `Λ^{R|i}_{C,D} = 2^{−m} tr[J_i(Γ_C) L(J_i(Γ_D))]`, eq. (60). -/
def LamInt (L : SOp m) (a : Fin (2 * m)) (C D : Lab m) : ℂ :=
  ((2 : ℂ) ^ m)⁻¹ * (Jint a C * app L (Jint a D)).trace

/-- The internal transfer curve `M^{S|i}_{C,D}(t) = 2^{−m} tr[J_i(Γ_C) e^{tL}(J_i(Γ_D))]`,
eq. (66). -/
def McurveInt (L : SOp m) (t : ℝ) (a : Fin (2 * m)) (C D : Lab m) : ℂ :=
  ((2 : ℂ) ^ m)⁻¹ * (Jint a C * app (evolution L t) (Jint a D)).trace

/-- The marker-pair curve `t ↦ 2^{−m} tr[O_ij e^{tL}(O_ij)]`, eq. (67). -/
def pairCurve (L : SOp m) (t : ℝ) (a b : Fin (2 * m)) : ℂ :=
  ((2 : ℂ) ^ m)⁻¹ * (Omark a b * app (evolution L t) (Omark a b)).trace

/-- The correction indicator `1{π(C)=π(D)=1} δ_{C,D}` of eqs. (61)–(62). -/
def oddDiag (C D : Lab m) : ℂ := if par C = 1 ∧ par D = 1 ∧ C = D then 1 else 0

/-! ## Local-observable prediction (Section 8) -/

/-- `d_{q,t}(L, L̂) ≤ x`, eq. (89): for every `U` with `|U| ≤ q` and every even Hermitian
`O ∈ A_U` with `‖O‖ ≤ 1`, `‖e^{tL†}(O) − e^{tL̂†}(O)‖ ≤ x` (operator norms). -/
def PredErrLE (q : ℕ) (t : ℝ) (L Lh : SOp m) (x : ℝ) : Prop :=
  ∀ U : Finset (Fin m), U.card ≤ q → ∀ O : MOp m, InAlg U O → IsEven O → O.IsHermitian →
    opNorm O ≤ 1 → opNorm (app (heis L t) O - app (heis Lh t) O) ≤ x

/-- The reduced state `σ_U` of `σ` on `U`, represented on the abstract `|U|`-mode Fock space:
`σ_U = 2^{−|U|} Σ_{A ⊆ ℳ(U)} tr[σ Γ_A] Γ'_A`, so that `tr[σ_U Γ'_A] = tr[σ Γ_A]` for every
`A ⊆ ℳ(U)` (restriction of `tr[σ ·]` to `A_U`). -/
def redState (U : Finset (Fin m)) (σ : MOp m) : MOp U.card :=
  ((2 : ℂ) ^ U.card)⁻¹ • ∑ A ∈ (Mset U).powerset, (σ * Gam m A).trace • GamR U A

/-- The canonical restriction `L^{can}_B = L_{H^{can}_B, G^{can}_B}`, eq. (92):
`H^{can}_B = Σ_{A ≠ ∅, π(A)=0, supp_f(A) ⊆ B} h_A Γ_A`, `G^{can}_B = P_B G P_B`. -/
def canRestrict (B : Finset (Fin m)) (L : SOp m) : SOp m :=
  genHG ((fun A => if suppF A ⊆ B then (coeffs L).1 A else 0),
    (fun A C => if suppF A ⊆ B ∧ suppF C ⊆ B then (coeffs L).2 A C else 0))

end FermiLindbladLearn


