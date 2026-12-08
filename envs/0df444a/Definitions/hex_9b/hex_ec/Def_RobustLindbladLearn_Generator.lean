-- Prove2me | Definitions.hex_9b.hex_ec.Def_RobustLindbladLearn_Generator
-- name    : RobustLindbladLearn_Generator
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:25:48.268794+00:00
-- url     : https://prove2.me/theorems/9bec81f7-f19d-52ed-aa1f-f3348f7b8f9b
-- title:
--   Local-positive k-local decompositions (5), weighted strength α (1), I°_k, (h, G) via (9), L_{h,G} (6), ‖·‖_{loc,1} and deg (10), coefficient-local arrays
-- statement:
--   A decomposition assigns to each region e real Hamiltonian coefficients and r_e jump operators with coefficients on P°_e; the local term L_e of (5); genK k D = Σ_{|e|≤k} L_e; the weighted interaction strength α({L_e}) = max_u Σ_{e∋u}‖L_e†‖_{2→2} (1); IsValidK (admits a local-positive k-local decomposition) and InLk (strength ≤ ᾱ, the class L_{k,ᾱ}); the index sets I°_k, P°_{≤k}, V_G; coefficient arrays x = (h, G); Ψ: (h, G) from χ by (9); L_{h,G} (6); the doubled array (2h, G); ‖·‖_{loc,1} and deg (10) for physical and χ-arrays (each coordinate counted once); symmetrization; coefficient-local arrays (real h, G ⪰ 0, nonzero coefficients on ≤ k sites); entrywise closeness; and the Lemma 2.1 coefficients h_P = Σ_e h_{e,P}, G_{P,Q} = Σ_e Σ_a ℓ_{e,a,P} conj(ℓ_{e,a,Q}).
-- source:
--   Möbus, Bergamaschi, Stilck França, Rouzé, Robust Structure Learning of k-local Lindbladians, arXiv:2606.23652v2, eqs. (1), (5), (6), (9), (10), pp. 3, 9–11

import Mathlib
import Definitions.hex_05.hex_1f.Def_RobustLindbladLearn_Basic

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder

/-!
# Local-positive k-local decompositions, coefficient arrays, local norm and degree

Möbus, Bergamaschi, Stilck França, Rouzé, arXiv:2606.23652v2: the local GKSL generator (5) and
the local-positive k-local decomposition (p. 9), the weighted interaction strength (1) (p. 3,
eq. (30) p. 27), the index sets `I_k`, `I°_k` (p. 3), the Pauli form (6) (Lemma 2.1, p. 9), the
coefficients (9), the local norm and degree (10) and coefficient-local generators (p. 11).

A decomposition assigns to every region `e ⊆ [n]` the data of one local term `L_e`: real
Hamiltonian coefficients `h_{e,P}` and `r_e` jump operators `L_{e,a} = Σ_P ℓ_{e,a,P} P`; only the
coefficients on `P°_e` (nonidentity strings supported in `e`) are used, so every local
Hamiltonian is traceless, Hermitian and supported on `e`, and every jump operator is traceless and
supported on `e` (eq. (5)).
-/

noncomputable section

namespace RobustLindbladLearn

open LindbladTolerant.Testing

variable {n : ℕ}

/-- The data of one local term: Hamiltonian coefficients and jump operators (eq. (5)). -/
structure TermData (n : ℕ) where
  /-- real Hamiltonian coefficients `h_{e,P}` (used on `P°_e`) -/
  ham : Pauli n → ℝ
  /-- the number `r_e` of jump operators -/
  r : ℕ
  /-- jump coefficients `ℓ_{e,a,P}` (used on `P°_e`) -/
  jump : Fin r → Pauli n → ℂ

/-- The local Hamiltonian `H_e = Σ_{P ∈ P°_e} h_{e,P} P`. -/
def termHam (e : Finset (Fin n)) (τ : TermData n) : MOp n :=
  ∑ P ∈ paulisOnNI e, ((τ.ham P : ℝ) : ℂ) • pm P

/-- The jump operator `L_{e,a} = Σ_{P ∈ P°_e} ℓ_{e,a,P} P`. -/
def termJump (e : Finset (Fin n)) (τ : TermData n) (a : Fin τ.r) : MOp n :=
  ∑ P ∈ paulisOnNI e, τ.jump a P • pm P

/-- The local term `L_e = −i[H_e, ·] + Σ_a (L_{e,a} · L_{e,a}† − ½{L_{e,a}† L_{e,a}, ·})`, eq. (5). -/
def termSuper (e : Finset (Fin n)) (τ : TermData n) : SOp n :=
  hamSuper (termHam e τ) +
    ∑ a : Fin τ.r, (lr (termJump e τ a) (termJump e τ a)ᴴ -
      (1 / 2 : ℂ) • (lr ((termJump e τ a)ᴴ * termJump e τ a) 1 +
        lr 1 ((termJump e τ a)ᴴ * termJump e τ a)))

/-- A decomposition `{L_e}`: the data of the local term on every region `e`. -/
abbrev Decomp (n : ℕ) : Type := Finset (Fin n) → TermData n

/-- `R_{n,≤k}`: the regions of size at most `k`. -/
def regions (n k : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (fun e : Finset (Fin n) => e.card ≤ k)

/-- The local term `L_e` of a decomposition. -/
def Decomp.term (D : Decomp n) (e : Finset (Fin n)) : SOp n := termSuper e (D e)

/-- The generator `L = Σ_{e ∈ R_{n,≤k}} L_e` of a local-positive `k`-local decomposition, eq. (5). -/
def genK (k : ℕ) (D : Decomp n) : SOp n := ∑ e ∈ regions n k, D.term e

/-- The weighted interaction strength `α({L_e}) = max_u Σ_{e ∋ u, |e| ≤ k} ‖L_e†‖_{2→2}`,
eq. (1) (`0` when `n = 0`). -/
def alphaD (k : ℕ) (D : Decomp n) : ℝ :=
  ⨆ u : Fin n, ∑ e ∈ (regions n k).filter (fun e => u ∈ e), norm22 (adjHS (D.term e))

/-- `L` admits a local-positive `k`-local decomposition (5): `L` is a valid `k`-local Lindblad
generator (S2). -/
def IsValidK (k : ℕ) (L : SOp n) : Prop := ∃ D : Decomp n, genK k D = L

/-- `L ∈ L_{k,ᾱ}`: `L` admits a local-positive `k`-local decomposition of weighted interaction
strength at most `ᾱ` (eq. (1); Section 6, p. 36). -/
def InLk (k : ℕ) (abar : ℝ) (L : SOp n) : Prop :=
  ∃ D : Decomp n, genK k D = L ∧ alphaD k D ≤ abar

/-! ## Index sets and coefficient arrays -/

/-- `I°_k = {(P, Q) ≠ (I, I) : |supp P ∪ supp Q| ≤ k}` (p. 3). -/
def Iok (n k : ℕ) : Finset (Pauli n × Pauli n) :=
  Finset.univ.filter (fun v : Pauli n × Pauli n => v ≠ (0, 0) ∧ (suppPair v.1 v.2).card ≤ k)

/-- Hamiltonian indices `P°_{≤k} = P_{n,≤k} ∖ {I}`. -/
def hIdx (n k : ℕ) : Finset (Pauli n) :=
  Finset.univ.filter (fun P : Pauli n => P ≠ 0 ∧ weight P ≤ k)

/-- Dissipative indices `{(P, Q) : P, Q ≠ I, |supp P ∪ supp Q| ≤ k}` (`V_G`, p. 60). -/
def GIdx (n k : ℕ) : Finset (Pauli n × Pauli n) :=
  Finset.univ.filter (fun v : Pauli n × Pauli n =>
    v.1 ≠ 0 ∧ v.2 ≠ 0 ∧ (suppPair v.1 v.2).card ≤ k)

/-- Coefficient arrays `x = (h, G)`: `x.1 P = h_P`, `x.2 P Q = G_{P,Q}`. -/
abbrev CoeffArray (n : ℕ) : Type := (Pauli n → ℂ) × (Pauli n → Pauli n → ℂ)

/-- The coefficients `(h, G) = Ψχ` of an array, eq. (9):
`h_P = (i/2)(χ_{P,I} − χ_{I,P})`, `G_{P,Q} = χ_{P,Q}`. -/
def extract (z : Arr n) : CoeffArray n :=
  (fun P => (Complex.I / 2) * (z P 0 - z 0 P), fun P Q => z P Q)

/-- The coefficients `(h, G)` of a superoperator, eq. (9), from its χ-coefficients. -/
def coeffs (L : SOp n) : CoeffArray n := extract (chi L)

/-- The generator `L_{h,G}` of a coefficient array, eq. (6):
`−i[Σ_{P ≠ I} h_P P, ·] + Σ_{P,Q ≠ I} G_{P,Q}(P · Q − ½{QP, ·})`. -/
def genHG (x : CoeffArray n) : SOp n :=
  hamSuper (∑ P ∈ Finset.univ.filter (fun P : Pauli n => P ≠ 0), x.1 P • pm P) +
    ∑ P ∈ Finset.univ.filter (fun P : Pauli n => P ≠ 0),
      ∑ Q ∈ Finset.univ.filter (fun Q : Pauli n => Q ≠ 0), x.2 P Q • dissBasis P Q

/-- The Hamiltonian-doubled array `(2h, G)` used for physical coefficient strengths and errors
(p. 11). -/
def dblH (x : CoeffArray n) : CoeffArray n := (fun P => 2 * x.1 P, x.2)

/-- The local coefficient one-norm of a physical array, eq. (10):
`‖x‖_{loc,1} = max_j (Σ_{P ∈ P°_{≤k}, j ∈ supp P} |h_P| + Σ_{(P,Q) ∈ V_G, j ∈ S_v} |G_{P,Q}|)`,
each coordinate counted once (`0` when `n = 0`). -/
def locNorm (k : ℕ) (x : CoeffArray n) : ℝ :=
  ⨆ j : Fin n, ((∑ P ∈ (hIdx n k).filter (fun P => j ∈ support P), ‖x.1 P‖) +
    ∑ v ∈ (GIdx n k).filter (fun v => j ∈ suppPair v.1 v.2), ‖x.2 v.1 v.2‖)

/-- The local coefficient one-norm of a χ-array over `I°_k`, eq. (10). -/
def locNormChi (k : ℕ) (z : Arr n) : ℝ :=
  ⨆ j : Fin n, ∑ v ∈ (Iok n k).filter (fun v => j ∈ suppPair v.1 v.2), ‖z v.1 v.2‖

/-- The degree `deg(z) = max_j #{v ∈ I°_k : j ∈ S_v, z_v ≠ 0}` of a χ-array, eq. (10). -/
def degChi (k : ℕ) (z : Arr n) : ℕ :=
  Finset.univ.sup (fun j : Fin n =>
    ((Iok n k).filter (fun v => j ∈ suppPair v.1 v.2 ∧ z v.1 v.2 ≠ 0)).card)

/-- The degree of a physical array, eq. (10). -/
def cdeg (k : ℕ) (x : CoeffArray n) : ℕ :=
  Finset.univ.sup (fun j : Fin n =>
    ((hIdx n k).filter (fun P => j ∈ support P ∧ x.1 P ≠ 0)).card +
      ((GIdx n k).filter (fun v => j ∈ suppPair v.1 v.2 ∧ x.2 v.1 v.2 ≠ 0)).card)

/-- The real part of `ĥ` and the Hermitian part `(Ĝ + Ĝ†)/2` of `Ĝ` (symmetrization, Lemma 3.7). -/
def realHerm (x : CoeffArray n) : CoeffArray n :=
  (fun P => ((x.1 P).re : ℂ), fun P Q => (x.2 P Q + star (x.2 Q P)) / 2)

/-- A coefficient-local array (p. 11): real `h`, Kossakowski matrix `G ⪰ 0` (on the nonidentity
strings), and every nonzero coefficient supported on at most `k` sites; its generator is
`genHG x`. -/
def CoeffLocal (k : ℕ) (x : CoeffArray n) : Prop :=
  (∀ P, (x.1 P).im = 0) ∧
  (Matrix.of fun (P Q : {P : Pauli n // P ≠ 0}) => x.2 P.1 Q.1).PosSemidef ∧
  (∀ P : Pauli n, P ≠ 0 → x.1 P ≠ 0 → weight P ≤ k) ∧
  (∀ P Q : Pauli n, P ≠ 0 → Q ≠ 0 → x.2 P Q ≠ 0 → (suppPair P Q).card ≤ k)

/-- Entrywise closeness on all Hamiltonian indices `P°_{≤k}` and dissipative indices `V_G`. -/
def CoeffClose (k : ℕ) (ε : ℝ) (x y : CoeffArray n) : Prop :=
  (∀ P ∈ hIdx n k, ‖x.1 P - y.1 P‖ ≤ ε) ∧ ∀ v ∈ GIdx n k, ‖x.2 v.1 v.2 - y.2 v.1 v.2‖ ≤ ε

/-- The Pauli coefficients `h_P = Σ_{e ∈ R_{n,≤k}} h_{e,P}` of `H = Σ_e H_e` (eq. (5)). -/
def hamCoeffs (k : ℕ) (D : Decomp n) (P : Pauli n) : ℂ :=
  ∑ e ∈ regions n k, if P ∈ paulisOnNI e then (((D e).ham P : ℝ) : ℂ) else 0

/-- The Kossakowski matrix `G_{P,Q} = Σ_{e ∈ R_{n,≤k}} Σ_a ℓ_{e,a,P} conj(ℓ_{e,a,Q})` of Lemma 2.1
(with `ℓ_{e,a,P} = 0` for `P ∉ P°_e`). -/
def kossak (k : ℕ) (D : Decomp n) (P Q : Pauli n) : ℂ :=
  ∑ e ∈ regions n k, if P ∈ paulisOnNI e ∧ Q ∈ paulisOnNI e then
    ∑ a : Fin (D e).r, (D e).jump a P * star ((D e).jump a Q) else 0

end RobustLindbladLearn


