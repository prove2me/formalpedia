-- Prove2me | Definitions.hex_10.hex_4b.Def_RobustLindbladLearn_Geometry
-- name    : RobustLindbladLearn_Geometry
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:33:29.177487+00:00
-- url     : https://prove2.me/theorems/104bbff1-112a-5085-b3ad-00db81fa9602
-- title:
--   Lindbladians, L_{k,ᾱ,Ω,τ} (51), site metrics, L^geo_{k,ᾱ,r₀}, (52), (54), η_{d′}, Φ_{d′}, L^can_B, Assumption 8.2, d_out (59), tail (58)
-- statement:
--   Lindbladians (CPTP semigroups); L_{k,ᾱ,Ω,τ} (51); finite site metrics, balls B_R(A), diameters, set distances (∞ for empty sets); geometrically (k, r₀)-local decompositions and L^geo_{k,ᾱ,r₀}; L′_B; the truncation estimate (52); tail bounds (54); η_{d′} and Φ_{d′} (Corollary 6.2); the coefficient restriction L^can_B (p. 44) and restricted terms L^B_e; Assumption 8.2; d_out (59); validity supported on a region; the finite-range tail (58).
-- source:
--   Möbus, Bergamaschi, Stilck França, Rouzé, Robust Structure Learning of k-local Lindbladians, arXiv:2606.23652v2, pp. 36–39, 44–46

import Mathlib
import Definitions.hex_9b.hex_ec.Def_RobustLindbladLearn_Generator

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder Classical

/-!
# Misspecification classes, site metrics, the geometric class, Lieb–Robinson truncation and
# coefficient restrictions

Möbus, Bergamaschi, Stilck França, Rouzé, arXiv:2606.23652v2: `L_{k,ᾱ}`, `L_{k,ᾱ,Ω,τ}` (51) and
`opt` (p. 36); the finite metric space, balls `B_R(A)`, the geometric class `L^geo_{k,ᾱ,r₀}` with
`L'_B = Σ_{Z ⊆ B} L'_Z` (p. 38), the truncation estimate (52), the uniform tail (54), `η_{d'}` and
`Φ_{d'}` (Corollary 6.2, p. 39); `Π_B`, `H^can_B`, `G^can_B`, `L^can_B` (p. 44), Assumption 8.2
(p. 45) and `d_out` (59) (p. 46).
-/

noncomputable section

namespace RobustLindbladLearn

open LindbladTolerant.Testing

variable {n : ℕ}

/-- `L` is a Lindbladian (GKSL generator): `e^{tL}` is completely positive (published `IsCP`, every
finite ancilla) and trace preserving for every `t ≥ 0`. -/
def IsLindbladian (L : SOp n) : Prop :=
  ∀ t : ℝ, 0 ≤ t → IsCP (evolution L t) ∧ IsTP (evolution L t)

/-- `L ∈ L_{k,ᾱ,Ω,τ}`, eq. (51): `L ∈ L_{k,ᾱ}` and `|χ_{P,Q}(L)| ≤ τ` for all `(P,Q) ∈ I°_k ∖ Ω`. -/
def InLkO (k : ℕ) (abar : ℝ) (Ω : Finset (Pauli n × Pauli n)) (τ : ℝ) (L : SOp n) : Prop :=
  InLk k abar L ∧ ∀ v ∈ Iok n k, v ∉ Ω → ‖chi L v.1 v.2‖ ≤ τ

/-- A finite metric on the sites `[n]`. -/
structure SiteMetric (n : ℕ) where
  /-- the distance -/
  d : Fin n → Fin n → ℝ
  /-- `dist(x, x) = 0` -/
  self : ∀ x, d x x = 0
  /-- positivity -/
  pos : ∀ x y, x ≠ y → 0 < d x y
  /-- symmetry -/
  symm : ∀ x y, d x y = d y x
  /-- triangle inequality -/
  tri : ∀ x y z, d x z ≤ d x y + d y z

/-- The ball `B_R(A) = {x : dist(x, A) ≤ R}` (`B_R(∅) = ∅`). -/
def ball (μ : SiteMetric n) (R : ℝ) (A : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun x => ∃ a ∈ A, μ.d x a ≤ R)

/-- `diam(Z) ≤ r`. -/
def DiamLE (μ : SiteMetric n) (Z : Finset (Fin n)) (r : ℝ) : Prop := ∀ x ∈ Z, ∀ y ∈ Z, μ.d x y ≤ r

/-- `dist(A, B) = min_{a ∈ A, b ∈ B} dist(a, b)`, with value `⊤` if `A` or `B` is empty. -/
def setDist (μ : SiteMetric n) (A B : Finset (Fin n)) : ENNReal :=
  ⨅ a ∈ A, ⨅ b ∈ B, ENNReal.ofReal (μ.d a b)

/-- `D` is a geometrically `(k, r₀)`-local decomposition: every nonzero term `L'_Z` (`|Z| ≤ k`)
has `diam(Z) ≤ r₀` (p. 38). -/
def GeoLocal (μ : SiteMetric n) (k : ℕ) (r0 : ℝ) (D : Decomp n) : Prop :=
  ∀ e ∈ regions n k, D.term e ≠ 0 → DiamLE μ e r0

/-- `D` witnesses `L' ∈ L^geo_{k,ᾱ,r₀}`: a geometrically `(k, r₀)`-local local-positive
decomposition of `L'` of weighted interaction strength at most `ᾱ` (p. 38). -/
def GeoWitness (μ : SiteMetric n) (k : ℕ) (abar r0 : ℝ) (D : Decomp n) (L' : SOp n) : Prop :=
  genK k D = L' ∧ alphaD k D ≤ abar ∧ GeoLocal μ k r0 D

/-- `L' ∈ L^geo_{k,ᾱ,r₀}`. -/
def InLgeo (μ : SiteMetric n) (k : ℕ) (abar r0 : ℝ) (L' : SOp n) : Prop :=
  ∃ D : Decomp n, GeoWitness μ k abar r0 D L'

/-- The restriction `L'_B = Σ_{Z ⊆ B} L'_Z` of a decomposition (p. 38). -/
def restrictD (k : ℕ) (D : Decomp n) (B : Finset (Fin n)) : SOp n :=
  ∑ e ∈ (regions n k).filter (fun e => e ⊆ B), D.term e

/-- The uniform Heisenberg truncation estimate (52) for the function `ε_LR(R, u, A)`: for every
`L' ∈ L^geo_{k,ᾱ,r₀}` with its decomposition, every observable `O` supported on `A`, every
`u ∈ [0, T]`, `T = (4ᾱk)⁻¹`, and every `R ≥ 0`,
`‖e^{u L'†}(O) − e^{u (L'_{B_R(A)})†}(O)‖_∞ ≤ ε_LR(R, u, A) ‖O‖_∞`. -/
def LRTrunc (μ : SiteMetric n) (k : ℕ) (abar r0 : ℝ)
    (εLR : ℝ → ℝ → Finset (Fin n) → ℝ) : Prop :=
  ∀ (L' : SOp n) (D : Decomp n), GeoWitness μ k abar r0 D L' →
    ∀ (A : Finset (Fin n)) (O : MOp n), SuppOn A O → ∀ u : ℝ, 0 ≤ u → u ≤ (4 * abar * k)⁻¹ →
      ∀ R : ℝ, 0 ≤ R →
        opNorm (app (heis L' u) O - app (heis (restrictD k D (ball μ R A)) u) O) ≤
          εLR R u A * opNorm O

/-- `Δ` bounds the uniform tail (54): `ε_LR(d' r₀, u, supp P) ≤ Δ` for every `P ∈ P_{n,≤k}` and
`0 ≤ u ≤ T` (the paper's `Δ^{d'}_LR` is the least such bound). -/
def TailBound (k : ℕ) (abar r0 : ℝ) (d' : ℕ) (εLR : ℝ → ℝ → Finset (Fin n) → ℝ) (Δ : ℝ) :
    Prop :=
  ∀ P : Pauli n, weight P ≤ k → ∀ u : ℝ, 0 ≤ u → u ≤ (4 * abar * k)⁻¹ →
    εLR (d' * r0) u (support P) ≤ Δ

/-- `η_{d'}(Δ) = sup_{P ∈ P_{n,≤k}} sup_{‖X‖_∞ ≤ 1, supp X ⊆ B_{d'r₀}(supp P)} ‖Δ†(X)‖_∞`
(Corollary 6.2); the set is nonempty (`X = 0`) and bounded (finite dimension). -/
def etaLoc (μ : SiteMetric n) (k : ℕ) (r0 : ℝ) (d' : ℕ) (Δ : SOp n) : ℝ :=
  sSup {s : ℝ | ∃ (P : Pauli n) (X : MOp n), weight P ≤ k ∧ opNorm X ≤ 1 ∧
    SuppOn (ball μ (d' * r0) (support P)) X ∧ s = opNorm (app (adjHS Δ) X)}

/-- `Φ_{d'}(L') = η_{d'}(L − L') + Δ^{d'}_LR ‖(L − L')†‖_{∞→∞}` (Corollary 6.2), with the tail
bound `ΔLR`. -/
def PhiLoc (μ : SiteMetric n) (k : ℕ) (r0 : ℝ) (d' : ℕ) (ΔLR : ℝ) (L L' : SOp n) : ℝ :=
  etaLoc μ k r0 d' (L - L') + ΔLR * normInf (adjHS (L - L'))

/-! ## Coefficient restrictions (Section 8) -/

/-- The coefficient restriction `L^can_B = L_{H^can_B, G^can_B}` (p. 44):
`H^can_B = Σ_{P ≠ I, supp P ⊆ B} h_P P` and `G^can_B = Π_B G Π_B`. -/
def canRestrict (B : Finset (Fin n)) (L : SOp n) : SOp n :=
  genHG ((fun P => if support P ⊆ B then (coeffs L).1 P else 0),
    (fun P Q => if support P ⊆ B ∧ support Q ⊆ B then (coeffs L).2 P Q else 0))

/-- The restricted local term `L^B_e`: the Hamiltonian coefficients and jump coefficients of
`L_e` supported in `B` (the principal submatrix `X^{e,B}` of the Kossakowski block, p. 45). -/
def restrictTD (B : Finset (Fin n)) (τ : TermData n) : TermData n :=
  ⟨fun P => if support P ⊆ B then τ.ham P else 0, τ.r,
    fun a P => if support P ⊆ B then τ.jump a P else 0⟩

/-- Assumption 8.2 for `L` with the function `Δ_LR(R, t, A)`: for every region `B ⊇ A`, every
observable `O` supported on `A`, every `t ≥ 0` and `R = dist(A, B^c)`,
`‖e^{tL†}(O) − e^{t(L^can_B)†}(O)‖_∞ ≤ Δ_LR(R, t, A) ‖O‖_∞`. -/
def Assump82 (μ : SiteMetric n) (L : SOp n) (ΔLR : ENNReal → ℝ → Finset (Fin n) → ℝ) : Prop :=
  ∀ (B A : Finset (Fin n)), A ⊆ B → ∀ O : MOp n, SuppOn A O → ∀ t : ℝ, 0 ≤ t →
    opNorm (app (heis L t) O - app (heis (canRestrict B L) t) O) ≤
      ΔLR (setDist μ A Bᶜ) t A * opNorm O

/-- The local geometric coefficient-degree bound (59):
`d_out = max_{u ∈ B_out} Σ_{s=1}^k C(|B_{r₀}({u}) ∩ B_out| − 1, s − 1)(3^s + 15^s)`. -/
def dOut (μ : SiteMetric n) (k : ℕ) (r0 : ℝ) (Bout : Finset (Fin n)) : ℕ :=
  Bout.sup (fun u => ∑ s ∈ Finset.Icc 1 k,
    Nat.choose ((ball μ r0 {u} ∩ Bout).card - 1) (s - 1) * (3 ^ s + 15 ^ s))

/-- The generator `L` admits a local-positive `k`-local decomposition whose nonzero terms are
supported inside `B` (a valid `k`-local generator supported on `B`, acting trivially on `B^c`). -/
def IsValidOn (k : ℕ) (B : Finset (Fin n)) (L : SOp n) : Prop :=
  ∃ D : Decomp n, genK k D = L ∧ ∀ e ∈ regions n k, D.term e ≠ 0 → e ⊆ B

/-- The finite-range Lieb–Robinson tail (58):
`Δ_LR(R, t, A) = min{2, C'_k |A| e^{−R/r₀} (e^{C'_k ᾱ t} − 1)}` (value `0` at `R = ∞`, i.e. when
`B^c = ∅`). -/
def DeltaFR (Ck' abar r0 : ℝ) (R : ENNReal) (t : ℝ) (A : Finset (Fin n)) : ℝ :=
  if R = ⊤ then 0 else
    min 2 (Ck' * A.card * Real.exp (-(R.toReal) / r0) * (Real.exp (Ck' * abar * t) - 1))

end RobustLindbladLearn


