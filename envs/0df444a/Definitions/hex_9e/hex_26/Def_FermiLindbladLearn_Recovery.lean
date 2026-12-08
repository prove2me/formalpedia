-- Prove2me | Definitions.hex_9e.hex_26.Def_FermiLindbladLearn_Recovery
-- name    : FermiLindbladLearn_Recovery
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:49:18.786631+00:00
-- url     : https://prove2.me/theorems/9e26de33-1a8b-55ca-b001-8617107e112a
-- title:
--   Recursion (36), the signed map $T$ and (79), thresholding (80), extraction (19)–(20), the SDP fits (97), (85), the truncated inversion of Lemma C.3
-- statement:
--   Classical reconstruction maps. The descending recursion (36) (processed from larger to smaller supports, optionally restricted to allowed supports), the signed map $T$ of Section 7.2 and the inverse formula (79), thresholding (80), extraction (19)–(20), real/Hermitian parts, the composite $\Psi T^{-1}\tilde y$ of Lemma 7.1, points, feasibility, objective and optimal value of the entrywise SDP (95)–(97) for a family of candidate blocks, the output generator (99), the candidate families $1\le|e|\le k$ and $1\le|e|\le k$, $\mathrm{diam}_G(e)\le R$, the local-norm fit (85), the triplet formulas (57)–(59), the corrected derivatives (62), and the spatially truncated inversion of Lemma C.3 as an explicit function of derivative estimates.
--
--   **Formalization Note** The recursion is defined with fuel $k$, which computes (36) exactly because every extension strictly enlarges the support. The SDP objective is the least feasible $t$ of (97) at a point.
-- source:
--   Möbus, Stilck França, Rouzé, Learning Local Fermionic Lindbladians under Parity Superselection, arXiv:2610.00448v1, eq. (36), p. 12; Section 7.2, eqs. (79)–(80), p. 25; eqs. (95)–(99), pp. 33–34; eq. (85), p. 28; eqs. (57)–(59), (62), pp. 17–18; Lemma C.3, p. 39

import Mathlib
import Definitions.hex_ec.hex_d4.Def_FermiLindbladLearn_Geometry

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder Classical

/-!
# Classical reconstruction: descending recursion, the signed map `T`, thresholding, SDP fits

Möbus, Stilck França, Rouzé, arXiv:2610.00448v1: the descending recursion (36) (p. 12), the
signed map `T` and its inverse (79), thresholding (80) and extraction (19)–(20) (p. 25), the
entrywise SDP fit (95)–(97) and output (99) (pp. 33–34), the local-norm fit (85) (p. 28), the
triplet calibration (57)–(59) (p. 17) and the spatially truncated inversion of Lemma C.3 (p. 39).
-/

noncomputable section

namespace FermiLindbladLearn

open LindbladTolerant.Testing

variable {m : ℕ}

/-- The extension labels of eq. (36) for a target `(A, B)` with `R = supp_f(A, B)`: nonempty
`E ⊆ ℳ(Rᶜ)` with `|R ∪ supp_f(E)| ≤ k` and `R ∪ supp_f(E)` allowed by `allow` (the spatial
truncation of Lemma C.3; `allow = ⊤` for (36) itself). -/
def extLabels (k : ℕ) (allow : Finset (Fin m) → Prop) (A B : Lab m) : Finset (Lab m) :=
  (Mset (suppF2 A B)ᶜ).powerset.filter (fun E =>
    E ≠ ∅ ∧ (suppF2 A B ∪ suppF E).card ≤ k ∧ allow (suppF2 A B ∪ suppF E))

/-- The descending recursion (36) with fuel `n`:
`χ̂_{A,B} = y_{A,B} − Σ_{E} s_R(A,B;E) χ̂_{A⊔E, B⊔E}`, processed from larger to smaller supports
(every extension has strictly larger support, so fuel `k` computes the recursion exactly). -/
def descRec (k : ℕ) (allow : Finset (Fin m) → Prop) (y : Lab m → Lab m → ℂ) :
    ℕ → Lab m → Lab m → ℂ
  | 0, A, B => y A B
  | n + 1, A, B => y A B - ∑ E ∈ extLabels k allow A B,
      sR A B E * descRec k allow y n (A ∪ E) (B ∪ E)

/-- The output `χ̂` of the descending recursion (36) applied to restricted coefficients `y`. -/
def recover (k : ℕ) (allow : Finset (Fin m) → Prop) (y : Lab m → Lab m → ℂ) :
    Lab m → Lab m → ℂ :=
  descRec k allow y k

/-- The signed linear map `T` of Section 7.2 (from (34)):
`(Tχ)_{A,B} = Σ_{E ⊆ ℳ(Rᶜ), |R ∪ supp_f(E)| ≤ k} s_R(A,B;E) χ_{A⊔E, B⊔E}`, `R = supp_f(A,B)`. -/
def Tmap (k : ℕ) (y : Lab m → Lab m → ℂ) (A B : Lab m) : ℂ :=
  ∑ E ∈ (Mset (suppF2 A B)ᶜ).powerset.filter (fun E => (suppF2 A B ∪ suppF E).card ≤ k),
    sR A B E * y (A ∪ E) (B ∪ E)

/-- The inverse formula (79):
`(T^{−1}y)_{A,B} = Σ_{E ⊆ ℳ(Rᶜ), |R ∪ supp_f(E)| ≤ k} (−1)^{|supp_f(E)|} s_R(A,B;E) y_{A⊔E,B⊔E}`. -/
def Tinv (k : ℕ) (y : Lab m → Lab m → ℂ) (A B : Lab m) : ℂ :=
  ∑ E ∈ (Mset (suppF2 A B)ᶜ).powerset.filter (fun E => (suppF2 A B ∪ suppF E).card ≤ k),
    (-1 : ℂ) ^ (suppF E).card * sR A B E * y (A ∪ E) (B ∪ E)

/-- Thresholding (80): `ỹ_{A,B} = ŷ_{A,B} 1{|ŷ_{A,B}| > 2ν}`. -/
def thresh (ν : ℝ) (y : Lab m → Lab m → ℂ) (A B : Lab m) : ℂ :=
  if 2 * ν < ‖y A B‖ then y A B else 0

/-- Extraction (19)–(20) of `(h, G)` from a Majorana-coefficient array. -/
def extract (z : Lab m → Lab m → ℂ) : CoeffArray m :=
  (fun A => (Complex.I / 2) * (z A ∅ - z ∅ A), fun A B => z A B)

/-- The real part of `ĥ` and the Hermitian part of `Ĝ` (Lemma 7.1, last sentence). -/
def realHerm (x : CoeffArray m) : CoeffArray m :=
  (fun A => ((x.1 A).re : ℂ), fun A B => (x.2 A B + star (x.2 B A)) / 2)

/-- The signed inversion with local coefficient control of Lemma 7.1:
`x̂ = Ψ T^{−1} ỹ` from restricted-coefficient estimates `ŷ` and threshold parameter `ν`. -/
def thrInvert (k : ℕ) (ν : ℝ) (y : Lab m → Lab m → ℂ) : CoeffArray m :=
  extract (Tinv k (thresh ν y))

/-! ## The entrywise SDP fit (95)–(97) and the local-norm fit (85) -/

/-- A point of the semidefinite programs: real Hamiltonian variables `ĥ_A` and Kossakowski
variables `K̂^{(e,p)}` (only entries on `𝓘_{e,p}` are used). -/
structure SDPPoint (m : ℕ) where
  /-- Hamiltonian variables -/
  h : Lab m → ℝ
  /-- Kossakowski block variables `K̂^{(e,p)}_{A,B}` -/
  K : Finset (Fin m) → Fin 2 → Lab m → Lab m → ℂ

/-- The global Kossakowski matrix of a point restricted to candidate blocks `cand`,
`Ĝ_{A,B} = Σ_{e ⊇ supp_f(A,B), cand e} K̂^{(e,π(A))}_{A,B}`, eq. (96). -/
def SDPPoint.Gmat (cand : Finset (Fin m) → Prop) (P : SDPPoint m) (A B : Lab m) : ℂ :=
  ∑ e ∈ Finset.univ.filter (fun e : Finset (Fin m) => cand e ∧ suppF2 A B ⊆ e),
    if A ∈ Iep e (par A) ∧ B ∈ Iep e (par A) then
      P.K e ⟨par A % 2, Nat.mod_lt _ (by norm_num)⟩ A B else 0

/-- Feasibility (95): `ĥ_A = 0` unless `A` is nonempty and even with support inside a candidate
block, and every candidate block `K̂^{(e,p)}` (restricted to `𝓘_{e,p}`) is positive semidefinite. -/
def SDPPoint.Feasible (cand : Finset (Fin m) → Prop) (P : SDPPoint m) : Prop :=
  (∀ A : Lab m, ¬ (A ≠ ∅ ∧ par A = 0 ∧ cand (suppF A)) → P.h A = 0) ∧
  ∀ e, cand e → ∀ p : Fin 2, (Matrix.of fun (A B : Iep e p.val) => P.K e p A.1 B.1).PosSemidef

/-- The coefficient array `(ĥ, Ĝ)` of a point. -/
def SDPPoint.coeffs (cand : Finset (Fin m) → Prop) (P : SDPPoint m) : CoeffArray m :=
  (fun A => ((P.h A : ℝ) : ℂ), P.Gmat cand)

/-- The objective of (97) at a point for the estimates `x̃ = (h̃, G̃)`: the least `t` satisfying
`|ĥ_A − Re h̃_A| ≤ t`, `|Re(Ĝ_{A,B} − G̃_{A,B})| ≤ t`, `|Im(Ĝ_{A,B} − G̃_{A,B})| ≤ t` over all
nonempty Hamiltonian and Kossakowski indices with support size `≤ k`. -/
def sdpObj (k : ℕ) (cand : Finset (Fin m) → Prop) (xt : CoeffArray m) (P : SDPPoint m) : ℝ :=
  max (⨆ A : hIdx m k, |P.h A.1 - (xt.1 A.1).re|)
    (⨆ p : GIdx m k, max |(P.Gmat cand p.1.1 p.1.2 - xt.2 p.1.1 p.1.2).re|
      |(P.Gmat cand p.1.1 p.1.2 - xt.2 p.1.1 p.1.2).im|)

/-- The optimal value of (97) (the infimum is over a nonempty set bounded below by `0`). -/
def sdpOpt (k : ℕ) (cand : Finset (Fin m) → Prop) (xt : CoeffArray m) : ℝ :=
  sInf {t : ℝ | ∃ P : SDPPoint m, P.Feasible cand ∧ sdpObj k cand xt P = t}

/-- The output generator `L̂ = L_{Ĥ,Ĝ}` of a point, eq. (99). -/
def SDPPoint.gen (cand : Finset (Fin m) → Prop) (P : SDPPoint m) : SOp m :=
  genHG (P.coeffs cand)

/-- The candidate blocks of the all-to-all fit: `1 ≤ |e| ≤ k`. -/
def candAll (k : ℕ) (e : Finset (Fin m)) : Prop := 1 ≤ e.card ∧ e.card ≤ k

/-- The candidate blocks of the geometric fit: `1 ≤ |e| ≤ k`, `diam_G(e) ≤ R`. -/
def candGeo (G : SimpleGraph (Fin m)) (k R : ℕ) (e : Finset (Fin m)) : Prop :=
  1 ≤ e.card ∧ e.card ≤ k ∧ DiamLE G e R

/-- The objective of the local-norm fit (85) at a point: `‖x' − x̃‖_{loc,1}`. -/
def locFitObj (k : ℕ) (xt : CoeffArray m) (P : SDPPoint m) : ℝ :=
  locNorm k (P.coeffs (candAll k) - xt)

/-- The optimal value `inf_{x' : L_{H',G'} ∈ L_k} ‖x' − x̃‖_{loc,1}` of (85). -/
def locFitOpt (k : ℕ) (xt : CoeffArray m) : ℝ :=
  sInf {t : ℝ | ∃ P : SDPPoint m, P.Feasible (candAll k) ∧ locFitObj k xt P = t}

/-! ## Triplet calibration and the spatially truncated inversion (Lemma C.3) -/

/-- The triplet formula (57)–(59): `b̂_i = ½(ŝ_{ij} + ŝ_{ik} − ŝ_{jk})` for `{i,j,k} = {1,2,3}`,
from pair derivatives `s i j` (`i < j`). -/
def tripletB (s : Fin 3 → Fin 3 → ℂ) (i : Fin 3) : ℂ :=
  if i = 0 then (s 0 1 + s 0 2 - s 1 2) / 2
  else if i = 1 then (s 0 1 + s 1 2 - s 0 2) / 2
  else (s 0 2 + s 1 2 - s 0 1) / 2

/-- Derivative estimates for the geometric protocols: for each region `S`, pair-calibration
estimates `ŝ_{ij}(S)` and internal-marker derivatives `Λ̂^{S|1}_{C,D}` (marker 1). -/
abbrev DerivEst (m : ℕ) : Type :=
  (Finset (Fin m) → Fin 3 → Fin 3 → ℂ) × (Finset (Fin m) → Lab m → Lab m → ℂ)

/-- The corrected derivatives (62) with the triplet estimate of `b₁`:
`Λ̂^{corr}_{C,D} = Λ̂^{S|1}_{C,D} − 1{π(C)=π(D)=1} δ_{C,D} b̂₁`. -/
def corrDeriv (est : DerivEst m) (S : Finset (Fin m)) (C D : Lab m) : ℂ :=
  est.2 S C D - oddDiag C D * tripletB (est.1 S) 0

/-- The spatially truncated inversion of Lemma C.3 at cutoff `R`: calibrate (62), apply the
restricted transform (30) on `R' = supp_f(A,B)`, run the recursion (36) only through supports of
diameter `≤ R`, extract `(ĥ, Ĝ)` by (19)–(20), and set every coordinate whose support has
diameter `> R` to zero. -/
def truncInvert (G : SimpleGraph (Fin m)) (k R : ℕ) (est : DerivEst m) : CoeffArray m :=
  let y : Lab m → Lab m → ℂ := fun A B =>
    if DiamLE G (suppF2 A B) R then chiR (corrDeriv est (suppF2 A B)) (suppF2 A B) A B else 0
  let z := recover k (fun S => DiamLE G S R) y
  (fun A => if DiamLE G (suppF A) R then (extract z).1 A else 0,
   fun A B => if DiamLE G (suppF2 A B) R then (extract z).2 A B else 0)

end FermiLindbladLearn


