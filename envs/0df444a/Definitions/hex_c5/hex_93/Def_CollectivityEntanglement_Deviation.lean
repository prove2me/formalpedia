-- Prove2me | Definitions.hex_c5.hex_93.Def_CollectivityEntanglement_Deviation
-- name    : CollectivityEntanglement_Deviation
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:15:28.425025+00:00
-- url     : https://prove2.me/theorems/c59305ac-5657-5ecd-a046-b9e6d226ca5f
-- title:
--   Reference vectors, deviation projections and the RE (centering) decomposition
-- statement:
--   Reference vectors $|0\rangle_i$; $P_i$, $Q_i$ (S.18); $M_X$ (S.20); $\Pi_{X,z}$, $\Pi_{X,\le z}$, $\Pi_{X,>z}$ (S.21); $q_i$, $q_*$, $\lambda_*$ (S.19); top-eigenvector reference vectors (S.17); the centering maps $E_i(\Phi)=\langle0|_i\Phi|0\rangle_i\otimes1_i$, $R_i=\mathrm{Id}-E_i$ (S.38) and the centered terms $\acute h_{i,j}=R_iR_j(h_{i,j})$, $\acute h_i=R_i(h_i)+\sum_{j\ne i}R_iE_j(h_{i,j})$ (S.41)-(S.43); the complement Schmidt vector $|\phi_0\rangle_{i^c}$ and conditional operators (S.75); $\delta_*$ (S.89); $F_\alpha(n,m)$ (S.105) and $C_{\rm occ,1}$, $C_{\rm occ,2}$ (S.106).
-- source:
--   D. Kim, T. Kuwahara, Collectivity limits quantum entanglement, arXiv:2609.36113v2, Supplementary Note 1 C, Eqs. (S.17)-(S.21), p. 4 (PDF 19); Note 2, Eqs. (S.38)-(S.50), (S.75), (S.89), (S.105)-(S.106), pp. 6-13 (PDF 21-28)

import Mathlib
import Definitions.hex_07.hex_00.Def_CollectivityEntanglement_Hamiltonian

set_option autoImplicit false

open scoped BigOperators Matrix

noncomputable section

namespace CollectivityEntanglement

/-!
# Reference vectors, deviation projections and the RE (centering) decomposition

D. Kim and T. Kuwahara, arXiv:2609.36113v2, Supplementary Note 1 C, Eqs. (S.17)-(S.21),
p. 4 (PDF 19); Note 2 A, Eqs. (S.38)-(S.50), pp. 6-7 (PDF 21-22); Note 2 D, Eqs. (S.75),
(S.89), pp. 10-11 (PDF 25-26); Note 2 E, Eqs. (S.105)-(S.106), p. 13 (PDF 28).

**Formalization Note.** Reference vectors `e i ∈ ℂ^{dims i}` (the paper's `|0⟩_i`) give
`P_i = (|0⟩⟨0|)_i`, `Q_i = 1 − P_i` and `M_X = Σ_{i∈X} Q_i`. For unit reference vectors the `Q_i`
are commuting projections, `M_X = Σ_{S ⊆ X} |S| Π_S^X` with the orthogonal projections
`Π_S^X = ⊗_{i∈S} Q_i ⊗_{i∈X∖S} P_i ⊗ 1_{X^c}`, so the spectral projections of Eq. (S.21) are
`Π_{X,z} = Σ_{S⊆X, |S|=z} Π_S^X` and `Π_{X,≤z} = Σ_{S⊆X, |S|≤z} Π_S^X`, and `Π_{X,>z} := 1 − Π_{X,≤z}`;
these are the definitions below (`Π_{X,z} = 0` for `z > |X|`). Every statement assumes unit
reference vectors. The occupation `q_i := ⟨Ω|Q_i|Ω⟩ = 1 − λ_{0,i}²` of Eq. (S.19) is `1 − λ_max(ρ_i)`,
which does not depend on the choice of the top eigenvector `|0⟩_i`. The centering maps act on
operators on the full space: `E_i(Φ) = ⟨0|_i Φ |0⟩_i ⊗ 1_i`, `R_i = Id − E_i` (Eq. (S.38)).
-/

open Classical

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {dims : ι → ℕ}

/-- The one-site projection `|0⟩⟨0|` onto the reference vector `e`. -/
def Ploc {m : ℕ} (e : Fin m → ℂ) : Matrix (Fin m) (Fin m) ℂ := ketbra e e

/-- The one-site projection `1 − |0⟩⟨0|`. -/
def Qloc {m : ℕ} (e : Fin m → ℂ) : Matrix (Fin m) (Fin m) ℂ := 1 - Ploc e

/-- Reference vectors on every site. -/
abbrev RefVecs (dims : ι → ℕ) := (i : ι) → Fin (dims i) → ℂ

/-- All reference vectors are unit vectors. -/
def RefVecs.IsUnit (e : RefVecs dims) : Prop := ∀ i, vnorm (e i) = 1

/-- `P_i = |0⟩_i⟨0|_i` (Eq. (S.18)). -/
def Pproj (e : RefVecs dims) (i : ι) : Op dims := siteOp i (Ploc (e i))

/-- `Q_i = 1_i − P_i` (Eq. (S.18)). -/
def Qproj (e : RefVecs dims) (i : ι) : Op dims := siteOp i (Qloc (e i))

/-- `M_X = Σ_{i∈X} Q_i` (Eq. (S.20)). -/
def devNum (e : RefVecs dims) (X : Finset ι) : Op dims := ∑ i ∈ X, Qproj e i

/-- `Π_S^X = ⊗_{i∈S} Q_i ⊗_{i∈X∖S} P_i ⊗ 1_{X^c}` for `S ⊆ X`. -/
def sectorProj (e : RefVecs dims) (X S : Finset ι) : Op dims :=
  prodOp fun i => if i ∈ S then Qloc (e i) else if i ∈ X then Ploc (e i) else 1

/-- `Π_{X,z} = 1_{{z}}(M_X)` (Eq. (S.21)). -/
def piEq (e : RefVecs dims) (X : Finset ι) (z : ℕ) : Op dims :=
  ∑ S ∈ X.powerset.filter (fun S => S.card = z), sectorProj e X S

/-- `Π_{X,≤z} = 1_{[0,z]}(M_X)` (Eq. (S.21)). -/
def piLe (e : RefVecs dims) (X : Finset ι) (z : ℕ) : Op dims :=
  ∑ S ∈ X.powerset.filter (fun S => S.card ≤ z), sectorProj e X S

/-- `Π_{X,>z} := 1 − Π_{X,≤z}` (Eq. (S.21)). -/
def piGt (e : RefVecs dims) (X : Finset ι) (z : ℕ) : Op dims := 1 - piLe e X z

/-- The deviation probability `q_i = ⟨Ω|Q_i|Ω⟩ = 1 − λ_{0,i}²` (Eq. (S.19)), written as
`1 − λ_max(ρ_i)`. -/
def qOcc (ψ : Vec dims) (i : ι) : ℝ := 1 - lamMax (siteState ψ i)

/-- `q_* := max_i q_i` (Eq. (S.19)). -/
def qStar (ψ : Vec dims) : ℝ := ⨆ i, qOcc ψ i

/-- `λ_* := (1 − q_*)^{1/2} = min_i λ_{0,i}` (Eq. (S.19)). -/
def lamStar (ψ : Vec dims) : ℝ := Real.sqrt (1 - qStar ψ)

/-- `e` consists of top eigenvectors of the one-site reduced states of `ψ` (Eq. (S.17)). -/
def IsRefOf (ψ : Vec dims) (e : RefVecs dims) : Prop := ∀ i, IsTopEigvec (siteState ψ i) (e i)

/-- The partial expectation `E_i(Φ) := ⟨0|_i Φ |0⟩_i ⊗ 1_i` (Eq. (S.38)). -/
def Emap (e : RefVecs dims) (i : ι) (Φ : Op dims) : Op dims :=
  fun x y => if x i = y i then
    ∑ a : Fin (dims i), ∑ b : Fin (dims i),
      star (e i a) * Φ (Function.update x i a) (Function.update y i b) * e i b
  else 0

/-- `R_i := Id − E_i` (Eq. (S.38)). -/
def Rmap (e : RefVecs dims) (i : ι) (Φ : Op dims) : Op dims := Φ - Emap e i Φ

/-- The centered decomposition (Eqs. (S.41)-(S.43)): `h́_{i,j} := R_iR_j(h_{i,j})`,
`h́_i := R_i(h_i) + Σ_{j≠i} R_iE_j(h_{i,j})`. -/
def TwoLocal.center (e : RefVecs dims) (h : TwoLocal dims) : TwoLocal dims where
  h1 i := Rmap e i (h.h1 i) +
    ∑ j ∈ (Finset.univ.filter fun j => j ≠ i), Rmap e i (Emap e j (h.h2 i j))
  h2 i j := if i = j then 0 else Rmap e i (Rmap e j (h.h2 i j))

/-- The product reference vector `|0⟩_Λ = ⊗_i |0⟩_i`. -/
def refState (e : RefVecs dims) : Vec dims := prodVec e

/-- The complement Schmidt vector `|ϕ₀⟩_{i^c}` of `ψ` at site `i` (Eq. (S.17)):
`(⟨0|_i ⊗ 1)|ψ⟩ = λ_{0,i}|ϕ₀⟩_{i^c}` with `λ_{0,i} = λ_max(ρ_i)^{1/2}`. -/
def phi0 (ψ : Vec dims) (e : RefVecs dims) (i : ι) :
    ((j : {j : ι // j ≠ i}) → Fin (dims j)) → ℂ :=
  fun b => (∑ s : Fin (dims i), star (e i s) * ψ (glue1 i s b)) /
    (Real.sqrt (lamMax (siteState ψ i)) : ℂ)

/-- The conditional operator `⟨φ|_{i^c} X |φ⟩_{i^c}` on site `i` for a vector `φ` of `i^c`. -/
def condOp (i : ι) (φ : ((j : {j : ι // j ≠ i}) → Fin (dims j)) → ℂ) (X : Op dims) :
    Matrix (Fin (dims i)) (Fin (dims i)) ℂ :=
  Matrix.of fun s t => ∑ b, ∑ b', star (φ b) * X (glue1 i s b) (glue1 i t b') * φ b'

/-- The one-site operator `Q_i h́_i P_i` of Claim 3 viewed on site `i`, and the off-diagonal scale
`δ_* := λ_*^{-1}[16Jγ₀ + ḡ(1 + λ_*^{-1})]√q_*` (Eq. (S.89)). -/
def deltaStar (J γ0 gbar qs : ℝ) : ℝ :=
  (1 / Real.sqrt (1 - qs)) * (16 * J * γ0 + gbar * (1 + 1 / Real.sqrt (1 - qs))) * Real.sqrt qs

/-- `F_α(n, m)` of Eq. (S.105): `n^{1/2−α/D} √m` for `α < D/2`, `m^{1−α/D}` for `D/2 ≤ α`. -/
def Fnm (D : ℕ) (α : ℝ) (n m : ℕ) : ℝ :=
  if α < D / 2 then (n : ℝ) ^ ((1 : ℝ) / 2 - α / D) * Real.sqrt m
  else (m : ℝ) ^ (1 - α / D)

/-- `C_{occ,1}` of Eq. (S.106). -/
def Cocc1 (D : ℕ) (α : ℝ) : ℝ :=
  if α < D / 2 then (D : ℝ) ^ ((D : ℝ) / 2 - α)
  else aD' D ^ ((2 * α - D) / (2 * D)) * (2 - 2 * α / D) ^ (-(1 / 2 : ℝ))

/-- `C_{occ,2} := (a_D (1 + log D))^{1/2}` (Eq. (S.106)). -/
def Cocc2 (D : ℕ) : ℝ := Real.sqrt (aD D * (1 + Real.log D))

end CollectivityEntanglement


