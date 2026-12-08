-- Prove2me | Definitions.hex_c0.hex_20.Def_FermiLindbladLearn_Basic
-- name    : FermiLindbladLearn_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:36:50.49902+00:00
-- url     : https://prove2.me/theorems/c0207a51-23c8-56df-9097-e2558713dba9
-- title:
--   Majorana basis $\Gamma_A$, parity, fermionic supports, superoperators, fermionic extension, dressing $J_\eta$, $\Lambda_{C,D}$, $\chi^{[R]}$, $s_R$
-- statement:
--   The CAR layer of the mission. The $m$-mode Fock space (dimension $d=2^m$, both parity sectors) is the published Jordan–Wigner register `FermiCap.Gaussian.Qubits m`, with the published Majoranas $\gamma_a$ ($a\in[2m]$, 0-indexed: mode $j$ carries $\gamma_{2j},\gamma_{2j+1}$, the paper's $\gamma_{2j-1},\gamma_{2j}$). It defines the monomials $\Gamma_A=i^{|A|(|A|-1)/2}\gamma_{\alpha_1}\cdots\gamma_{\alpha_{|A|}}$ (4), the parity $\pi(A)$ (6), $\Pi$ (7), even and parity-homogeneous operators, $\mathcal M(e)$, $q_j(A)$ (8), $\mathrm{supp}_f$ (9)–(10), the local algebras $A_e$, the occupation parities $Z_j$ and the number operator, the operator norm, the Majorana-superoperator coefficients $\chi_{A,B}$ of (16), the Hilbert–Schmidt adjoint and the induced norms $\|\cdot\|_{2\to2}$, $\|\cdot\|_{1\to1}$, parity covariance, channels and Lindbladians (generators of CPTP semigroups), the fermionic extension (22) by idle modes appended after the system, the dressing map $J_\eta$ (23) with the marker Majorana $\eta$ of one appended mode, the dressed entries $\Lambda_{C,D}$ (25), the curves $M^\eta_{C,D}(t)$ (40), the states $\rho^\pm_D$ (41), the abstract $|R|$-mode CAR algebra with inherited Majorana order and its trace $\mathrm{tr}_R$, the restricted dressed array $\chi^{[R]}$ (30) (for any array of dressed entries), $\nu$, $\omega$ (31) and $s_R$ (33), and fermionic Gaussian unitaries and occupation-string states (Appendix F.1).
--
--   **Formalization Note** Superoperators are the published matrices `LindbladTolerant.Testing.Super` with `applySuper`, the published `diamond`, `IsCP` and `evolution L t = exp(tL)`; traces are unnormalized. $\chi_{A,B}$ is the coordinate along the orthonormal basis $\Gamma_A(\cdot)\Gamma_B$ of the normalized Frobenius inner product, which is the unique expansion (16). Every statement of the mission is invariant under the choice of $2^m$-dimensional CAR representation.
-- source:
--   Möbus, Stilck França, Rouzé, Learning Local Fermionic Lindbladians under Parity Superselection, arXiv:2610.00448v1, Section 3.1, eqs. (2)–(10), pp. 5–6; eqs. (16), (21), p. 7; eqs. (22)–(25), pp. 8–9; eqs. (30)–(33), p. 11; eqs. (40)–(41), p. 13; Appendix F.1, p. 46

import Mathlib
import Definitions.hex_38.hex_9c.Def_FermiCap_Gaussian_Majorana
import Definitions.hex_3e.hex_e8.Def_LindbladTolerant_Testing_matrix_model

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder

/-!
# Majorana basis, parity, fermionic supports and superoperators

Möbus, Stilck França, Rouzé, *Learning Local Fermionic Lindbladians under Parity Superselection*,
arXiv:2610.00448v1, Section 3.1 (eqs. (2)–(10), pp. 5–6), Section 3.2 (eqs. (16), (21), p. 7),
Section 4.1 (eqs. (22)–(25), pp. 8–9), Section 4.3 (eqs. (30)–(33), p. 11), Section 5.1
(eqs. (40)–(41), p. 13).

The `m`-mode Fock space is represented by the published Jordan–Wigner register
`FermiCap.Gaussian.Qubits m = Fin m → Fin 2` (occupation strings, dimension `d = 2^m`), with the
published Jordan–Wigner Majoranas `FermiCap.Gaussian.majorana m a`, `a : Fin (2m)`. Labels are
0-indexed: mode `j : Fin m` carries the Majoranas `2j` and `2j+1` (the paper's `γ_{2j−1}, γ_{2j}`
for the 1-indexed mode `j`). Superoperators are the published matrices
`LindbladTolerant.Testing.Super I I` acting by `applySuper`, with the published diamond norm,
complete positivity and semigroup `evolution L t = exp(tL)`. All traces are unnormalized.
-/

noncomputable section

namespace FermiLindbladLearn

open LindbladTolerant.Testing

/-- Occupation basis of the `m`-mode Fock space, `d = 2^m` (both parity sectors). -/
abbrev Fock (m : ℕ) : Type := FermiCap.Gaussian.Qubits m

/-- Operators on the `m`-mode Fock space. -/
abbrev MOp (m : ℕ) : Type := Matrix (Fock m) (Fock m) ℂ

/-- Linear maps (superoperators) on the `m`-mode operator algebra. -/
abbrev SOp (m : ℕ) : Type := Super (Fock m) (Fock m)

/-- Majorana label sets `A ⊆ [2m]`. -/
abbrev Lab (m : ℕ) : Type := Finset (Fin (2 * m))

/-- The Majorana operator `γ_a` (Jordan–Wigner), eq. (2). -/
def gam (m : ℕ) (a : Fin (2 * m)) : MOp m := FermiCap.Gaussian.majorana m a

/-- The Majorana monomial `Γ_A = i^{|A|(|A|−1)/2} γ_{α₁} ⋯ γ_{α_|A|}` with `α₁ < ⋯ < α_|A|`,
`Γ_∅ = 1`, eq. (4). -/
def Gam (m : ℕ) (A : Lab m) : MOp m :=
  (Complex.I ^ (A.card * (A.card - 1) / 2)) •
    FermiCap.Gaussian.monomial m (fun p => decide (p ∈ A))

/-- The parity `π(A) = |A| mod 2`, eq. (6). -/
def par {m : ℕ} (A : Lab m) : ℕ := A.card % 2

/-- The mode carrying the Majorana label `a`. -/
def modeOf {m : ℕ} (a : Fin (2 * m)) : Fin m := ⟨a.val / 2, by have := a.isLt; omega⟩

/-- `ℳ(e) = {2j−1, 2j : j ∈ e}`, eq. (8). -/
def Mset {m : ℕ} (e : Finset (Fin m)) : Lab m := Finset.univ.filter (fun a => modeOf a ∈ e)

/-- The local Majorana parity `q_j(A) = |A ∩ {2j−1, 2j}| mod 2`, eq. (8). -/
def qj {m : ℕ} (j : Fin m) (A : Lab m) : ℕ := (A.filter (fun a => modeOf a = j)).card % 2

/-- The fermionic support `supp_f(A) = {j : A ∩ {2j−1, 2j} ≠ ∅}`, eq. (9). -/
def suppF {m : ℕ} (A : Lab m) : Finset (Fin m) := A.image modeOf

/-- The combined fermionic support `supp_f(A, B) = supp_f(A) ∪ supp_f(B)`, eq. (10). -/
def suppF2 {m : ℕ} (A B : Lab m) : Finset (Fin m) := suppF A ∪ suppF B

/-- The total parity `Π = (−1)^N = (−i)^m γ₁⋯γ_{2m}`, eq. (7); in the Jordan–Wigner register this
is the published `Z ⊗ ⋯ ⊗ Z`. -/
def parityOp (m : ℕ) : MOp m := FermiCap.Gaussian.parity m

/-- `X` is even: `Π X Π = X` (Section 3.1, p. 6). -/
def IsEven {m : ℕ} (X : MOp m) : Prop := parityOp m * X * parityOp m = X

/-- `X` is parity homogeneous of parity `q ∈ {0,1}`: `Π X Π = (−1)^q X`. -/
def HasParity {m : ℕ} (q : ℕ) (X : MOp m) : Prop :=
  parityOp m * X * parityOp m = ((-1 : ℂ) ^ q) • X

/-- `X ∈ A_e = span{Γ_A : A ⊆ ℳ(e)}`: `X` is supported on the mode set `e` (fermionic support,
Section 3.1, p. 6). -/
def InAlg {m : ℕ} (e : Finset (Fin m)) (X : MOp m) : Prop :=
  X ∈ Submodule.span ℂ (Gam m '' {A : Lab m | A ⊆ Mset e})

/-- The occupation parity `Z_j = −i γ_{2j−1} γ_{2j} = 1 − 2n_j` of mode `j` (eqs. (3), (119)). -/
def Zop (m : ℕ) (j : Fin m) : MOp m :=
  (-Complex.I) • (gam m ⟨2 * j.val, by omega⟩ * gam m ⟨2 * j.val + 1, by omega⟩)

/-- The particle number `N = Σ_j n_j`, `n_j = (1 − Z_j)/2` (eq. (3)). -/
def numberOp (m : ℕ) : MOp m := ∑ j : Fin m, (1 / 2 : ℂ) • (1 - Zop m j)

/-- The operator norm (largest singular value) of a square complex matrix. -/
def opNorm {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) : ℝ :=
  @Norm.norm _ (Matrix.instL2OpNormedAddCommGroup (m := ι) (n := ι) (𝕜 := ℂ)).toNorm X

/-- The unnormalized Hilbert–Schmidt norm `‖X‖₂ = tr[X†X]^{1/2}` (p. 7), the published `hsNorm`. -/
abbrev hs2 {m : ℕ} (X : MOp m) : ℝ := hsNorm X

/-! ## Superoperators -/

/-- The superoperator `X ↦ Y X Z`. -/
abbrev lr {m : ℕ} (Y Z : MOp m) : SOp m := leftRight Y Z

/-- Application of a superoperator. -/
abbrev app {m : ℕ} (L : SOp m) (X : MOp m) : MOp m := applySuper L X

/-- The Majorana-superoperator coefficient `χ_{A,B}` of the unique expansion
`L = Σ_{A,B ⊆ [2m]} χ_{A,B} Γ_A(·)Γ_B`, eq. (16): the coordinate of `L` along the orthonormal
basis element `Γ_A(·)Γ_B` for the normalized Frobenius inner product. -/
def chi {m : ℕ} (L : SOp m) (A B : Lab m) : ℂ := frobeniusInner (lr (Gam m A) (Gam m B)) L

/-- The Hilbert–Schmidt adjoint `L†` of a superoperator (`tr[Y† L(X)] = tr[(L†Y)† X]`, p. 7); in
the matrix representation it is the conjugate transpose. -/
def adjHS {m : ℕ} (L : SOp m) : SOp m := Lᴴ

/-- The induced Hilbert–Schmidt norm `‖T‖_{2→2} = sup_{X ≠ 0} ‖T(X)‖₂ / ‖X‖₂` (p. 7). The set is
nonempty and bounded (finite dimension). -/
def norm22 {m : ℕ} (L : SOp m) : ℝ :=
  sSup {r : ℝ | ∃ X : MOp m, X ≠ 0 ∧ r = hsNorm (app L X) / hsNorm X}

/-- The operator norm induced by the trace norm, `‖T‖_{1→1} = sup_{X ≠ 0} ‖T(X)‖₁/‖X‖₁`. -/
def norm11 {m : ℕ} (L : SOp m) : ℝ :=
  sSup {r : ℝ | ∃ X : MOp m, X ≠ 0 ∧
    r = QAlgorithms.traceNorm (app L X) / QAlgorithms.traceNorm X}

/-- Parity covariance `T(Π X Π) = Π T(X) Π` for every operator `X` (p. 6). -/
def IsParityCov {m : ℕ} (L : SOp m) : Prop :=
  ∀ X : MOp m, app L (parityOp m * X * parityOp m) = parityOp m * app L X * parityOp m

/-- Trace preservation. -/
def IsTP {m : ℕ} (Φ : SOp m) : Prop := ∀ X : MOp m, (app Φ X).trace = X.trace

/-- A quantum channel: completely positive (published `IsCP`, every finite ancilla) and trace
preserving. -/
def IsChannel {m : ℕ} (Φ : SOp m) : Prop := IsCP Φ ∧ IsTP Φ

/-- A Lindbladian (GKSL generator): `e^{tL}` is a channel for every `t ≥ 0`. -/
def IsLindbladian {m : ℕ} (L : SOp m) : Prop := ∀ t : ℝ, 0 ≤ t → IsChannel (evolution L t)

/-- The Heisenberg-picture semigroup `e^{tL†} = (e^{tL})†`. -/
def heis {m : ℕ} (L : SOp m) (t : ℝ) : SOp m := adjHS (evolution L t)

/-! ## Fermionic extension by idle modes (eq. (22)) -/

/-- Labels of the first `m` modes inside the `(m+n)`-mode system: the appended modes are ordered
after the system. -/
def embedLab (m n : ℕ) (A : Lab m) : Lab (m + n) :=
  A.map ⟨fun a => ⟨a.val, by have := a.isLt; omega⟩, fun a b h => by
    simpa [Fin.ext_iff] using h⟩

/-- The fermionic extension `L_ext(X) = Σ_{A,B} χ_{A,B} Γ_A X Γ_B` of a system map to the enlarged
CAR algebra with `n` idle modes appended after the system, eq. (22). -/
def ext {m : ℕ} (n : ℕ) (L : SOp m) : SOp (m + n) :=
  ∑ A : Lab m, ∑ B : Lab m,
    chi L A B • lr (Gam (m + n) (embedLab m n A)) (Gam (m + n) (embedLab m n B))

/-! ## Parity dressing with one idle marker (eqs. (23)–(25), (40)–(41)) -/

/-- The Majorana `η` of the appended marker mode (the first Majorana of mode `m`). -/
def etaLab (m : ℕ) : Fin (2 * (m + 1)) := ⟨2 * m, by omega⟩

/-- The second Majorana `η'` of the appended marker mode. -/
def etaLab' (m : ℕ) : Fin (2 * (m + 1)) := ⟨2 * m + 1, by omega⟩

/-- The dressing map `J_η(Γ_A) = Γ_A` if `π(A) = 0`, `i Γ_A η` if `π(A) = 1`, eq. (23), on the
system plus one marker mode. -/
def Jeta {m : ℕ} (A : Lab m) : MOp (m + 1) :=
  if par A = 0 then Gam (m + 1) (embedLab m 1 A)
  else Complex.I • (Gam (m + 1) (embedLab m 1 A) * gam (m + 1) (etaLab m))

/-- The dressed transfer entries `Λ_{C,D} = (2d)^{−1} tr[J_η(Γ_C) L_ext(J_η(Γ_D))]`, eq. (25). -/
def Lam {m : ℕ} (L : SOp m) (C D : Lab m) : ℂ :=
  ((2 : ℂ) ^ (m + 1))⁻¹ * (Jeta C * app (ext 1 L) (Jeta D)).trace

/-- The dressed transfer curve `M^η_{C,D}(t) = d_ext^{−1} tr[J_η(Γ_C) Φ^ext_t(J_η(Γ_D))]`,
`Φ^ext_t = e^{t L_ext}`, eq. (40). -/
def Mcurve {m : ℕ} (L : SOp m) (t : ℝ) (C D : Lab m) : ℂ :=
  ((2 : ℂ) ^ (m + 1))⁻¹ * (Jeta C * app (evolution (ext 1 L) t) (Jeta D)).trace

/-- The physical even states `ρ^±_D = (1 ± J_η(Γ_D))/d_ext`, eq. (41) (`pos = true` is `+`). -/
def rhoPM {m : ℕ} (pos : Bool) (D : Lab m) : MOp (m + 1) :=
  ((2 : ℂ) ^ (m + 1))⁻¹ • (1 + (if pos then (1 : ℂ) else -1) • Jeta D)

/-! ## The abstract `|R|`-mode CAR algebra and the signs `ω`, `s_R` (eqs. (30)–(33)) -/

/-- The Majorana label of the `|R|`-mode algebra corresponding to `b`: its Majoranas are ordered
as the subsequence of `γ₁ < ⋯ < γ_{2m}` carried by the modes of `R`. -/
def liftLab {m : ℕ} (R : Finset (Fin m)) (b : Fin (2 * R.card)) : Fin (2 * m) :=
  ⟨2 * (R.orderEmbOfFin rfl ⟨b.val / 2, by have := b.isLt; omega⟩).val + b.val % 2, by
    have := (R.orderEmbOfFin rfl ⟨b.val / 2, by have := b.isLt; omega⟩).isLt
    omega⟩

/-- The relabelling of a label set `A ⊆ ℳ(R)` into the abstract `|R|`-mode algebra. -/
def relabel {m : ℕ} (R : Finset (Fin m)) (A : Lab m) : Lab R.card :=
  Finset.univ.filter (fun b => liftLab R b ∈ A)

/-- `Γ_A` for `A ⊆ ℳ(R)` as a monomial of the abstract `|R|`-mode CAR algebra. -/
def GamR {m : ℕ} (R : Finset (Fin m)) (A : Lab m) : MOp R.card := Gam R.card (relabel R A)

/-- `tr_R[Γ_C Γ_B Γ_D Γ_A]`, the trace in the abstract `|R|`-mode CAR algebra (p. 11). -/
def trR {m : ℕ} (R : Finset (Fin m)) (C B D A : Lab m) : ℂ :=
  (GamR R C * GamR R B * GamR R D * GamR R A).trace

/-- The restricted dressed coefficient array, eq. (30), computed from an array `Λ` of dressed
entries (the exact `Λ` of eq. (25), or estimates of it):
`χ^{[R]}_{A,B} = d_R^{−3} Σ_{C,D ⊆ ℳ(R)} (−1)^{π(D)π(B)} Λ_{C,D} tr_R[Γ_C Γ_B Γ_D Γ_A]`,
`d_R = 2^{|R|}`. -/
def chiR {m : ℕ} (Λ : Lab m → Lab m → ℂ) (R : Finset (Fin m)) (A B : Lab m) : ℂ :=
  (((2 : ℂ) ^ R.card) ^ 3)⁻¹ *
    ∑ C ∈ (Mset R).powerset, ∑ D ∈ (Mset R).powerset,
      (-1 : ℂ) ^ (par D * par B) * Λ C D * trR R C B D A

/-- `ν(A, E) = #{(a, e) ∈ A × E : e < a}`, eq. (31). -/
def nuCount {m : ℕ} (A E : Lab m) : ℕ := ((A ×ˢ E).filter (fun p => p.2 < p.1)).card

/-- `ω(A, E) = (−1)^{ν(A,E)} i^{|A||E|}`, eq. (31). -/
def omegaSgn {m : ℕ} (A E : Lab m) : ℂ := (-1 : ℂ) ^ nuCount A E * Complex.I ^ (A.card * E.card)

/-- `s_R(A, B; E) = ω(A, E) ω(B, E) (−1)^{π(E)π(B)}`, eq. (33). -/
def sR {m : ℕ} (A B E : Lab m) : ℂ := omegaSgn A E * omegaSgn B E * (-1 : ℂ) ^ (par E * par B)

/-! ## Local fermionic Gaussian access (Appendix F.1) -/

/-- `U` is a fermionic Gaussian unitary on the mode set `S`: `U` is unitary and
`U γ_a U† = Σ_b O_{ab} γ_b` for a real orthogonal `O` of determinant one acting on the labels
`ℳ(S)` and as the identity on all other labels (Appendix F.1, p. 46). -/
def IsGaussianOn {m : ℕ} (S : Finset (Fin m)) (U : MOp m) : Prop :=
  U ∈ Matrix.unitaryGroup (Fock m) ℂ ∧
  ∃ O : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ,
    O ∈ Matrix.specialOrthogonalGroup (Fin (2 * m)) ℝ ∧
    (∀ a b, (a ∉ Mset S ∨ b ∉ Mset S) → O a b = if a = b then 1 else 0) ∧
    ∀ a, U * gam m a * Uᴴ = ∑ b, ((O a b : ℝ) : ℂ) • gam m b

/-- The occupation-string state on the modes `S` with classical probabilities `p`, maximally mixed
on all other modes: `Σ_ν p_ν |ν⟩⟨ν|_S ⊗ 2^{−(m−|S|)} 1`, written with the projectors
`(1 ± Z_j)/2` (Appendix F.1). The string `ν` assigns `true` (occupied) or `false` to each mode of
`S`. -/
def occState {m : ℕ} (S : Finset (Fin m)) (p : (S → Bool) → ℝ) : MOp m :=
  ((2 : ℂ) ^ (m - S.card))⁻¹ •
    ∑ ν : S → Bool, ((p ν : ℝ) : ℂ) •
      ((Finset.univ : Finset S).toList.map
        (fun j => (1 / 2 : ℂ) • (1 + (if ν j then (-1 : ℂ) else 1) • Zop m j.1))).prod

end FermiLindbladLearn


