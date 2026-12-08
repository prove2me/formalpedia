-- Prove2me | Definitions.hex_ba.hex_53.Def_QMAQCMASpecForr_Purify
-- name    : QMAQCMASpecForr_Purify
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T10:45:00.489479+00:00
-- url     : https://prove2.me/theorems/ba5327e1-a42b-529a-8526-75d53d5f6f86
-- title:
--   The oracle $\mathcal O$, the post-query state $|\psi_{PQ}\rangle$, $|\psi_B\rangle$, function post-query states and $|\tilde\psi_{R,r}\rangle$
-- statement:
--   - $\kappa=1/10$; $e_0(\gamma)=1-e^{-\kappa\gamma}$, $e_1(\gamma)=\sqrt{e^{-\kappa\gamma}(2-e^{-\kappa\gamma})}$ (Definition 12.4).
--   - Registers: $A=\{0,1\}\times\{0,1\}^n\times W$, $U=\bigotimes_y U_y$ (basis $|\bot\rangle,|\top\rangle$ = `false`, `true`), $S$ = $\ell$ bosons. $\tilde Z$, $\tilde X$ on $U_y$; $K_0=\tilde Z$, $K_1=\tilde X$.
--   - Kraus operators $E^{(y)}_x=\sum_S e_x(\gamma^{(S)}_y)|\mathrm{tt}_S\rangle\langle\mathrm{tt}_S|$ (91) and $\mathcal O=\sum_{y,b}|b,y\rangle\langle b,y|\otimes(\tilde Z_{U_y}\otimes E^{(y)}_0+\tilde X_{U_y}\otimes E^{(y)}_1)^b$ (92).
--   - $|\psi_{PQ}\rangle=A\mathcal OA\cdots\mathcal OA|0\rangle_A|\mathrm{init}\rangle_{US}$ with $T$ queries and $T+1$ applications of $A$ (96), $|\mathrm{init}\rangle_{US}=|\mathrm{init}_S\rangle|\bot\rangle^{\otimes2^n}$.
--   - $A_{\mathbf y,\mathbf b}=\prod_{i=T}^1A|b_i,y_i\rangle\langle b_i,y_i|$, $(K_{\mathbf x})_{\mathbf y,\mathbf b}$ (98); $|\psi_B\rangle=\sum_{\mathbf y,\mathbf b}[A_{\mathbf y,\mathbf b}\otimes\sum_{\mathbf x}(K_{\mathbf x})_{\mathbf y,\mathbf b}\otimes B_{\mathbf x,\mathbf y,\mathbf b}]A|0\rangle|\mathrm{init}\rangle$ (171); $|\psi_f\rangle$ for polynomials $f_{\mathbf x}$ in $\tilde G^2_{y^{\mathbf b}_i}$ (118); $|\tilde\psi_{R,r}\rangle$ with factors $\mathrm{Con}_r\,e_{x_i}(\mathrm{Con}_R\tilde G^2_{y^{\mathbf b}_i}\mathrm{Con}_R)\,\mathrm{Con}_r$ (116).
--
--   **Formalization Note** $|\psi_{PQ}\rangle$ is defined by its product form (96); (99) is its expansion. (97) prints $K_x=(\tilde Z^{1-x}+\tilde X^x)$; only the product $\tilde Z^{1-x}\tilde X^x$ makes (97) equal to (92), so $K_0=\tilde Z$, $K_1=\tilde X$. The factors of $(K_{\mathbf x})_{\mathbf y,\mathbf b}$ and of the sandwiched product are ordered as the queries act (first query rightmost), the ordering for which (99) expands (96). $e_x$ of a Hermitian matrix is the continuous functional calculus.
-- source:
--   arXiv:2511.09551v2, eqs. (84)-(99), pp. 52-54; Definitions 12.1, 12.3, 12.4, pp. 59-60; eq. (171), p. 69

import Mathlib
import Definitions.hex_af.hex_0b.Def_QMAQCMASpecForr_Boson
import Definitions.hex_61.hex_ef.Def_QMAQCMASpecForr_QueryModel

set_option autoImplicit false

/-!
The bosonic compressed oracle of Section 11 and the post-query states of Sections 11–13 of
Bostanci, Haferkamp, Nirkhe, Zhandry, *Separating QMA from QCMA with a classical oracle*
(arXiv:2511.09551v2, pp. 51–60): the registers `A` (query register `|b, y⟩` and workspace),
`U = ⊗_y U_y` and `S` (`ℓ` bosons), the isometries `𝒱₁` (86) and `𝒱₂` (87), the Kraus operators
`E^{(y)}_0, E^{(y)}_1` (91), the oracle `𝒪` (92), the post-query state `|ψ_PQ⟩` (96), the
operator families `A_{𝐲,𝐛}` and `(K_𝐱)_{𝐲,𝐛}` (98), the states `|ψ_B⟩` (171), `|ψ_f⟩` (118) and the
sandwiched state `|ψ̃_{R,r}⟩` (116), and the functions `e₀, e₁` (Definition 12.4).

The qubit `U_y` has basis `{|⊥⟩, |⊤⟩}` = `{false, true}`; the truth table bit `U(y)` of (87) is
the same computational basis (`|0⟩ = false`, `|1⟩ = true`), so a basis state of `U` is a function
`{0,1}^n → Bool`. `κ = 1/10` throughout Parts III–V (p. 38).
-/

namespace QMAQCMASpecForr

open scoped BigOperators
open Matrix Classical

/-- `κ = 1/10`, fixed for Parts III–V (p. 38). -/
noncomputable def kappa : ℝ := 1 / 10

/-- `e₀(γ) = 1 − e^{−κγ}` (eq. (119a)). -/
noncomputable def e0 (γ : ℝ) : ℝ := 1 - Real.exp (-kappa * γ)

/-- `e₁(γ) = √(e^{−κγ}(2 − e^{−κγ}))` (eq. (119b)). -/
noncomputable def e1 (γ : ℝ) : ℝ := Real.sqrt (Real.exp (-kappa * γ) * (2 - Real.exp (-kappa * γ)))

/-- `e_x` for `x ∈ {0,1}` (`false = 0`, `true = 1`). -/
noncomputable def eFun (x : Bool) : ℝ → ℝ := if x then e1 else e0

/-- Basis states of the `U` register `⊗_{y ∈ {0,1}^n} U_y`. -/
abbrev UT (n : ℕ) : Type := Cube n → Bool

/-- `Z̃` on `U_y`: `|⊥⟩⟨⊥| − |⊤⟩⟨⊤|`. -/
noncomputable def Zt {n : ℕ} (y : Cube n) : Matrix (UT n) (UT n) ℂ :=
  Matrix.diagonal fun u => if u y then -1 else 1

/-- `X̃` on `U_y`: `|⊤⟩⟨⊥| + |⊥⟩⟨⊤|`. -/
noncomputable def Xt {n : ℕ} (y : Cube n) : Matrix (UT n) (UT n) ℂ :=
  fun u u' => if u = Function.update u' y (!(u' y)) then 1 else 0

/-- `K_x = Z̃` for `x = 0` and `X̃` for `x = 1` (eq. (97)). -/
noncomputable def Kop {n : ℕ} (x : Bool) (y : Cube n) : Matrix (UT n) (UT n) ℂ :=
  if x then Xt y else Zt y

/-- The Kraus operator `E^{(y)}_0 = ∑_S (1 − e^{−κγ^{(S)}_y}) |tt_S⟩⟨tt_S|` (eq. (91)). -/
noncomputable def E0 {n ℓ : ℕ} (y : Cube n) : Matrix (Fock n ℓ) (Fock n ℓ) ℂ :=
  diagPos fun s => (e0 (gammaS s y) : ℂ)

/-- The Kraus operator `E^{(y)}_1 = ∑_S √(e^{−κγ^{(S)}_y}(2 − e^{−κγ^{(S)}_y})) |tt_S⟩⟨tt_S|`
(eq. (91)). -/
noncomputable def E1 {n ℓ : ℕ} (y : Cube n) : Matrix (Fock n ℓ) (Fock n ℓ) ℂ :=
  diagPos fun s => (e1 (gammaS s y) : ℂ)

/-- The full register `A ⊗ U ⊗ S` for an algorithm with workspace `W` and `ℓ` bosons. -/
abbrev Full (n ℓ : ℕ) (W : Type) : Type := Reg n W × UT n × Fock n ℓ

/-- An operator on `A`, acting as `A ⊗ id_{US}`. -/
noncomputable def liftA {n ℓ : ℕ} {W : Type} [Fintype W] [DecidableEq W] (M : Matrix (Reg n W) (Reg n W) ℂ) :
    Matrix (Full n ℓ W) (Full n ℓ W) ℂ :=
  Matrix.kroneckerMap (· * ·) M (1 : Matrix (UT n × Fock n ℓ) (UT n × Fock n ℓ) ℂ)

/-- The oracle `𝒪 = ∑_{y,b} |b, y⟩⟨b, y|_A ⊗ (Z̃_{U_y} ⊗ E^{(y)}_0 + X̃_{U_y} ⊗ E^{(y)}_1)^b`
(eq. (92)) on `A ⊗ U ⊗ S` (identity on the workspace). -/
noncomputable def oracleO {n ℓ : ℕ} {W : Type} [Fintype W] [DecidableEq W] :
    Matrix (Full n ℓ W) (Full n ℓ W) ℂ :=
  fun p p' => if p.1 = p'.1 then
    (if p.1.1 then
      (Matrix.kroneckerMap (· * ·) (Zt p.1.2.1) (E0 (ℓ := ℓ) p.1.2.1) +
        Matrix.kroneckerMap (· * ·) (Xt p.1.2.1) (E1 (ℓ := ℓ) p.1.2.1)) p.2 p'.2
     else if p.2 = p'.2 then 1 else 0)
    else 0

/-- `|0⟩_A |init⟩_{US}`: `A` in `|0, 0^n⟩|0…0⟩`, `U` in `|⊥⟩^{⊗2^n}` and `S` in `|init_S⟩`
(eqs. (84)–(85)). -/
noncomputable def initFull {n ℓ : ℕ} {W : Type} [Inhabited W] : Full n ℓ W → ℂ :=
  fun p => if p.1 = (false, zeroC n, default) ∧ p.2.1 = (fun _ => false) then initS n ℓ p.2.2
    else 0

/-- The purified post-query state `|ψ_PQ⟩ = A 𝒪 A 𝒪 ⋯ 𝒪 A |0⟩_A |init⟩_{US}` with `T` queries
and `T + 1` applications of `A` (eq. (96): the unitary `A` acts first and last; eq. (99) is its
expansion, `A_{𝐲,𝐛} = A P_T ⋯ A P_1` followed by the initial `A`). -/
noncomputable def psiPQ {n ℓ : ℕ} {W : Type} [Fintype W] [DecidableEq W] [Inhabited W]
    (A : Matrix (Reg n W) (Reg n W) ℂ) (T : ℕ) : Full n ℓ W → ℂ :=
  (liftA A * (oracleO * liftA A) ^ T) *ᵥ initFull

/-- The projector `|b, y⟩⟨b, y|` on the query register of `A`. -/
noncomputable def projBY {n : ℕ} {W : Type} [Fintype W] [DecidableEq W] (b : Bool) (y : Cube n) :
    Matrix (Reg n W) (Reg n W) ℂ :=
  Matrix.diagonal fun r => if r.1 = b ∧ r.2.1 = y then 1 else 0

/-- `|𝐛| = ∑_i b_i`. -/
def bcount {T : ℕ} (b : Fin T → Bool) : ℕ := (Finset.univ.filter fun i => b i = true).card

/-- The increasing enumeration of the positions `i` with `b_i = 1`. -/
def bpos {T : ℕ} (b : Fin T → Bool) : Fin (bcount b) → Fin T :=
  fun i => (Finset.univ.filter fun i => b i = true).orderEmbOfFin rfl i

/-- `𝐲^𝐛 = (y_i : b_i = 1)`, an ordered tuple of length `|𝐛|` (p. 54). -/
def ysub {n T : ℕ} (y : Fin T → Cube n) (b : Fin T → Bool) : Fin (bcount b) → Cube n :=
  fun i => y (bpos b i)

/-- `A_{𝐲,𝐛} = ∏_{i=T}^{1} A · |b_i, y_i⟩⟨b_i, y_i|` (eq. (98)): `A P_T A P_{T−1} ⋯ A P_1`. -/
noncomputable def Ayb {n T : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (A : Matrix (Reg n W) (Reg n W) ℂ) (y : Fin T → Cube n) (b : Fin T → Bool) :
    Matrix (Reg n W) (Reg n W) ℂ :=
  ((List.finRange T).reverse.map fun i => A * projBY (b i) (y i)).prod

/-- `(K_𝐱)_{𝐲,𝐛}`: the product of the `K_{x_i}` acting on `U_{y^𝐛_i}`, `i = 1, …, |𝐛|`, ordered as
the queries act (the factor of the first query rightmost), eq. (98). -/
noncomputable def Kxyb {n T : ℕ} (y : Fin T → Cube n) (b : Fin T → Bool)
    (x : Fin (bcount b) → Bool) : Matrix (UT n) (UT n) ℂ :=
  ((List.finRange (bcount b)).reverse.map fun i => Kop (x i) (ysub y b i)).prod

/-- A family `B_{𝐱,𝐲,𝐛}` of operators on the `S` register (Lemma 12.14). -/
abbrev SFamily (n ℓ T : ℕ) : Type :=
  (y : Fin T → Cube n) → (b : Fin T → Bool) → (Fin (bcount b) → Bool) →
    Matrix (Fock n ℓ) (Fock n ℓ) ℂ

/-- `|ψ_B⟩ = ∑_{𝐲,𝐛} [(A_{𝐲,𝐛})_A ⊗ (∑_𝐱 (K_𝐱)_{𝐲,𝐛} ⊗ B_{𝐱,𝐲,𝐛})] A|0⟩_A |init⟩_{US}`
(eq. (171)). -/
noncomputable def psiB {n ℓ T : ℕ} {W : Type} [Fintype W] [DecidableEq W] [Inhabited W]
    (A : Matrix (Reg n W) (Reg n W) ℂ) (B : SFamily n ℓ T) : Full n ℓ W → ℂ :=
  (∑ y : Fin T → Cube n, ∑ b : Fin T → Bool, ∑ x : Fin (bcount b) → Bool,
    Matrix.kroneckerMap (· * ·) (Ayb A y b)
      (Matrix.kroneckerMap (· * ·) (Kxyb y b x) (B y b x))) *ᵥ (liftA A *ᵥ initFull)

/-- `G̃²_y`. -/
noncomputable def Gt2 {n ℓ : ℕ} (y : Cube n) : Matrix (Fock n ℓ) (Fock n ℓ) ℂ :=
  Gt (ℓ := ℓ) y * Gt (ℓ := ℓ) y

/-- Evaluation of a multivariate polynomial at operators `W₁, …, W_k`:
`∑_m c_m W₁^{m₁} ⋯ W_k^{m_k}` (for pairwise commuting `W_i` the order is immaterial). -/
noncomputable def mvEvalOps {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (p : MvPolynomial (Fin k) ℝ) (W : Fin k → Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ m ∈ p.support, ((p.coeff m : ℝ) : ℂ) • ((List.finRange k).map fun i => W i ^ m i).prod

/-- The **function post-query state** `|ψ_f⟩` (Definition 12.3, eq. (118)) for a family of
polynomials `f_𝐱` (`𝐱 ∈ {0,1}^{|𝐛|}`) evaluated at `G̃²_{y^𝐛_1}, …, G̃²_{y^𝐛_{|𝐛|}}`. -/
noncomputable def psiPoly {n ℓ T : ℕ} {W : Type} [Fintype W] [DecidableEq W] [Inhabited W]
    (A : Matrix (Reg n W) (Reg n W) ℂ)
    (P : (k : ℕ) → (Fin k → Bool) → MvPolynomial (Fin k) ℝ) : Full n ℓ W → ℂ :=
  psiB (T := T) A fun y b x => mvEvalOps (P (bcount b) x) fun i => Gt2 (ℓ := ℓ) (ysub y b i)

/-- The **`(R, r)`-sandwiched state** `|ψ̃_{R,r}⟩` (Definition 12.1, eq. (116)): each factor is
`Con_r · e_{x_i}(Con_R · G̃²_{y^𝐛_i} · Con_R) · Con_r` (`e_x` applied by the functional calculus of
the Hermitian matrix), the factors ordered as the queries act. -/
noncomputable def psiTilde {n ℓ T : ℕ} {W : Type} [Fintype W] [DecidableEq W] [Inhabited W]
    (A : Matrix (Reg n W) (Reg n W) ℂ) (R r : ℝ) : Full n ℓ W → ℂ :=
  psiB (T := T) A fun y b x =>
    ((List.finRange (bcount b)).reverse.map fun i =>
      Con r * cfc (eFun (x i)) (Con R * Gt2 (ℓ := ℓ) (ysub y b i) * Con R) * Con r).prod

end QMAQCMASpecForr


