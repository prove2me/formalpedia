-- Prove2me | Definitions.hex_1d.hex_1d.Def_GaussFlowTest_Boson
-- name    : GaussFlowTest_Boson
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:25:31.566093+00:00
-- url     : https://prove2.me/theorems/1d1d668c-67b6-5905-8cb2-117bd9a3f15f
-- title:
--   Bosons: Bargmann functions, copy rotations, $P_{G_0,q}$, $P_{C,q}$, $P_{G,q}$, $P_{\mathrm{diff},4}$, $\tilde P$, $Z$, $T_{\mathrm{tet}}$, homogeneous Gaussian unitaries, displacements
-- statement:
--   On $F_n=\ell^2(\mathrm{Fin}\,n\to\mathbb N)$ and $F_n^{\otimes q}=\ell^2(\mathrm{Fin}\,q\to\mathrm{Fin}\,n\to\mathbb N)$:
--   - `bargmann f z` $=\sum_\alpha f_\alpha z^\alpha/\sqrt{\alpha!}$ (Definition F.1); `bargmannQ` (one group of variables per copy), `bargmannJ` (two copies of joint sum ⊗ difference states); `bvac`, `bket`.
--   - `IsCopyRot O F G`: $G=\Gamma(I_n\otimes O)F$, i.e. $G(z)=F(zO)$ ($z^{(i)}\mapsto\sum_jO_{j,i}z^{(j)}$, (F.14), (D.105)); `rotFixed n q 𝒢`: vectors fixed by all $O\in\mathcal G$ (range of the Haar average (F.11)).
--   - `testG0q n q` ($SO(q)$), `testGq n q` ($O\in SO(q)$ with $Ou=u$; for $q=3$ (F.64)), `testCq n q` (relative modes in vacuum: annihilated by every $a_{\mu,i}-a_{\mu,j}$), `testDiff4 n` (rotations of the plane spanned by $(1,-1,0,0)$, $(0,0,1,-1)$), `Rdiff4` $=R_{\mathrm{diff},4}$ (F.50).
--   - `IsBSOutput ψ Ξ`: $\Xi=B\psi^{\otimes2}$ (F.23), (F.48); `testJoint n` $=\tilde P=I_+^{\otimes2}\otimes P_{G_0,2}$; `jointZ n` $=Z=\{\chi\otimes g:\|\chi\|=1,g\in G_0\}$ (F.51).
--   - `Ttet n` $=\frac14\sum_i\hat P_i$, `Pall n` $=P_{G,4}$ (Section F 4 b).
--   - `HomGauss n`: unitaries with $Ua_j=\frac1{\sqrt2}\sum_m(S_{jm}+iS_{n+j,m})v_mU$ on finite-photon vectors, $S\in Sp(2n,\mathbb R)$ (homogeneous Gaussian unitaries, up to phase); `IsDisplacement α f g`: $g(z)=e^{-\|\alpha\|^2/2+\alpha^Tz}f(z-\bar\alpha)$ (F.39); `IsCoherentVec`, `IsTensorPowOp` ($U^{\otimes q}$), `IsKPhoton`, `FinSupp`.
--
--   **Formalization Note** $G$, $G_0$, $C$ are the published `GaussTesting.Gb`, `Gb0`, `Coh` (all phases, no energy bound). Haar averages of copy rotations are the projectors onto the fixed vectors ((C.10), (F.12)); Bargmann functions determine vectors (p. 67). No photon-number cutoff anywhere.
-- source:
--   arXiv:2609.40270v1, Definition F.1, p. 66; Eqs. (F.10)-(F.16), (F.23)-(F.25), pp. 68-69; Definition D.8 (iii)-(iv), pp. 34-35; Lemma F.8 and (F.39), p. 71; Eqs. (F.48)-(F.51), pp. 73-74; Eqs. (F.64)-(F.65), p. 75

import Definitions.hex_17.hex_97.Def_GaussTesting_Gb
import Definitions.hex_af.hex_7a.Def_GaussTesting_Gb0
import Definitions.hex_cd.hex_d2.Def_GaussTesting_Coh
import Definitions.hex_e3.hex_c6.Def_GaussFlowTest_Basic

/-!
# Bosons: Bargmann functions, copy rotations, the bosonic tests, Gaussian unitaries and displacements

Yaghubi Rad, Puig, Hassanandani, Coffman, Eisert, Bravo-Prieto, Mele, arXiv:2609.40270v1,
Section C 5 b (Eqs. (C.22)-(C.23), p. 20), Definition F.1 (p. 66) and its properties (p. 67),
Eqs. (F.10)-(F.12), (F.14)-(F.16), (F.23)-(F.25) (pp. 68-69), Definition D.8 (iii)-(iv) (pp. 34-35),
Lemma F.8 and (F.39) (p. 71), Section F 4 a (Eqs. (F.48)-(F.51), pp. 73-74), Section F 4 b
(Eqs. (F.64)-(F.65), p. 75).

**Formalization Note.**
* `F_n = ℓ²(ℕⁿ)` is `ℓ²(Fin n → ℕ)` with the number basis `|α⟩`; `q` copies are
  `ℓ²(Fin q → Fin n → ℕ)` (copy `a`, physical mode `µ`: occupation `x a µ`). No photon-number cutoff.
* The families are the published `GaussTesting.Gb` (`G`), `GaussTesting.Gb0` (`G0`) and
  `GaussTesting.Coh` (`C`), all closed under global phase and with no energy bound.
* A copy rotation `Γ(I_n ⊗ O)` acts on Bargmann functions by the substitution
  `z^{(i)} ↦ ∑_j O_{j,i} z^{(j)}` ((F.14), (D.105): `a†_{µ,i} ↦ ∑_j O_{j,i} a†_{µ,j}`); two vectors are
  equal iff their Bargmann functions agree (p. 67), so "unchanged by `Γ(I_n ⊗ O)`" is the identity of
  Bargmann functions below. A Haar average over a compact group of rotations is the projector onto the
  vectors unchanged by the group ((C.10), (F.11)-(F.12)); the tests are given by these fixed spaces.
-/

namespace GaussFlowTest

open GaussTesting

/-- The Bargmann function `f(z) = ∑_x f_x ∏_m z_m^{occ(x)_m} / √(occ(x)_m!)` of a vector of
`ℓ²(ι)` whose basis vector `x` has occupation numbers `occ x : M → ℕ` (Definition F.1). -/
noncomputable def bargmannGen {ι M : Type*} [Fintype M] (occ : ι → M → ℕ) (f : Ell2 ι)
    (z : M → ℂ) : ℂ :=
  ∑' x, f x * ∏ m, z m ^ occ x m / (Real.sqrt (occ x m).factorial : ℂ)

/-- The Bargmann function of an `n`-mode vector, `f(z) = ∑_α f_α z^α/√(α!)`, `z ∈ ℂⁿ`
(Definition F.1, p. 66). -/
noncomputable def bargmann {n : ℕ} (f : Ell2 (Fin n → ℕ)) (z : Fin n → ℂ) : ℂ :=
  bargmannGen (fun x => x) f z

/-- The Bargmann function of a `q`-copy vector, one group of `n` variables per copy (p. 67). -/
noncomputable def bargmannQ {n q : ℕ} (F : Ell2 (Fin q → Fin n → ℕ)) (z : Fin q → Fin n → ℂ) : ℂ :=
  bargmannGen (fun x (p : Fin q × Fin n) => x p.1 p.2) F (fun p => z p.1 p.2)

/-- The bosonic vacuum `|Ω⟩ = |0ⁿ⟩` (Bargmann function `1`). -/
noncomputable def bvac (n : ℕ) : Ell2 (Fin n → ℕ) := lp.single 2 0 1

/-- The copy rotation `Γ(I_n ⊗ O)` maps `F` to `G`: `G(z) = F(z O)`, i.e. the variables of copy `i`
are replaced by `∑_j O_{j,i} z^{(j)}` ((F.14), (D.105)). -/
def IsCopyRot {n q : ℕ} (O : Matrix (Fin q) (Fin q) ℝ) (F G : Ell2 (Fin q → Fin n → ℕ)) : Prop :=
  ∀ z : Fin q → Fin n → ℂ, bargmannQ G z = bargmannQ F (fun i mu => ∑ j, (O j i : ℂ) * z j mu)

/-- The vectors unchanged by every copy rotation `Γ(I_n ⊗ O)`, `O ∈ 𝒢`; for a compact group `𝒢 ≤ O(q)`
this is the range of the Haar average `∫_𝒢 Γ(I_n ⊗ O) dO` ((F.11)-(F.12)). -/
noncomputable def rotFixed (n q : ℕ) (G : Set (Matrix (Fin q) (Fin q) ℝ)) :
    ClosedSubmodule ℂ (Ell2 (Fin q → Fin n → ℕ)) :=
  (Submodule.span ℂ {F : Ell2 (Fin q → Fin n → ℕ) | ∀ O ∈ G, IsCopyRot O F F}).closure

/-- `SO(q)` as a set of real matrices. -/
def SOset (q : ℕ) : Set (Matrix (Fin q) (Fin q) ℝ) := {O | O ∈ Matrix.specialOrthogonalGroup (Fin q) ℝ}

/-- `P_{G0,q}`: the average over `SO(q)` mixing the copy labels, the same rotation on every mode
(Definition D.8 (iii); for `q = 2`, (F.15)). -/
noncomputable def testG0q (n q : ℕ) : ClosedSubmodule ℂ (Ell2 (Fin q → Fin n → ℕ)) :=
  rotFixed n q (SOset q)

/-- `P_{G,q}` (`q ≥ 3`): the average over the rotations `O ∈ SO(q)` fixing `u = (1, …, 1)/√q`
(Definition D.8; for `q = 3`, the rotations `r_θ` about `(1,1,1)/√3` of (F.64)). -/
noncomputable def testGq (n q : ℕ) : ClosedSubmodule ℂ (Ell2 (Fin q → Fin n → ℕ)) :=
  rotFixed n q {O | O ∈ SOset q ∧ O.mulVec (fun _ => 1) = fun _ => 1}

/-- `P_{C,q}`: all relative combinations (orthogonal to `u`) of the copies of each mode are in vacuum,
i.e. the vector is annihilated by every `a_{µ,i} − a_{µ,j}` (Definition D.8 (iv); for `q = 2` the
difference port of (F.24)).

**Formalization Note.** `a_{µ,i}` acts on coefficient functions (`GaussTesting.lower` on copy `i`);
the relative annihilators `∑_j v_j a_{µ,j}`, `v ⊥ u`, are spanned by the differences. -/
noncomputable def testCq (n q : ℕ) : ClosedSubmodule ℂ (Ell2 (Fin q → Fin n → ℕ)) :=
  (Submodule.span ℂ {F : Ell2 (Fin q → Fin n → ℕ) | ∀ (i j : Fin q) (mu : Fin n) x,
    onReg i (lower mu) (fun y => F y) x = onReg j (lower mu) (fun y => F y) x}).closure

/-- The four-copy difference-output test `P_{diff,4}`: the average of the rotations of the plane
spanned by `(1,−1,0,0)/√2` and `(0,0,1,−1)/√2`, i.e. of the `O ∈ SO(4)` fixing `(1,1,0,0)` and
`(0,0,1,1)` ((F.50): `P̃ = I_+^{⊗2} ⊗ P_{G0,2}` conjugated back through the two beam splitters). -/
noncomputable def testDiff4 (n : ℕ) : ClosedSubmodule ℂ (Ell2 (Fin 4 → Fin n → ℕ)) :=
  rotFixed n 4 {O | O ∈ SOset 4 ∧ O.mulVec ![1, 1, 0, 0] = ![1, 1, 0, 0] ∧
    O.mulVec ![0, 0, 1, 1] = ![0, 0, 1, 1]}

/-- `R_{diff,4}(ψ) = 1 − ‖P_{diff,4} ψ^{⊗4}‖² = 1 − Tr(P_{G0,2} ρ_−(ψ)^{⊗2})` (F.50). -/
noncomputable def Rdiff4 {n : ℕ} (ψ : Ell2 (Fin n → ℕ)) : ℝ := rejProb (testDiff4 n) ψ

/-- `Ξ` is the beam-splitter output `B ψ^{⊗2} ∈ F_{n,+} ⊗ F_{n,−}` (F.48): copy `0` is the sum output,
copy `1` the difference output, `Ξ(z, w) = ψ((z + w)/√2) ψ((z − w)/√2)` (F.23). -/
def IsBSOutput {n : ℕ} (ψ : Ell2 (Fin n → ℕ)) (Ξ : Ell2 (Fin 2 → Fin n → ℕ)) : Prop :=
  ∀ z w : Fin n → ℂ, bargmannQ Ξ ![z, w] =
    bargmann ψ ((1 / Real.sqrt 2 : ℂ) • (z + w)) * bargmann ψ ((1 / Real.sqrt 2 : ℂ) • (z - w))

/-- The Bargmann function of two copies of a joint (sum ⊗ difference) state: joint copy `c`, output
`o` (`0` = sum, `1` = difference), mode `µ`. -/
noncomputable def bargmannJ {n : ℕ} (F : Ell2 (Fin 2 → Fin 2 → Fin n → ℕ))
    (z : Fin 2 → Fin 2 → Fin n → ℂ) : ℂ :=
  bargmannGen (fun x (p : Fin 2 × Fin 2 × Fin n) => x p.1 p.2.1 p.2.2) F
    (fun p => z p.1 p.2.1 p.2.2)

/-- `P̃ = I_+^{⊗2} ⊗ P_{G0,2}` on two copies of the joint output space (p. 73): the vectors unchanged by
every rotation mixing the two difference outputs, the sum outputs untouched. -/
noncomputable def testJoint (n : ℕ) : ClosedSubmodule ℂ (Ell2 (Fin 2 → Fin 2 → Fin n → ℕ)) :=
  (Submodule.span ℂ {F : Ell2 (Fin 2 → Fin 2 → Fin n → ℕ) | ∀ O ∈ SOset 2,
    ∀ z : Fin 2 → Fin 2 → Fin n → ℂ, bargmannJ F z =
      bargmannJ F (fun c o mu => if o = 1 then ∑ c', (O c' c : ℂ) * z c' 1 mu else z c o mu)}).closure

/-- The joint family `Z = {χ ⊗ g : ‖χ‖ = 1, g ∈ G0}` (F.51). -/
def jointZ (n : ℕ) : Set (Ell2 (Fin 2 → Fin n → ℕ)) :=
  {Ξ | ∃ χ g : Ell2 (Fin n → ℕ), ‖χ‖ = 1 ∧ g ∈ Gb0 n ∧ ∀ x, Ξ x = χ (x 0) * g (x 1)}

/-- The embedding `Fin 3 ↪ Fin 4` of the three copies other than `i`. -/
def omitEmb (i : Fin 4) : Fin 3 ↪ Fin 4 := ⟨i.succAbove, Fin.succAbove_right_injective⟩

/-- `T_tet = ¼ ∑ᵢ P̂ᵢ`, `P̂ᵢ` the three-copy test `P_{G,3}` on the triple omitting copy `i`
(Section F 4 b, p. 75). -/
noncomputable def Ttet (n : ℕ) : Ell2 (Fin 4 → Fin n → ℕ) →L[ℂ] Ell2 (Fin 4 → Fin n → ℕ) :=
  (1 / 4 : ℂ) • ∑ i : Fin 4, proj (placeK (omitEmb i) (testGq n 3))

/-- `P_all`: the average of all rotations of `u^⊥`, `u = (1,1,1,1)/2` (an SO(3)), on four copies
(p. 75); it is `P_{G,4}`. -/
noncomputable def Pall (n : ℕ) : Ell2 (Fin 4 → Fin n → ℕ) →L[ℂ] Ell2 (Fin 4 → Fin n → ℕ) :=
  proj (testGq n 4)

/-- A vector of `ℓ²` is finitely supported (a finite-photon vector). -/
def FinSupp {ι : Type*} (f : Ell2 ι) : Prop := (Function.support (fun x => f x)).Finite

/-- The homogeneous (displacement-free) Gaussian unitaries `𝒢` (Lemma F.8): unitaries `U` of `F_n`
implementing a symplectic Bogoliubov transformation without displacement,
`U a_j U† = (1/√2) ∑_m (S_{j,m} + i S_{n+j,m}) v_m`, `S ∈ Sp(2n, ℝ)`, `v = (x, p)` the quadratures.

**Formalization Note.** The relation `U a_j = (U a_j U†) U` is imposed on finite-photon vectors `f`
(`g = a_j f` is again one), with the right-hand side acting on coefficient functions; this
determines `U` up to a global phase for each `S` (irreducibility of the Fock representation), so `𝒢`
is the metaplectic group times the phases; distances and rejection probabilities are phase blind. The
quadrature and symplectic conventions are those of the published `GaussTesting.Gb0`. -/
def HomGauss (n : ℕ) : Set (Ell2 (Fin n → ℕ) ≃ₗᵢ[ℂ] Ell2 (Fin n → ℕ)) :=
  {U | ∃ S ∈ Matrix.symplecticGroup (Fin n) ℝ, ∀ (j : Fin n) (f g : Ell2 (Fin n → ℕ)), FinSupp f →
    (∀ x, g x = lower j (fun y => f y) x) →
    ∀ x, U g x = (1 / Real.sqrt 2 : ℂ) * ∑ m, ((S (Sum.inl j) m : ℂ) + Complex.I * (S (Sum.inr j) m : ℂ)) *
      quadrature m (fun y => U f y) x}

/-- The displacement `D(α)` maps `f` to `g` (F.39): `g(z) = e^{−‖α‖²/2 + αᵀz} f(z − ᾱ)`. -/
def IsDisplacement {n : ℕ} (α : Fin n → ℂ) (f g : Ell2 (Fin n → ℕ)) : Prop :=
  ∀ z : Fin n → ℂ, bargmann g z =
    Complex.exp (-(∑ j, ‖α j‖ ^ 2) / 2 + ∑ j, α j * z j) * bargmann f (z - star α)

/-- The coherent state `c_α = D(α)|Ω⟩`, `⟨x|c_α⟩ = ∏_j e^{−|α_j|²/2} α_j^{x_j}/√(x_j!)` (as a vector). -/
def IsCoherentVec {n : ℕ} (α : Fin n → ℂ) (c : Ell2 (Fin n → ℕ)) : Prop :=
  ∀ x, c x = cohCoeff α x

/-- `U^{⊗q}`: `V` acts on product vectors as `U` on every copy. -/
def IsTensorPowOp {ι : Type*} (q : ℕ) (U : Ell2 ι ≃ₗᵢ[ℂ] Ell2 ι)
    (V : Ell2 (Fin q → ι) ≃ₗᵢ[ℂ] Ell2 (Fin q → ι)) : Prop :=
  ∀ ψs : Fin q → Ell2 ι, V (prodVec ψs) = prodVec (fun a => U (ψs a))

/-- The `k`-photon subspace of one copy: supported on `|α| = k`. -/
def IsKPhoton {n : ℕ} (k : ℕ) (η : Ell2 (Fin n → ℕ)) : Prop := ∀ x, ∑ j, x j ≠ k → η x = 0

/-- The number-basis vector `|x⟩` of `F_n`. -/
noncomputable def bket {n : ℕ} (x : Fin n → ℕ) : Ell2 (Fin n → ℕ) := lp.single 2 x 1

end GaussFlowTest


