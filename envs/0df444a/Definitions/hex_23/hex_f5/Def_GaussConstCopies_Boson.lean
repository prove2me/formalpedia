-- Prove2me | Definitions.hex_23.hex_f5.Def_GaussConstCopies_Boson
-- name    : GaussConstCopies_Boson
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:53:03.331477+00:00
-- url     : https://prove2.me/theorems/23f56b8f-91e6-5f8a-8ed3-c4e22120cb7e
-- title:
--   Bosonic Fock space, Gaussian classes $G_m$, $G^0_m$, $C_m$, the operator $\Lambda$, $P_0$, $U_{\pi/4}$ and the tests $P$, $Q$
-- statement:
--   **Model.** $H_m=L^2(\mathbb R^m)\cong F_\vee(\mathbb C^m)$ (p. 12) is used in the occupation-number model $\ell^2(\mathbb N^m)$ throughout, with nothing truncated. Two copies are $\ell^2(\mathbb N^m\times\mathbb N^m)$; four copies are ordered $((1,2),(3,4))$.
--
--   - Ladder operators act on coefficient functions: $(a_jf)(n)=\sqrt{n_j+1}\,f(n+e_j)$ and $(a_j^\dagger f)(n)=\sqrt{n_j}\,f(n-e_j)$. Quadratures are $X_k=(a_k+a_k^\dagger)/\sqrt2$ and $P_k=-i(a_k-a_k^\dagger)/\sqrt2$, with $R=(X_1,\dots,X_m,P_1,\dots,P_m)$.
--   - $G^0_m=\{\psi\propto U_S|0\rangle\}$ (p. 13): the unit vectors annihilated by $\sum_k(S_{jk}+iS_{m+j,k})R_k$ for every $j$, for some $S\in Sp(2m)$. This uses $U_S^\dagger RU_S=SR$ (p. 12).
--   - $G_m=\{\psi\propto D_rU_S|0\rangle\}$: the same with an added constant $\gamma_j\in\mathbb C$ (the displacement).
--   - $C_m=\{D_r|0\rangle\}$: the coherent states $e^{i\theta}\prod_je^{-|\alpha_j|^2/2}\alpha_j^{n_j}/\sqrt{n_j!}$, $\alpha\in\mathbb C^m$.
--   - $\Lambda=i\sum_j(a_j\otimes a_j^\dagger-a_j^\dagger\otimes a_j)$ (p. 13). $\ker\Lambda$ is the set of $\Psi\in\ell^2$ with $\Lambda\Psi=0$ coefficientwise, which is the kernel of the closed operator with the paper's domain. $P_0$ is the orthogonal projection onto $\ker\Lambda$, and $p_0(\psi)=\langle\psi^{\otimes2},P_0\psi^{\otimes2}\rangle$.
--   - $U_\theta$ of Eq. (6.1), $(U_\theta\Psi)(x,y)=\Psi(\cos\theta\,x+\sin\theta\,y,\,-\sin\theta\,x+\cos\theta\,y)$, is specified on coherent product states: $U_\theta(|\alpha\rangle\otimes|\beta\rangle)=|\cos\theta\,\alpha-\sin\theta\,\beta\rangle\otimes|\sin\theta\,\alpha+\cos\theta\,\beta\rangle$.
--   - With $U=U_{\pi/4}$, a `BosonTests m` collects four operators, each characterized on elementary tensors and hence unique: $U$, $U^{\otimes2}$ on copies $(1,2),(3,4)$, $P_{0,24}$ ($P_0$ on copies 2 and 4), and $I\otimes|0\rangle\langle0|$.
--   - The four-copy test (Eq. (6.5)) is $P=U^{\otimes2}P_{0,24}U^{\dagger\otimes2}$ with $p(\psi)=\langle\psi^{\otimes4},P\psi^{\otimes4}\rangle$. The coherent-state test (Eq. (6.6)) is $Q=U(I\otimes|0\rangle\langle0|)U^\dagger$ with $q(\psi)=\langle\psi^{\otimes2},Q\psi^{\otimes2}\rangle$.
-- source:
--   Briët, Castro-Silva, Walter, Witteveen, arXiv:2610.06794v2, Section 6, Eqs. (6.1), (6.4)-(6.6), pp. 12-14

import Definitions.hex_a4.hex_51.Def_GaussConstCopies_Hilbert

namespace GaussConstCopies

/-!
# Bosonic Gaussian states and the bosonic tests (Section 6)

Briët, Castro-Silva, Walter, Witteveen, arXiv:2610.06794v2, Section 6, pp. 12-14,
Eqs. (6.1), (6.4)-(6.6).

**Model.** `H_m = L²(ℝ^m) ≅ F_∨(ℂ^m)` (p. 12) is used in the occupation-number (Fock) model
`FockB m = ℓ²(ℕ^m)` (basis `|n⟩`, `n : Fin m → ℕ`), throughout; the two-copy space is
`ℓ²(ℕ^m × ℕ^m)` and the four-copy space `ℓ²((ℕ^m × ℕ^m) × (ℕ^m × ℕ^m))`, copies
`((1, 2), (3, 4))`. Nothing is truncated.

* Ladder operators act on coefficient functions `f : ℕ^m → ℂ` (as the closed operators act on
  the coefficients of vectors in their domains, or weakly on all of `ℓ²`):
  `(a_j f)(n) = √(n_j + 1) f(n + e_j)`, `(a_j† f)(n) = √(n_j) f(n − e_j)` (the factor `√0 = 0` kills
  the term at `n_j = 0`). Quadratures `X_k = (a_k + a_k†)/√2`, `P_k = −i (a_k − a_k†)/√2`, ordered
  `R = (X₁, …, X_m, P₁, …, P_m)` on `Fin m ⊕ Fin m` (`Sum.inl` = positions).
* `Gb0 m = G⁰_m = {ψ ∝ U_S |0⟩ : S ∈ Sp(2m)}` (p. 13). Since `U_S† R U_S = S R` (p. 12), `U_S†|0⟩`
  is the unit vector annihilated by the transformed annihilators
  `U_S† a_j U_S = ∑_k (S_{jk} + i S_{m+j,k}) R_k / √2`; the condition determines the ray, and as `S`
  ranges over `Sp(2m)` so does `S⁻¹`. Mathlib's `symplecticGroup` (`S J Sᵀ = J`,
  `J = [[0, −I], [I, 0]] = −Ω`) is the paper's `Sp(2m)`.
* `Gb m = G_m = {ψ ∝ D_r U_S |0⟩}` (p. 12): the same with an additive constant `γ_j`. Conjugating by
  `D_r` shifts `R` by `r`, so the constant is `γ = −M r/√2` with `M = (S_{jk} + i S_{m+j,k})`; as
  `r` ranges over `ℝ^{2m}`, `γ` ranges over all of `ℂ^m` (`M` is a real-linear bijection
  `ℝ^{2m} → ℂ^m` for symplectic `S`).
* `Coh m = C_m = {D_r |0⟩}` (p. 13), with all global phases: coefficients
  `e^{iθ} ∏_j e^{−|α_j|²/2} α_j^{n_j}/√(n_j!)`, `α ∈ ℂ^m`.
* `lamB m = Λ = i ∑_j (a_j ⊗ a_j† − a_j† ⊗ a_j)` on two-copy coefficient functions, and
  `kerLamB m = {Ψ ∈ ℓ²(ℕ^m × ℕ^m) : ΛΨ = 0}`. This is the kernel of the closed operator `Λ` with the
  paper's domain (graph-norm closure of the finite Fock combinations, p. 13): `Λ` preserves the
  total particle number, the closure is the direct sum of its finite-dimensional sector blocks
  `Λ_k` with maximal domain, and its kernel is `{Ψ : Λ_k Ψ_k = 0 ∀ k}`, i.e. the set of `Ψ` whose
  coefficientwise `ΛΨ` vanishes. `P0 m = P₀` is the orthogonal projection onto it.
* `IsRot m θ U`: `U = U_θ = exp(−iΛθ)`, the rotation between the two copies of Eq. (6.1),
  `(U_θΨ)(x, y) = Ψ(cos θ x + sin θ y, −sin θ x + cos θ y)`. In the Fock model it is specified on
  products of coherent states: `U_θ (|α⟩ ⊗ |β⟩) = |cos θ α − sin θ β⟩ ⊗ |sin θ α + cos θ β⟩` (the
  wave function of `|α⟩` is `π^{−m/4} exp(−|x|²/2 + √2 α·x − (α·α + |α|²)/2)`, and substituting
  Eq. (6.1) gives exactly this). Coherent product states are total, so the property determines the
  bounded operator `U`.
* `vac m = |0⟩` and `vacProj m = |0⟩⟨0|`.
* `BosonTests m` bundles the operators of Section 6.1 built from `U := U_{π/4}`: `U` on two copies,
  `UU = U ⊗ U` on four copies (on copies `(1,2)` and `(3,4)`), `P24 = P_{0,24}` (`P₀` on copies 2
  and 4, identity on 1 and 3) and `Qv = I ⊗ |0⟩⟨0|`. Each is determined uniquely by its defining
  identity on elementary tensors, so the structure has exactly one value.
* `PFour D = P = U^{⊗2} P_{0,24} U^{†⊗2}` and `pFour D ψ = p(ψ) = ⟨ψ^{⊗4}, P ψ^{⊗4}⟩` (Eq. (6.5));
  `QCoh D = Q = U (I ⊗ |0⟩⟨0|) U†` and `qCoh D ψ = q(ψ) = ⟨ψ^{⊗2}, Q ψ^{⊗2}⟩` (Eq. (6.6)).
-/

/-- Occupation numbers of `m` bosonic modes. -/
abbrev FockIdx (m : ℕ) := Fin m → ℕ

/-- The bosonic Fock space `H_m ≅ ℓ²(ℕ^m)`. -/
noncomputable abbrev FockB (m : ℕ) := Ell2 (FockIdx m)

/-- `(a_j f)(n) = √(n_j + 1) f(n + e_j)`. -/
noncomputable def annB {m : ℕ} (j : Fin m) (f : FockIdx m → ℂ) : FockIdx m → ℂ :=
  fun n => (Real.sqrt ((n j : ℝ) + 1) : ℂ) * f (Function.update n j (n j + 1))

/-- `(a_j† f)(n) = √(n_j) f(n − e_j)` (zero when `n_j = 0`). -/
noncomputable def creB {m : ℕ} (j : Fin m) (f : FockIdx m → ℂ) : FockIdx m → ℂ :=
  fun n => (Real.sqrt (n j : ℝ) : ℂ) * f (Function.update n j (n j - 1))

/-- Quadratures `R = (X₁, …, X_m, P₁, …, P_m)`, `X_k = (a_k + a_k†)/√2`, `P_k = −i(a_k − a_k†)/√2`. -/
noncomputable def quadB {m : ℕ} : Fin m ⊕ Fin m → (FockIdx m → ℂ) → (FockIdx m → ℂ)
  | Sum.inl k => fun f n => (1 / Real.sqrt 2 : ℂ) * (annB k f n + creB k f n)
  | Sum.inr k => fun f n => (-Complex.I / Real.sqrt 2 : ℂ) * (annB k f n - creB k f n)

/-- Zero-mean pure bosonic Gaussian states `G⁰_m = {ψ ∝ U_S |0⟩}`. -/
def Gb0 (m : ℕ) : Set (FockB m) :=
  {ψ | ‖ψ‖ = 1 ∧ ∃ S ∈ Matrix.symplecticGroup (Fin m) ℝ, ∀ (j : Fin m) (n : FockIdx m),
    ∑ k : Fin m ⊕ Fin m,
      ((S (Sum.inl j) k : ℂ) + Complex.I * (S (Sum.inr j) k : ℂ)) * quadB k (fun x => ψ x) n = 0}

/-- Pure bosonic Gaussian states `G_m = {ψ ∝ D_r U_S |0⟩}` (arbitrary mean). -/
def Gb (m : ℕ) : Set (FockB m) :=
  {ψ | ‖ψ‖ = 1 ∧ ∃ S ∈ Matrix.symplecticGroup (Fin m) ℝ, ∃ γ : Fin m → ℂ,
    ∀ (j : Fin m) (n : FockIdx m),
      ∑ k : Fin m ⊕ Fin m,
        ((S (Sum.inl j) k : ℂ) + Complex.I * (S (Sum.inr j) k : ℂ)) * quadB k (fun x => ψ x) n +
        γ j * ψ n = 0}

/-- Coefficients `⟨n|α⟩ = ∏_j e^{−|α_j|²/2} α_j^{n_j}/√(n_j!)` of the coherent state `|α⟩`. -/
noncomputable def cohCoeff {m : ℕ} (α : Fin m → ℂ) (n : FockIdx m) : ℂ :=
  ∏ j, ((Real.exp (-‖α j‖ ^ 2 / 2) : ℂ) * α j ^ n j / (Real.sqrt (n j).factorial : ℂ))

/-- Coherent states `C_m = {D_r |0⟩}`, with all global phases. -/
def Coh (m : ℕ) : Set (FockB m) :=
  {ψ | ‖ψ‖ = 1 ∧ ∃ θ : ℝ, ∃ α : Fin m → ℂ, ∀ n, ψ n = Complex.exp (θ * Complex.I) * cohCoeff α n}

/-- `A ⊗ I` on two-copy coefficient functions. -/
def onFst {α β : Type*} (A : (α → ℂ) → (α → ℂ)) (F : α × β → ℂ) : α × β → ℂ :=
  fun p => A (fun a => F (a, p.2)) p.1

/-- `I ⊗ B` on two-copy coefficient functions. -/
def onSnd {α β : Type*} (B : (β → ℂ) → (β → ℂ)) (F : α × β → ℂ) : α × β → ℂ :=
  fun p => B (fun b => F (p.1, b)) p.2

/-- `Λ = i ∑_j (a_j ⊗ a_j† − a_j† ⊗ a_j)` on two-copy coefficient functions (p. 13). -/
noncomputable def lamB (m : ℕ) (F : FockIdx m × FockIdx m → ℂ) : FockIdx m × FockIdx m → ℂ :=
  fun p => Complex.I *
    ∑ j : Fin m, (onFst (annB j) (onSnd (creB j) F) p - onFst (creB j) (onSnd (annB j) F) p)

/-- `ker Λ ⊆ H_m ⊗ H_m` (kernel of the closed operator `Λ`). -/
def kerLamB (m : ℕ) : Set (Ell2 (FockIdx m × FockIdx m)) :=
  {Ψ | lamB m (fun x => Ψ x) = 0}

/-- `P₀`: the orthogonal projection onto `ker Λ`. -/
noncomputable def P0 (m : ℕ) :
    Ell2 (FockIdx m × FockIdx m) →L[ℂ] Ell2 (FockIdx m × FockIdx m) :=
  projOntoSet (kerLamB m)

/-- `U = U_θ` (Eq. (6.1)), specified on coherent product states:
`U (|α⟩ ⊗ |β⟩) = |cos θ α − sin θ β⟩ ⊗ |sin θ α + cos θ β⟩`. -/
def IsRot (m : ℕ) (θ : ℝ) (U : Ell2 (FockIdx m × FockIdx m) →L[ℂ] Ell2 (FockIdx m × FockIdx m)) :
    Prop :=
  ∀ (α β : Fin m → ℂ) (u v : FockB m), (∀ n, u n = cohCoeff α n) → (∀ n, v n = cohCoeff β n) →
    ∀ x : FockIdx m × FockIdx m,
      U (tensorVec u v) x =
        cohCoeff (fun j => (Real.cos θ : ℂ) * α j - (Real.sin θ : ℂ) * β j) x.1 *
          cohCoeff (fun j => (Real.sin θ : ℂ) * α j + (Real.cos θ : ℂ) * β j) x.2

/-- The vacuum `|0⟩ ∈ H_m`. -/
noncomputable def vac (m : ℕ) : FockB m := lp.single 2 (0 : FockIdx m) 1

/-- The vacuum projection `|0⟩⟨0|`. -/
noncomputable def vacProj (m : ℕ) : FockB m →L[ℂ] FockB m :=
  (innerSL ℂ (vac m)).smulRight (vac m)

/-- Four-copy placement: `u` on copies 1, 3 and `v` on copies 2, 4,
`((n₁, n₂), (n₃, n₄)) ↦ u(n₁, n₃) v(n₂, n₄)`. -/
noncomputable def emb1324 {κ : Type*} (u v : Ell2 (κ × κ)) : Ell2 ((κ × κ) × (κ × κ)) :=
  reindexVec (Equiv.prodProdProdComm κ κ κ κ) (tensorVec u v)

/-- The operators of the bosonic tests, built from `U = U_{π/4}`. -/
structure BosonTests (m : ℕ) where
  /-- `U = U_{π/4}` on two copies. -/
  U : Ell2 (FockIdx m × FockIdx m) →L[ℂ] Ell2 (FockIdx m × FockIdx m)
  hU : IsRot m (Real.pi / 4) U
  /-- `U^{⊗2} = U ⊗ U` on four copies (copies `(1,2)` and `(3,4)`). -/
  UU : Ell2 ((FockIdx m × FockIdx m) × (FockIdx m × FockIdx m)) →L[ℂ]
    Ell2 ((FockIdx m × FockIdx m) × (FockIdx m × FockIdx m))
  hUU : IsTensorOp U U UU
  /-- `P_{0,24}`: `P₀` on copies 2 and 4. -/
  P24 : Ell2 ((FockIdx m × FockIdx m) × (FockIdx m × FockIdx m)) →L[ℂ]
    Ell2 ((FockIdx m × FockIdx m) × (FockIdx m × FockIdx m))
  hP24 : ∀ u v : Ell2 (FockIdx m × FockIdx m), P24 (emb1324 u v) = emb1324 u (P0 m v)
  /-- `I ⊗ |0⟩⟨0|` on two copies. -/
  Qv : Ell2 (FockIdx m × FockIdx m) →L[ℂ] Ell2 (FockIdx m × FockIdx m)
  hQv : IsTensorOp 1 (vacProj m) Qv

/-- The four-copy test `P = U^{⊗2} P_{0,24} U^{†⊗2}` (p. 14). -/
noncomputable def PFour {m : ℕ} (D : BosonTests m) :
    Ell2 ((FockIdx m × FockIdx m) × (FockIdx m × FockIdx m)) →L[ℂ]
      Ell2 ((FockIdx m × FockIdx m) × (FockIdx m × FockIdx m)) :=
  D.UU ∘L D.P24 ∘L ContinuousLinearMap.adjoint D.UU

/-- `ψ^{⊗4}`, copies `((1, 2), (3, 4))`. -/
noncomputable def tpow4 {κ : Type*} (ψ : Ell2 κ) : Ell2 ((κ × κ) × (κ × κ)) :=
  tensorVec (tensorVec ψ ψ) (tensorVec ψ ψ)

/-- `p(ψ) = ⟨ψ^{⊗4}, P ψ^{⊗4}⟩` (Eq. (6.5)). -/
noncomputable def pFour {m : ℕ} (D : BosonTests m) (ψ : FockB m) : ℝ :=
  acc (PFour D) (tpow4 ψ)

/-- The coherent-state test `Q = U (I ⊗ |0⟩⟨0|) U†` (p. 14). -/
noncomputable def QCoh {m : ℕ} (D : BosonTests m) :
    Ell2 (FockIdx m × FockIdx m) →L[ℂ] Ell2 (FockIdx m × FockIdx m) :=
  D.U ∘L D.Qv ∘L ContinuousLinearMap.adjoint D.U

/-- `q(ψ) = ⟨ψ^{⊗2}, Q ψ^{⊗2}⟩` (Eq. (6.6)). -/
noncomputable def qCoh {m : ℕ} (D : BosonTests m) (ψ : FockB m) : ℝ :=
  acc (QCoh D) (tensorVec ψ ψ)

end GaussConstCopies


