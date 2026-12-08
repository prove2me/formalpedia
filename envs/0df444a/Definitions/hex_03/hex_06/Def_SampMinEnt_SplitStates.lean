-- Prove2me | Definitions.hex_03.hex_06.Def_SampMinEnt_SplitStates
-- name    : SampMinEnt_SplitStates
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:14:51.395382+00:00
-- url     : https://prove2.me/theorems/0306bb5a-6047-58ba-887c-dad8e5f856b3
-- title:
--   Section 6: split states (Definition 6.1), leaf distribution, path weights, tree values, $\lambda$-good paths $\Gamma(\lambda,S)$, recombined states (Definition 6.5)
-- statement:
--   Setting of Section 6 (p. 27): $|\Psi\rangle$ a unit vector on $X^nER$ (a purification of the state $\rho_{X^nE}=\operatorname{tr}_R|\Psi\rangle\langle\Psi|$), $\rho_{X^nE}$ classical on $X^n$, $\sigma_E\ge0$ with $\operatorname{supp}\rho_E\subseteq\operatorname{supp}\sigma_E$, $m\ge1$ (`Section6Setting`).
--
--   - **Split states** (Definition 6.1): $|\Psi^{\alpha^0}\rangle=|\Psi\rangle$ and $|\Psi^{\alpha^j}\rangle=Q^{\alpha^j}_{X_{\le j}R}|\Psi^{\alpha^{j-1}}\rangle$, where $Q^{\alpha^j}_{X_{\le j}R}$ is the Corollary 5.5 projector $Q^{\alpha_j}_{AD}$ of $|\Psi^{\alpha^{j-1}}\rangle$ for $A=X_j$, $B=X_{>j}$, $C=E$, $D=X_{\le j-1}R$ (`levelEquiv` identifies $X^nER$ with $ABCD$), tensored with the identity on $X_{>j}E$. A path $\alpha^j\in[m]^j$ is `Fin j → Fin m`; $\alpha^k$ is its length-$k$ prefix.
--   - **Leaf distribution** $\omega(\alpha^n)=\operatorname{tr}|\Psi^{\alpha^n}\rangle\langle\Psi^{\alpha^n}|$.
--   - **Path weights** $v^S_\rho(T_n,\alpha^n)=H(\emptyset|E)_{\rho^{\alpha^n}/\sigma}+\sum_{j\in S}H(X_j|X_{>j}E)_{\rho^{\alpha^j}}$ ($S=[n]$: $v_\rho$, the left side of (45)); tree value $=\min_{\alpha^n}$ (p. 30).
--   - **$\lambda$-good paths** $\Gamma(\lambda,S)$: the $\alpha^n$ with $v^S_\rho(T_n,\alpha^n)\ge\lambda|S|\log|X|$ (Definition 6.8, (58)), for every real $\lambda$.
--   - **Recombined states** $|\hat\Psi^{\alpha^j}\rangle=\sum_{\gamma^n\in\Gamma,\gamma^j=\alpha^j}|\Psi^{\gamma^n}\rangle$ for any $\Gamma\subseteq[m]^n$ (Definition 6.5); their weights $v^S_{\hat\rho}$, $w^S_{\hat\rho}(T_n,\alpha^n)=H(\emptyset|E)_{\hat\rho^{\alpha^n}/\sigma}+\sum_{j\in S}H(X_j|X_{>j\cap S}E)_{\hat\rho^{\alpha^j}}$ (Figure 7), and the intermediate tree values (55) $w^S_{\hat\rho}(T_j)=\min_{\alpha^j}[H(X_{>j\cap S}|E)_{\hat\rho^{\alpha^j}/\sigma}+\sum_{i\le j,i\in S}H(X_i|X_{>i\cap S}E)_{\hat\rho^{\alpha^i}}]$.
--
--   **Formalization Note** Definition 6.8 asks $\lambda>0$; $\Gamma(\lambda,S)$ is defined here for every real $\lambda$ (Theorem 6.16 uses it at a $\lambda$ that can be $\le0$). (55) prints $w^S_{\hat\rho}(T_n,\alpha^j)$ on its left; it is the path value of $T_j$ (typo). `splitState` is defined for every level $j$; levels $j>n$ give $0$ and are never used. Sums over $j\in S$ and minima over paths are over finite sets, in `EReal` with no $-\infty$ summands.
-- source:
--   R. König, R. Renner, Sampling of min-entropy relative to quantum knowledge, arXiv:0712.4291v1, Definition 6.1, p. 27; Lemma 6.3(ii), p. 28; Figures 3-7, pp. 29-34; Definitions 6.5, 6.8, pp. 30, 33; (55), p. 35

import Mathlib
import Definitions.hex_8a.hex_0f.Def_SampMinEnt_Operators
import Definitions.hex_cf.hex_80.Def_SampMinEnt_Entropy
import Definitions.hex_15.hex_25.Def_SampMinEnt_Blocks
import Definitions.hex_99.hex_49.Def_SampMinEnt_Splitting

open Matrix
open scoped ComplexOrder

/-!
König, Renner, arXiv:0712.4291v1, Section 6.1, p. 27: "Let |Ψ_{X^nER}⟩ be a purification of ρ_{X^nE}
… let σ_E be a nonnegative operator on E." Definition 6.1 ("Split states"): "Set |Ψ^{α^0}⟩ := |Ψ⟩.
To obtain |Ψ^{α^j}⟩ for j ∈ [n] and α^j = (α_j, α^{j−1}) ∈ [m]^j = [m] × [m]^{j−1}, apply Corollary 5.5
to the state |Ψ^{α^{j−1}}⟩ with A = X_j, B = X_{>j}, C = E, D = X_{≤j−1}R. This gives projectors
P^{α^j}_{X_{>j}E} and Q^{α^j}_{X_{≤j}R}; we define |Ψ^{α^j}⟩ as in Corollary 5.5 as
|Ψ^{α^j}⟩ = Q^{α^j}_{X_{≤j}R}|Ψ^{α^{j−1}}⟩." Lemma 6.3(ii), p. 28: ω(α^n) := tr|Ψ^{α^n}⟩⟨Ψ^{α^n}|.
Theorem 6.4 and Figures 3-4, pp. 28-30 (path weight v_ρ, tree value = minimal path weight);
Figure 6 and p. 33 (v^S_ρ(T_n, α^n) = H(∅|E)_{ρ^{α^n}/σ} + Σ_{j∈S} H(X_j|X_{>j}E)_{ρ^{α^j}});
Definition 6.8 / (58) (λ-good paths); Definition 6.5, p. 30 (recombined states
|Ψ̂^{α^j}⟩ = Σ_{γ^n∈Γ, γ^j=α^j} |Ψ^{γ^n}⟩); Figure 7, p. 34 (w^S_ρ̂); (55), p. 35 (values of the
intermediate trees T_j).

The purified space `X^n E R` is `((Fin n → X) × E) × R`. A path `α^j ∈ [m]^j` is `Fin j → Fin m`
(entry `i` is the paper's `α_{i+1}`, the label chosen when splitting off `X_{i+1}`); its length-`k`
prefix `α^k` is the restriction to the first `k` entries. Level `j+1` splits off the coordinate
`j : Fin n` (the paper's `X_{j+1}`).
-/

namespace SampMinEnt

variable {X E R : Type} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]
  [Fintype R] [DecidableEq R] {n : ℕ}

/-- The system `X_{>j}` (coordinates `> k`) at the split of the coordinate `k`. -/
abbrev BlkB (X : Type) (n : ℕ) (k : Fin n) : Type :=
  {i' : {i : Fin n // i ≠ k} // k < i'.val} → X

/-- The system `X_{≤j−1}` (coordinates `< k`) at the split of the coordinate `k`. -/
abbrev BlkD (X : Type) (n : ℕ) (k : Fin n) : Type :=
  {i' : {i : Fin n // i ≠ k} // ¬ k < i'.val} → X

/-- Regrouping `((X_j × (X_{>j} × X_{<j})) × E) × R ≃ (X_j × (X_{>j} × E)) × (X_{<j} × R)`. -/
def regroup (A G L E R : Type) : ((A × (G × L)) × E) × R ≃ (A × (G × E)) × (L × R) where
  toFun v := ((v.1.1.1, (v.1.1.2.1, v.1.2)), (v.1.1.2.2, v.2))
  invFun w := (((w.1.1, (w.1.2.1, w.2.1)), w.1.2.2), w.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The identification of `X^n E R` with `A B C D = X_j ⊗ (X_{>j} ⊗ E) ⊗ (X_{≤j−1} ⊗ R)` used when
the coordinate `k` (the paper's `X_j`, `j = k+1`) is split off (Definition 6.1). -/
def levelEquiv (X E R : Type) [DecidableEq X] (n : ℕ) (k : Fin n) :
    ((Fin n → X) × E) × R ≃ (X × (BlkB X n k × E)) × (BlkD X n k × R) :=
  (Equiv.prodCongr (Equiv.prodCongr ((Equiv.piSplitAt k (fun _ => X)).trans
      (Equiv.prodCongr (Equiv.refl X)
        (Equiv.piEquivPiSubtypeProd (fun i' : {i : Fin n // i ≠ k} => k < i'.val) (fun _ => X))))
      (Equiv.refl E)) (Equiv.refl R)).trans (regroup X _ _ E R)

/-- `Q^{α^j}_{X_{≤j}R}` as an operator on `X^n E R` (identity on `X_{>j}E`): the Corollary 5.5
projector `Q^{a}_{AD}` of the vector `φ = |Ψ^{α^{j−1}}⟩` for `A = X_j`, `B = X_{>j}`, `C = E`,
`D = X_{≤j−1}R`, where `j − 1 = k` and `a = α_j`. -/
noncomputable def levelQ (σ : Matrix E E ℂ) (m : ℕ) (k : Fin n) (i : Fin m)
    (φ : ((Fin n → X) × E) × R → ℂ) : Matrix (((Fin n → X) × E) × R) (((Fin n → X) × E) × R) ℂ :=
  (opAD (b := BlkB X n k) (c := E)
      (splitQ (φ ∘ (levelEquiv X E R n k).symm) σ m
        (cor55h (φ ∘ (levelEquiv X E R n k).symm) σ m) i)).submatrix
    (levelEquiv X E R n k) (levelEquiv X E R n k)

/-- The split states `|Ψ^{α^j}⟩` of Definition 6.1 (`j ≤ n`; the value for `j > n` is unused). -/
noncomputable def splitState (Ψ : ((Fin n → X) × E) × R → ℂ) (σ : Matrix E E ℂ) (m : ℕ) :
    (j : ℕ) → (Fin j → Fin m) → ((Fin n → X) × E) × R → ℂ
  | 0, _ => Ψ
  | j + 1, α =>
    if h : j < n then
      levelQ σ m ⟨j, h⟩ (α (Fin.last j)) (splitState Ψ σ m j (Fin.init α)) *ᵥ
        splitState Ψ σ m j (Fin.init α)
    else 0

/-- The projector `Q^{α^{j+1}}_{X_{≤j+1}R}` of Definition 6.1 (for `j < n`), acting on `X^n E R`. -/
noncomputable def splitProj (Ψ : ((Fin n → X) × E) × R → ℂ) (σ : Matrix E E ℂ) (m : ℕ) (j : ℕ)
    (h : j < n) (α : Fin (j + 1) → Fin m) :
    Matrix (((Fin n → X) × E) × R) (((Fin n → X) × E) × R) ℂ :=
  levelQ σ m ⟨j, h⟩ (α (Fin.last j)) (splitState Ψ σ m j (Fin.init α))

/-- `ρ_{X^nE} = tr_R |φ⟩⟨φ|` for a vector `φ` on `X^n E R`. -/
def stateXE (φ : ((Fin n → X) × E) × R → ℂ) : Matrix ((Fin n → X) × E) ((Fin n → X) × E) ℂ :=
  ptraceRight (proj φ)

/-- The length-`k` prefix `α^k` of a path `α^j` (`k ≤ j`). -/
def pre {m j : ℕ} (α : Fin j → Fin m) (k : ℕ) (hk : k ≤ j) : Fin k → Fin m :=
  fun i => α (Fin.castLE hk i)

/-- The leaf distribution `ω(α^n) := tr |Ψ^{α^n}⟩⟨Ψ^{α^n}|` on `[m]^n` (Lemma 6.3(ii)). -/
noncomputable def leafDist (Ψ : ((Fin n → X) × E) × R → ℂ) (σ : Matrix E E ℂ) (m : ℕ)
    (α : Fin n → Fin m) : ℝ :=
  normSq (splitState Ψ σ m n α)

/-- The path weight `v^S_ρ(T_n, α^n) = H(∅|E)_{ρ^{α^n}/σ} + Σ_{j∈S} H(X_j|X_{>j}E)_{ρ^{α^j}}` of the
split states (Figure 6); `S = [n]` gives the weight `v_ρ(α^n)` of Figure 4, the left side of (45). -/
noncomputable def pathWeight (Ψ : ((Fin n → X) × E) × R → ℂ) (σ : Matrix E E ℂ) (m : ℕ)
    (S : Finset (Fin n)) (α : Fin n → Fin m) : EReal :=
  entEmptyE (stateXE (splitState Ψ σ m n α)) σ +
    ∑ j ∈ S, entCoord j (above n (j.val + 1))
      (stateXE (splitState Ψ σ m (j.val + 1) (pre α (j.val + 1) j.isLt)))

/-- The value `v^S_ρ(T_n) = min_{α^n} v^S_ρ(T_n, α^n)` of the tree `T_n` (p. 30). -/
noncomputable def treeValue (Ψ : ((Fin n → X) × E) × R → ℂ) (σ : Matrix E E ℂ) (m : ℕ)
    (S : Finset (Fin n)) : EReal :=
  ⨅ α : Fin n → Fin m, pathWeight Ψ σ m S α

open Classical in
/-- The set `Γ(λ, S) ⊂ [m]^n` of `λ`-good paths (Definition 6.8, (58)): the `α^n` with
`H(∅|E)_{ρ^{α^n}/σ} + Σ_{j∈S} H(X_j|X_{>j}E)_{ρ^{α^j}} ≥ λ |S| log|X|`, for every real `λ`. -/
noncomputable def goodPaths (Ψ : ((Fin n → X) × E) × R → ℂ) (σ : Matrix E E ℂ) (m : ℕ)
    (lam : ℝ) (S : Finset (Fin n)) : Finset (Fin n → Fin m) :=
  Finset.univ.filter (fun α =>
    (((lam * S.card * Real.logb 2 (Fintype.card X)) : ℝ) : EReal) ≤ pathWeight Ψ σ m S α)

/-- The recombined states `|Ψ̂^{α^j}⟩ = Σ_{γ^n∈Γ, γ^j = α^j} |Ψ^{γ^n}⟩` (Definition 6.5), `j ≤ n`. -/
noncomputable def recState (Ψ : ((Fin n → X) × E) × R → ℂ) (σ : Matrix E E ℂ) (m : ℕ)
    (Γ : Finset (Fin n → Fin m)) (j : ℕ) (hj : j ≤ n) (α : Fin j → Fin m) :
    ((Fin n → X) × E) × R → ℂ :=
  ∑ γ ∈ Γ.filter (fun γ => pre γ j hj = α), splitState Ψ σ m n γ

/-- The path weight `v^S_ρ̂(T_n, α^n)` of the recombined states (Figure 6 with `ρ` replaced by
`ρ̂`). -/
noncomputable def recPathWeight (Ψ : ((Fin n → X) × E) × R → ℂ) (σ : Matrix E E ℂ) (m : ℕ)
    (Γ : Finset (Fin n → Fin m)) (S : Finset (Fin n)) (α : Fin n → Fin m) : EReal :=
  entEmptyE (stateXE (recState Ψ σ m Γ n le_rfl α)) σ +
    ∑ j ∈ S, entCoord j (above n (j.val + 1))
      (stateXE (recState Ψ σ m Γ (j.val + 1) j.isLt (pre α (j.val + 1) j.isLt)))

/-- The weighting `w^S_ρ̂(T_n, α^n) = H(∅|E)_{ρ̂^{α^n}/σ} + Σ_{j∈S} H(X_j|X_{>j∩S}E)_{ρ̂^{α^j}}`
(Figure 7). -/
noncomputable def recPathWeightW (Ψ : ((Fin n → X) × E) × R → ℂ) (σ : Matrix E E ℂ) (m : ℕ)
    (Γ : Finset (Fin n → Fin m)) (S : Finset (Fin n)) (α : Fin n → Fin m) : EReal :=
  entEmptyE (stateXE (recState Ψ σ m Γ n le_rfl α)) σ +
    ∑ j ∈ S, entCoord j (above n (j.val + 1) ∩ S)
      (stateXE (recState Ψ σ m Γ (j.val + 1) j.isLt (pre α (j.val + 1) j.isLt)))

/-- The value of the intermediate tree `T_j` (55), `j ∈ {0, …, n}`:
`w^S_ρ̂(T_j) = min_{α^j} [H(X_{>j∩S}|E)_{ρ̂^{α^j}/σ} + Σ_{i≤j, i∈S} H(X_i|X_{>i∩S}E)_{ρ̂^{α^i}}]`.
(Coordinate `i : Fin n` with `i.val < j` is the paper's `X_{i+1}` with `i + 1 ≤ j`.) -/
noncomputable def treeW (Ψ : ((Fin n → X) × E) × R → ℂ) (σ : Matrix E E ℂ) (m : ℕ)
    (Γ : Finset (Fin n → Fin m)) (S : Finset (Fin n)) (j : ℕ) (hj : j ≤ n) : EReal :=
  ⨅ α : Fin j → Fin m,
    (entXE (above n j ∩ S) (stateXE (recState Ψ σ m Γ j hj α)) σ +
      ∑ i ∈ S, if h : i.val < j then
        entCoord i (above n (i.val + 1) ∩ S)
          (stateXE (recState Ψ σ m Γ (i.val + 1) (by omega) (pre α (i.val + 1) h)))
      else 0)

/-- Standing assumptions of Section 6 (p. 27): `|Ψ⟩` is a unit vector on `X^n E R` (a purification
of the state `ρ_{X^nE} = tr_R |Ψ⟩⟨Ψ|`), `ρ_{X^nE}` is classical on `X^n`, `σ_E` is a nonnegative
operator with `supp ρ_E ⊆ supp σ_E` (footnote 14), and `m ≥ 1`. -/
structure Section6Setting (Ψ : ((Fin n → X) × E) × R → ℂ) (σ : Matrix E E ℂ) (m : ℕ) : Prop where
  unit : normSq Ψ = 1
  classical : IsClassicalOn (stateXE Ψ)
  sigma_nonneg : σ.PosSemidef
  supp : SuppLE (margE (stateXE Ψ)) σ
  m_pos : 1 ≤ m

end SampMinEnt


