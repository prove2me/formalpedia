-- Prove2me | Definitions.hex_21.hex_38.Def_SharpQCap_Examples
-- name    : SharpQCap_Examples
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:11:03.768824+00:00
-- url     : https://prove2.me/theorems/2138aa2c-2bb5-55a0-b4d5-b0a8c56719da
-- title:
--   Erasure, Pauli, depolarizing and multilevel amplitude-damping channels $\Omega[\eta]$; $\beta(p)$, $U_P(p)$ and the degrader Kraus operators $L_k$
-- statement:
--   1. **Erasure channel** (Eq. (39)): for $p\in[0,1]$, $\mathcal E_{p,d}(\rho)=(1-p)\rho\oplus p\,\mathrm{Tr}(\rho)|e\rangle\langle e|$ from $\mathbb C^d$ to $\mathbb C^d\oplus\mathbb C|e\rangle$, with Kraus operators $\sqrt{1-p}\,\iota$ and $\sqrt p\,|e\rangle\langle i|$.
--   2. **Pauli channel** $\Lambda_p(\rho)=\sum_{i=0}^3p_i\sigma_i\rho\sigma_i$ for a probability vector $p$ ($\sigma_0=I$, $\sigma_1=X$, $\sigma_2=Y$, $\sigma_3=Z$); $\beta(p)=\sum_{1\le i<j\le3}(\sqrt{p_i}+\sqrt{p_j})^2$ (Eq. (47)); $U_P(p)=0$ if $\Lambda_p$ is antidegradable and $1-\beta(p)$ otherwise (Eq. (48)).
--   3. **Depolarizing channel** $\mathcal P_p(\rho)=(1-p)\rho+\frac p3\sum_{i=1}^3\sigma_i\rho\sigma_i$, the Pauli channel of $(1-p,p/3,p/3,p/3)$, for $p\in[0,1]$.
--   4. **Multilevel amplitude damping** (Eq. (52)): for $\eta\in[0,1]$, $\Omega[\eta]$ on $\mathbb C^d$ has Kraus operators $K_0=|0\rangle\langle0|+\sqrt{1-\eta}|1\rangle\langle1|+\sum_{k\ge2}|k\rangle\langle k|$, $K_1=\sqrt\eta|0\rangle\langle1|$, in this order, so its complementary channel is that of $V_\eta=K_0\otimes|0\rangle_E+K_1\otimes|1\rangle_E$.
--   5. With $\gamma=\eta/(1-\eta)$: $L_0=|0\rangle_E\langle0|+\sqrt\gamma|1\rangle_E\langle1|$, $L_1=\sqrt{1-\gamma}|0\rangle_E\langle1|$, $L_k=|0\rangle_E\langle k|$ for $k=2,\dots,d-1$ (Eq. (56)).
--
--   **Formalization Note.** Each channel takes the range hypotheses of its parameters as arguments (it is a channel only there); the Kraus completeness is proved in the module. The flag $|e\rangle$ is `none : Option (Fin d)`; $|0\rangle,|1\rangle$ are the basis vectors of index $0$ and $1$ of `Fin d`. $U_P$ uses classical decidability of antidegradability.
-- source:
--   Kondra, Brinster, Kampermann, Bruß, Wyderka, Sharp Quantum Capacity Thresholds, arXiv:2608.01308v1, Cor. 6, Eq. (39), p. 6; Sec. VI, Eqs. (47)–(49), p. 8; Sec. VII, Eqs. (52), (56), pp. 8–9

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_90.hex_ff.Def_SharpQCap_Channels

/-!
# The erasure, Pauli, depolarizing and multilevel amplitude-damping channels

Kondra, Brinster, Kampermann, Bruß, Wyderka, arXiv:2608.01308v1:

* Corollary 6, p. 6: "`E_{p,d}(ρ) := (1 − p)ρ ⊕ p Tr(ρ)|e⟩⟨e|` (39) be the `d`-dimensional erasure
  channel, with `|e⟩` an erasure flag orthogonal to the input space", `p ∈ [0, 1]`.
* Sec. VI, p. 8: "a qubit Pauli channel `Λ_p(ρ) = ∑_{i=0}^3 pᵢ σᵢ ρ σᵢ` with `p₀ ≥ pᵢ > 0` for
  `i = 1, 2, 3`, set `β(p) := ∑_{1≤i<j≤3} (√pᵢ + √pⱼ)²` (47). … `Q_exp(†)(Λ_p) ≤ U_P(p) = 0` if
  `Λ_p` is antidegradable, `1 − β(p)` if `Λ_p` is not antidegradable (48)." "the depolarizing
  channel `P_p(ρ) = (1 − p)ρ + (p/3) ∑_{i=1}^3 σᵢρσᵢ` with `0 ≤ p ≤ 3/4`".
* Sec. VII, pp. 8–9: "Let `d ≥ 3`, fix an orthonormal basis `{|0⟩, …, |d − 1⟩}`, and for
  `η ∈ [0, 1]` define the multilevel amplitude-damping channel `Ω[η]` by Kraus operators
  `K₀ := |0⟩⟨0| + √(1 − η)|1⟩⟨1| + ∑_{k=2}^{d−1} |k⟩⟨k|`, `K₁ := √η |0⟩⟨1|` (52)." "Use the
  Stinespring isometry `V_η = K₀ ⊗ |0⟩_E + K₁ ⊗ |1⟩_E`. For `0 ≤ η ≤ 1/2`, put `γ = η/(1 − η)`
  and define a channel `D_η : B → E` by the Kraus operators `L₀ := |0⟩_E⟨0|_B + √γ |1⟩_E⟨1|_B`,
  `L₁ := √(1 − γ) |0⟩_E⟨1|_B`, `L_k := |0⟩_E⟨k|_B`, `k = 2, …, d − 1` (56)."

Each channel is a published Kraus-form `WildeQIT.QChannel`; its parameters come with the range
hypotheses under which the Kraus family is complete (the channel is only defined there). The
Kraus family of `Ω[η]` is indexed by `Fin 2` in the order `(K₀, K₁)`, so the complementary channel
`compl` of `Def_SharpQCap_Channels` is exactly the complement of `V_η` with `E = Fin 2`.
-/

open Matrix

namespace SharpQCap

open WildeQIT

/-! ### The erasure channel `E_{p,d}` -/

/-- Kraus operators of `E_{p,d}` on `Fin d → Option (Fin d)` (`none` is the flag `|e⟩`):
`√(1 − p)·(embedding)` and `√p |e⟩⟨i|`, `i ∈ Fin d`. -/
noncomputable def erasureKraus (d : ℕ) (p : ℝ) : Option (Fin d) → Matrix (Option (Fin d)) (Fin d) ℂ
  | none => Matrix.of fun b a => if b = some a then (Real.sqrt (1 - p) : ℂ) else 0
  | some i => Matrix.of fun b a => if b = none ∧ a = i then (Real.sqrt p : ℂ) else 0

lemma erasureKraus_complete (d : ℕ) (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    ∑ s, (erasureKraus d p s)ᴴ * erasureKraus d p s = 1 := by
  ext a a'
  by_cases h : a = a'
  · subst h
    simp [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_option, erasureKraus,
      Complex.conj_ofReal, cSqrt_mul_self h0, cSqrt_mul_self (sub_nonneg.mpr h1)]
  · simp [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_option, erasureKraus, h,
      Matrix.one_apply_ne h]
    exact Or.inl (fun h' => absurd h'.symm h)

/-- **The `d`-dimensional erasure channel** `E_{p,d}(ρ) = (1 − p)ρ ⊕ p Tr(ρ)|e⟩⟨e|` (Eq. (39)),
`p ∈ [0, 1]`, output space `ℂ^d ⊕ ℂ|e⟩` indexed by `Option (Fin d)` (`none` = `|e⟩`). -/
noncomputable def erasure (d : ℕ) (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    QChannel (Fin d) (Option (Fin d)) where
  ι := Option (Fin d)
  K := erasureKraus d p
  complete := erasureKraus_complete d p h0 h1

/-! ### Pauli and depolarizing channels -/

/-- The Pauli matrices `σ₀ = I`, `σ₁ = X`, `σ₂ = Y`, `σ₃ = Z`. -/
def pauli : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![1, 0; 0, 1], !![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]

lemma pauli_sq (i : Fin 4) : (pauli i)ᴴ * pauli i = 1 := by
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]

/-- Kraus operators `√pᵢ σᵢ` of `Λ_p`. -/
noncomputable def pauliKraus (p : Fin 4 → ℝ) (i : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Real.sqrt (p i) : ℂ) • pauli i

lemma pauliKraus_complete (p : Fin 4 → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    ∑ i, (pauliKraus p i)ᴴ * pauliKraus p i = 1 := by
  have : ∀ i, (pauliKraus p i)ᴴ * pauliKraus p i = (p i : ℂ) • 1 := by
    intro i
    simp only [pauliKraus, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, pauli_sq,
      smul_smul, RCLike.star_def, Complex.conj_ofReal, cSqrt_mul_self (hp i)]
  simp only [this, ← Finset.sum_smul]
  rw [← Complex.ofReal_sum, hs]; simp

/-- **The qubit Pauli channel** `Λ_p(ρ) = ∑_{i=0}^3 pᵢ σᵢ ρ σᵢ` for a probability vector `p`. -/
noncomputable def pauliChannel (p : Fin 4 → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    QChannel (Fin 2) (Fin 2) where
  ι := Fin 4
  K := pauliKraus p
  complete := pauliKraus_complete p hp hs

/-- `β(p) = ∑_{1≤i<j≤3} (√pᵢ + √pⱼ)²` (Eq. (47)). -/
noncomputable def beta (p : Fin 4 → ℝ) : ℝ :=
  (Real.sqrt (p 1) + Real.sqrt (p 2)) ^ 2 + (Real.sqrt (p 1) + Real.sqrt (p 3)) ^ 2 +
    (Real.sqrt (p 2) + Real.sqrt (p 3)) ^ 2

open Classical in
/-- `U_P(p)` of Eq. (48): `0` if `Λ_p` is antidegradable, `1 − β(p)` otherwise. -/
noncomputable def UP (p : Fin 4 → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) : ℝ :=
  if IsAntidegradable (pauliChannel p hp hs) then 0 else 1 - beta p

/-- The Pauli probability vector `(1 − p, p/3, p/3, p/3)` of the depolarizing channel. -/
noncomputable def depolVec (p : ℝ) : Fin 4 → ℝ :=
  ![1 - p, p / 3, p / 3, p / 3]

lemma depolVec_nonneg (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : ∀ i, 0 ≤ depolVec p i := by
  intro i; fin_cases i <;> simp [depolVec] <;> linarith

lemma depolVec_sum (p : ℝ) : ∑ i, depolVec p i = 1 := by
  simp [depolVec, Fin.sum_univ_four]; ring

/-- **The qubit depolarizing channel** `P_p(ρ) = (1 − p)ρ + (p/3) ∑_{i=1}^3 σᵢρσᵢ`,
the Pauli channel of `(1 − p, p/3, p/3, p/3)`. -/
noncomputable def depolarizing (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : QChannel (Fin 2) (Fin 2) :=
  pauliChannel (depolVec p) (depolVec_nonneg p h0 h1) (depolVec_sum p)

/-! ### The multilevel amplitude-damping channel `Ω[η]` -/

/-- Kraus operators (52) of `Ω[η]` on `ℂ^d` (basis `Fin d`; `|0⟩`, `|1⟩` are the basis vectors of
index `0` and `1`): `K₀ = |0⟩⟨0| + √(1 − η)|1⟩⟨1| + ∑_{k≥2} |k⟩⟨k|`, `K₁ = √η |0⟩⟨1|`. -/
noncomputable def omegaKraus (d : ℕ) (η : ℝ) : Fin 2 → Matrix (Fin d) (Fin d) ℂ :=
  ![Matrix.of fun i j => if i = j then (if i.val = 1 then (Real.sqrt (1 - η) : ℂ) else 1) else 0,
    Matrix.of fun i j => if i.val = 0 ∧ j.val = 1 then (Real.sqrt η : ℂ) else 0]

lemma sum_val_zero {d : ℕ} (hd : 0 < d) (c : ℂ) :
    ∑ k : Fin d, (if k.val = 0 then c else 0) = c := by
  rw [Finset.sum_eq_single ⟨0, hd⟩]
  · simp
  · intro k _ hk; rw [if_neg]; intro h; exact hk (Fin.ext h)
  · simp

lemma omegaKraus_complete (d : ℕ) (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    ∑ k, (omegaKraus d η k)ᴴ * omegaKraus d η k = 1 := by
  ext a b
  simp only [Fin.sum_univ_two, Matrix.add_apply, Matrix.mul_apply, conjTranspose_apply, omegaKraus,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply, RCLike.star_def]
  have e0 : ∑ k : Fin d, (starRingEnd ℂ)
        (if k = a then (if k.val = 1 then (Real.sqrt (1 - η) : ℂ) else 1) else 0)
      * (if k = b then (if k.val = 1 then (Real.sqrt (1 - η) : ℂ) else 1) else 0)
      = if a = b then (if a.val = 1 then ((1 - η : ℝ) : ℂ) else 1) else 0 := by
    rw [Finset.sum_eq_single a]
    · by_cases hab : a = b
      · subst hab; by_cases ha : a.val = 1
        · simp [ha, Complex.conj_ofReal, cSqrt_mul_self (sub_nonneg.mpr h1)]
        · simp [ha]
      · simp [hab]
    · intro k _ hk; simp [hk]
    · simp
  have e1 : ∑ k : Fin d, (starRingEnd ℂ) (if k.val = 0 ∧ a.val = 1 then (Real.sqrt η : ℂ) else 0)
      * (if k.val = 0 ∧ b.val = 1 then (Real.sqrt η : ℂ) else 0)
      = if a.val = 1 ∧ b.val = 1 then (η : ℂ) else 0 := by
    by_cases ha : a.val = 1
    · by_cases hb : b.val = 1
      · have hd : 0 < d := a.pos
        simp only [ha, hb, and_true, if_true]
        rw [← sum_val_zero hd (η : ℂ)]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : k.val = 0
        · simp [hk, Complex.conj_ofReal, cSqrt_mul_self h0]
        · simp [hk]
      · simp [hb]
    · simp [ha]
  rw [e0, e1, Matrix.one_apply]
  by_cases hab : a = b
  · subst hab; by_cases ha : a.val = 1
    · simp [ha]
    · simp [ha]
  · have : ¬ (a.val = 1 ∧ b.val = 1) := fun h => hab (Fin.ext (h.1.trans h.2.symm))
    simp [hab, this]

/-- **The multilevel amplitude-damping channel** `Ω[η]` on `ℂ^d`, `η ∈ [0, 1]` (Eq. (52)). Its
Kraus family is `(K₀, K₁)` indexed by `Fin 2`, so its complementary channel is that of
`V_η = K₀ ⊗ |0⟩_E + K₁ ⊗ |1⟩_E`. -/
noncomputable def omega (d : ℕ) (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) : QChannel (Fin d) (Fin d) where
  ι := Fin 2
  K := omegaKraus d η
  complete := omegaKraus_complete d η h0 h1

/-- The Kraus operators (56) of the degrading map `D_η : B → E` (`E = ℂ²`, basis `Fin 2`), with
`γ = η/(1 − η)`: `L₀ = |0⟩⟨0| + √γ |1⟩⟨1|`, `L₁ = √(1 − γ) |0⟩⟨1|`, `L_k = |0⟩⟨k|` for
`k = 2, …, d − 1`; the family is indexed by `k : Fin d`. -/
noncomputable def omegaDegraderKraus (d : ℕ) (η : ℝ) (k : Fin d) : Matrix (Fin 2) (Fin d) ℂ :=
  let γ := η / (1 - η)
  if k.val = 0 then
    Matrix.of fun e b =>
      if e = 0 ∧ b.val = 0 then 1 else if e = 1 ∧ b.val = 1 then (Real.sqrt γ : ℂ) else 0
  else if k.val = 1 then
    Matrix.of fun e b => if e = 0 ∧ b.val = 1 then (Real.sqrt (1 - γ) : ℂ) else 0
  else
    Matrix.of fun e b => if e = 0 ∧ b = k then 1 else 0

end SharpQCap


