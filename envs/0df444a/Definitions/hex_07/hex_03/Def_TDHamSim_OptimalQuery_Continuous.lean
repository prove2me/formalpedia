-- Prove2me | Definitions.hex_07.hex_03.Def_TDHamSim_OptimalQuery_Continuous
-- name    : TDHamSim_OptimalQuery_Continuous
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:05:14.080292+00:00
-- url     : https://prove2.me/theorems/0703ec9e-50a6-5ade-b6c3-c2264c506c7d
-- title:
--   Continuous-time-register transducer of Appendix A: O (63), K₀ (64), A₀, B, C₀, D (65), R (66), S (68), Φ, Γ (69), Q (72), U_M
-- statement:
--   Fix $M=2^p$, $\alpha,T$, and HAM-T$_M$ blocks $O_m=O_{mT/M}$ on $\mathcal H_A\otimes\mathcal H_S$. The private space is $\mathcal H_{\rm priv}=L^2([0,T];\mathcal H_A\otimes\mathcal H_S)$ (= $L^2([0,T])\otimes\mathcal H_A\otimes\mathcal H_S$). For $t\in I_m=[mT/M,(m+1)T/M)$ put $O_t=O_m$. Then:
--   - $O$ is the multiplication operator $(Of)(t)=O_tf(t)$ (63);
--   - $(K_0\otimes I)f(t)=\int_0^te^{-\alpha(t-s)}f(s)\,ds$ (64), and $\widehat\Pi_0=I\otimes\Pi_{A,0}$;
--   - $A_0=iI-2i\alpha\widehat\Pi_0(K_0\otimes I)\widehat\Pi_0$, $B\psi=\sqrt{2\alpha}\,e^{-\alpha t}\,|0\rangle_A\psi$, $C_0f=-i\sqrt{2\alpha}\int_0^Te^{-\alpha(T-s)}\langle0|_Af(s)\,ds$, $D=e^{-\alpha T}I$ (65);
--   - $R=\begin{pmatrix}D&C_0\\B&A_0\end{pmatrix}$ on $\mathcal H_S\oplus\mathcal H_{\rm priv}$ (66), $S=R(I\oplus O)$, and $A=A_0O$ is the private block of $S$ (68);
--   - $Q=(I+A^2)/2$ (72);
--   - $U_M(t,0)$ is the propagator of $H_M(t)=H(mT/M)$ ($t\in I_m$): for $t\in I_m$ it equals $e^{-i(t-mT/M)H(mT/M)}e^{-i(T/M)H((m-1)T/M)}\cdots e^{-i(T/M)H(0)}$, and $U_M=U_M(T,0)$;
--   - $\Phi\psi=\sqrt\alpha\,|0\rangle_A\,U_M(t,0)\psi$ and $\Gamma=\frac{I+iO}{\sqrt2}\Phi$ (69).
--
--   $P_N$ and $\widetilde U=\sum_{N=1}^{4q}\lambda_NP_N$ for this transducer are the reuse construction (27)–(28) with $S^\circ=R$ and the oracle $O$ (p. 34).
--
--   **Formalization Note** $L^2([0,T];\mathcal H_A\otimes\mathcal H_S)$ is the Bochner space `Lp _ 2 (volume.restrict [0,T])`. Each operator is written on a representative and mapped back to $L^2$ by `ofFun`, which takes the class of a square-integrable function on $[0,T]$ and returns $0$ otherwise. Every function built here is square integrable, so that branch is never taken. At $t=T$ (a null set) the sampling index is $M-1$. $U_M(t,0)$ is the explicit product of exponentials, the piecewise solution of $iU'=H_MU$, because a discontinuous $H_M$ has no everywhere-differentiable solution for the published `propagator` to select.
-- source:
--   Chen, Gao, Wang, Zhou, Time-Dependent Hamiltonian Simulation with Optimal Query Complexity, arXiv:2608.06094v1, Appendix A.1-A.2, (60)-(72), pp. 31-34

import Definitions.hex_d2.hex_97.Def_TDHamSim_OptimalQuery_Reuse

open scoped Matrix.Norms.L2Operator

/-!
The continuous-time-register transducer of Appendix A — Chen, Gao, Wang, Zhou,
*Time-Dependent Hamiltonian Simulation with Optimal Query Complexity*, arXiv:2608.06094v1,
Appendix A.1–A.2, (60)–(72), pp. 31–34.

Setting (p. 31): `M = 2^p` sampling intervals `I_m = [mT/M, (m+1)T/M)`, the piecewise-constant
Hamiltonian `H_M(t) = H(mT/M)` on `I_m`, the oracle blocks `O_t = O_{mT/M}` on `I_m`
(Hermitian unitary with compression `H_M(t)/α`, (60)–(61)). Public space `H_S`, private space
`H_priv = L²([0,T]) ⊗ H_A ⊗ H_S`.

**Formalization Note**
* `H_A ⊗ H_S` is `Ket (Bits a × Bits n)`; `L²([0,T]) ⊗ H_A ⊗ H_S` is the Bochner space
  `L²([0,T]; H_A ⊗ H_S)` = `MeasureTheory.Lp (Ket (Bits a × Bits n)) 2 (volume.restrict [0,T])`.
* Operators on the private space are written as functions of the representative `t ↦ f t` and
  turned back into `L²` classes by `ofFun`, which returns the class of the function when it is
  square integrable on `[0,T]` and `0` otherwise. Every function built below is square integrable
  on `[0,T]` (bounded kernels on a bounded interval, unitary multipliers), so the `0` branch is
  never taken for an `L²` input; it only makes the definitions total.
* The integrals are over subintervals of `[0,T]`, where an `L²([0,T])` function is integrable.
* `U_M(t,0)` is written as the time-ordered product of matrix exponentials that solves
  `i dU/dt = H_M(t) U` piecewise; the published `propagator` is not used for `H_M` because a
  discontinuous `H_M` has no everywhere-differentiable solution.
* At `t = T` (a null set) the sampling index is `M − 1`.
-/

namespace TDHamSim.OptimalQuery.Continuous

open MeasureTheory TDHamSim.QueryOptimal

/-- Lebesgue measure on `[0,T]`. -/
noncomputable abbrev μT (T : ℝ) : Measure ℝ := volume.restrict (Set.Icc 0 T)

/-- The private space `L²([0,T]) ⊗ H_A ⊗ H_S = L²([0,T]; H_A ⊗ H_S)`. -/
noncomputable abbrev L2 (a n : ℕ) (T : ℝ) := Lp (Ket (Bits a × Bits n)) 2 (μT T)

/-- The `L²([0,T])` class of a function (`0` if it is not square integrable on `[0,T]`). -/
noncomputable def ofFun {a n : ℕ} {T : ℝ} (g : ℝ → Ket (Bits a × Bits n)) : L2 a n T := by
  classical
  exact if h : MemLp g 2 (μT T) then h.toLp g else 0

/-- The sampling interval of `t`: `m` with `t ∈ [mT/M, (m+1)T/M)`, `M = 2^p` (`M − 1` at `t = T`). -/
noncomputable def sampleIndex (p : ℕ) (T t : ℝ) : Fin (2 ^ p) :=
  ⟨min ⌊t * (2 ^ p : ℕ) / T⌋₊ (2 ^ p - 1), by
    have : 1 ≤ 2 ^ p := Nat.one_le_two_pow
    omega⟩

/-- `O_t = O_{mT/M}` for `t ∈ I_m` (p. 31), from the HAM-T_M blocks `O m = O_{mT/M}`. -/
noncomputable def oracleAt {p a n : ℕ} (T : ℝ) (O : Fin (2 ^ p) → Mat (Bits a × Bits n))
    (t : ℝ) : Mat (Bits a × Bits n) :=
  O (sampleIndex p T t)

/-- The multiplication operator `O = ∫ |t⟩⟨t|_T ⊗ O_t dt`, (63), p. 31. -/
noncomputable def oracleMul {p a n : ℕ} (T : ℝ) (O : Fin (2 ^ p) → Mat (Bits a × Bits n))
    (f : L2 a n T) : L2 a n T :=
  ofFun (fun t => act (oracleAt T O t) (f t))

/-- `(K₀ ⊗ I_{AS}) f`, the Volterra operator (64), p. 31: `t ↦ ∫_0^t e^{−α(t−s)} f(s) ds`. -/
noncomputable def volterra {a n : ℕ} (α T : ℝ) (f : L2 a n T) : L2 a n T :=
  ofFun (fun t => ∫ s in (0 : ℝ)..t, ((Real.exp (-(α * (t - s))) : ℝ) : ℂ) • f s)

/-- `Π̂₀ = I_{L²} ⊗ Π_{A,0}` (p. 32). -/
noncomputable def projZero {a n : ℕ} {T : ℝ} (f : L2 a n T) : L2 a n T :=
  ofFun (fun t => act (ancProj a n) (f t))

/-- `A₀ = iI − 2iα Π̂₀ (K₀ ⊗ I_{AS}) Π̂₀`, (65), p. 32. -/
noncomputable def blockA0 {a n : ℕ} (α T : ℝ) (f : L2 a n T) : L2 a n T :=
  Complex.I • f - (2 * Complex.I * (α : ℂ)) • projZero (volterra α T (projZero f))

/-- `B = √(2α) ∫ e^{−αt} |t⟩_T |0⟩_A ⊗ I_S dt`, (65), p. 32. -/
noncomputable def blockB {a n : ℕ} (α T : ℝ) (ψ : Ket (Bits n)) : L2 a n T :=
  ofFun (fun t => ((Real.sqrt (2 * α) * Real.exp (-(α * t)) : ℝ) : ℂ) • act (iota a n) ψ)

/-- `C₀ = −i√(2α) ∫ e^{−α(T−s)} ⟨s|_T ⟨0|_A ⊗ I_S ds`, (65), p. 32. -/
noncomputable def blockC0 {a n : ℕ} (α T : ℝ) (f : L2 a n T) : Ket (Bits n) :=
  (-(Complex.I * (Real.sqrt (2 * α) : ℂ))) •
    ∫ s in (0 : ℝ)..T, ((Real.exp (-(α * (T - s))) : ℝ) : ℂ) • act (iota a n).conjTranspose (f s)

/-- `D = e^{−αT} I_S`, (65), p. 32. -/
noncomputable def blockD (n : ℕ) (α T : ℝ) (ψ : Ket (Bits n)) : Ket (Bits n) :=
  ((Real.exp (-(α * T)) : ℝ) : ℂ) • ψ

/-- `R = [[D, C₀], [B, A₀]]` on `H_S ⊕ H_priv`, (66), p. 32. It takes no oracle argument. -/
noncomputable def contR (a n : ℕ) (α T : ℝ) (x : Ket (Bits n) × L2 a n T) :
    Ket (Bits n) × L2 a n T :=
  (blockD n α T x.1 + blockC0 α T x.2, blockB α T x.1 + blockA0 α T x.2)

/-- `S = R (I ⊕ O)`, (68), p. 32: one application of the oracle on the private summand. -/
noncomputable def contS {p a n : ℕ} (α T : ℝ) (O : Fin (2 ^ p) → Mat (Bits a × Bits n))
    (x : Ket (Bits n) × L2 a n T) : Ket (Bits n) × L2 a n T :=
  contR a n α T (x.1, oracleMul T O x.2)

/-- The private-to-private block `A = A₀ O` of `S`, (68), p. 32. -/
noncomputable def contA {p a n : ℕ} (α T : ℝ) (O : Fin (2 ^ p) → Mat (Bits a × Bits n))
    (f : L2 a n T) : L2 a n T :=
  (contS α T O (0, f)).2

/-- `Q = (I + A²)/2`, (72), p. 33. -/
noncomputable def contQ {p a n : ℕ} (α T : ℝ) (O : Fin (2 ^ p) → Mat (Bits a × Bits n))
    (f : L2 a n T) : L2 a n T :=
  (1 / 2 : ℂ) • (f + contA α T O (contA α T O f))

/-- `e^{−iτK}`. -/
noncomputable def expStep {n : ℕ} (K : Mat (Bits n)) (τ : ℝ) : Mat (Bits n) :=
  NormedSpace.exp ((-(Complex.I * (τ : ℂ))) • K)

/-- `e^{−i(T/M)H((k−1)T/M)} ⋯ e^{−i(T/M)H(0)}`: the sampled evolution over the first `k`
intervals. -/
noncomputable def sampledPrefix {n : ℕ} (H : ℝ → Mat (Bits n)) (T : ℝ) (p k : ℕ) :
    Mat (Bits n) :=
  ((List.range k).map fun l => expStep (H (grid (2 ^ p) T l)) (T / (2 ^ p : ℕ))).foldl
    (fun acc U => U * acc) 1

/-- `U_M(t,0)`, the propagator generated by `H_M` (p. 31): for `t ∈ I_m`,
`e^{−i(t − mT/M)H(mT/M)} e^{−i(T/M)H((m−1)T/M)} ⋯ e^{−i(T/M)H(0)}`. -/
noncomputable def sampledProp {n : ℕ} (H : ℝ → Mat (Bits n)) (T : ℝ) (p : ℕ) (t : ℝ) :
    Mat (Bits n) :=
  let m := sampleIndex p T t
  expStep (H (grid (2 ^ p) T m)) (t - grid (2 ^ p) T m) * sampledPrefix H T p m

/-- `U_M = U_M(T,0)` (p. 31). -/
noncomputable def UM {n : ℕ} (H : ℝ → Mat (Bits n)) (T : ℝ) (p : ℕ) : Mat (Bits n) :=
  sampledProp H T p T

/-- `Φ = √α ∫ |t⟩_T |0⟩_A ⊗ U_M(t,0) dt`, (69), p. 32. -/
noncomputable def contPhi {a n : ℕ} (H : ℝ → Mat (Bits n)) (α T : ℝ) (p : ℕ)
    (ψ : Ket (Bits n)) : L2 a n T :=
  ofFun (fun t => ((Real.sqrt α : ℝ) : ℂ) • act (iota a n) (act (sampledProp H T p t) ψ))

/-- The catalyst map `Γ = ((I + iO)/√2) Φ`, (69), p. 32. -/
noncomputable def contGamma {p a n : ℕ} (H : ℝ → Mat (Bits n)) (α T : ℝ)
    (O : Fin (2 ^ p) → Mat (Bits a × Bits n)) (ψ : Ket (Bits n)) : L2 a n T :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (contPhi H α T p ψ + Complex.I • oracleMul T O (contPhi H α T p ψ))

/-- `P_N` of (28) for the continuous transducer (p. 34): the reuse circuit with `S° = R` and the
oracle `O` of (63). -/
noncomputable def contReuseP {p a n : ℕ} (N : ℕ) [NeZero N] (α T : ℝ)
    (O : Fin (2 ^ p) → Mat (Bits a × Bits n)) (F : Matrix (Fin N) (Fin N) ℂ) : Mat (Bits n) :=
  reuseMat (contR a n α T) (oracleMul T O) F

/-- `Ũ = Σ_{N=1}^{4q} λ_N P_N` for the continuous transducer (p. 34). -/
noncomputable def contUTilde {p a n : ℕ} (q : ℕ) (α T : ℝ)
    (O : Fin (2 ^ p) → Mat (Bits a × Bits n)) (Fs : (N : ℕ) → Matrix (Fin N) (Fin N) ℂ) :
    Mat (Bits n) :=
  ∑ r ∈ Finset.range (4 * q), (lambda q (r + 1) : ℂ) • contReuseP (r + 1) α T O (Fs (r + 1))

end TDHamSim.OptimalQuery.Continuous


