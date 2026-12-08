-- Prove2me | Definitions.hex_41.hex_90.Def_BPQMLDPC_Ensembles
-- name    : BPQMLDPC_Ensembles
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:23:11.756102+00:00
-- url     : https://prove2.me/theorems/4190d70c-4bfb-56ec-9fcc-506a1933501e
-- title:
--   The random regular and irregular $q$-ary LDPC ensembles, $P_{\rm block}(N,W)$, admissible blocklengths and $\ell(N)$
-- statement:
--   1. **Regular ensemble** (Section 4.1): $N$ variable nodes with $d_v$ sockets, $m=Nd_v/d_c$ check nodes with $d_c$ sockets, a uniformly random socket matching, and independent uniform coefficients in $[q]\setminus\{0\}$ on the edges. Ensemble averages and probabilities are uniform averages over (matching, coefficients).
--   2. $P_{\rm block}(N,W)=\mathbb E_{C_N}[P(C_N,W)]$ (Eq. (18)) for the decoder of Section 4 at depth $\ell$, the canonical PSC with eigen list $\lambda$, and outgoing edges and decoding order chosen as functions of the Tanner graph.
--   3. **Admissible blocklengths**: limits $N\to\infty$ are taken along $\{N:d_c\mid Nd_v\}$, where $m$ is an integer. The depth is $\ell(N)=\lfloor\tau\log\log N\rfloor$ (natural logarithm; $0$ where $\tau\log\log N<0$).
--   4. **Irregular ensemble** $E_N(L,P)$ (Appendix A): $m=NL'(1)/P'(1)$; admissible $N$ are those for which $NL_i$, $m$ and $mP_j$ are integers; degree sequences with exactly $NL_k$ variable nodes and $mP_k$ check nodes of degree $k$ are assigned uniformly, sockets matched uniformly, coefficients i.i.d. uniform nonzero. $P^{L,P}_{\rm block}(N,W)=\mathbb E_{C_N\sim E_N(L,P)}[P(C_N,W)]$. $d_{v,\max}$, $d_{c,\max}$ and $\alpha_{\max}=\max\{1,(d_{v,\max}-1)(d_{c,\max}-1)\}$.
--
--   **Formalization Note** For a non-admissible $N$ the sample space is empty and every average is $0$; the theorems take limits along admissible $N$ only, so these values never enter. $m$ is stored as $\lfloor NL'(1)/P'(1)\rfloor$, exact along admissible $N$.
-- source:
--   A. Mandal, C. Piveteau, J. M. Renes, H. D. Pfister, Quantum Message Passing Convergence and Vanishing Block-Error Probability for Random LDPC Codes, arXiv:2609.05857v2, Section 4.1 (p. 19), Section 6 (Eq. (18), p. 25; Theorem 30, p. 28), Appendix A (pp. 31, 33)

import Mathlib
import Definitions.hex_52.hex_e4.Def_BPQMLDPC_Trees
import Definitions.hex_55.hex_24.Def_BPQMLDPC_Decoder

/-!
# Random regular and irregular q-ary LDPC ensembles and their block-error probabilities

Mandal, Piveteau, Renes, Pfister, arXiv:2609.05857v2, Section 4.1 (the socket construction,
PDF p. 19), Section 6 (`P_block(N, W)`, Eq. (18), PDF p. 25; `ℓ(N) = ⌊τ log log N⌋`, PDF p. 28) and
Appendix A (`E_N(L, P)`, `P^{L,P}_block`, `α_max`, PDF pp. 31, 33).
-/

noncomputable section

namespace BPQMLDPC

open Finset QaryBPQM

/-! ## The regular ensemble -/

/-- A **socket matching** of the `(d_v, d_c)`-regular ensemble with `N` variable nodes and
`m = N d_v / d_c` check nodes (Section 4.1, PDF p. 19): a bijection between the `N d_v` variable
sockets and the `m d_c` check sockets. It exists only when `d_c ∣ N d_v`; the ensemble samples it
uniformly. -/
abbrev RegSample (N dv dc : ℕ) : Type :=
  (Σ _ : Fin N, Fin dv) ≃ (Σ _ : Fin (N * dv / dc), Fin dc)

/-- The edge coefficients of the regular ensemble: one nonzero element of `𝔽_q` (a unit of
`ZMod q`) per edge (= variable socket), i.i.d. uniform (PDF p. 19). -/
abbrev RegCoef (q N dv : ℕ) : Type := (Σ _ : Fin N, Fin dv) → (ZMod q)ˣ

/-- The `(d_v, d_c)`-regular Tanner multigraph of a socket matching. -/
def regTanner {N dv dc : ℕ} (σ : RegSample N dv dc) : Tanner N (N * dv / dc) :=
  ⟨fun _ => dv, fun _ => dc, σ⟩

/-- The **ensemble average** `E_{C_N}[f]` over the regular q-ary LDPC ensemble (PDF pp. 19, 25):
uniform socket matching and independent uniform nonzero coefficients. -/
def regAvg {q : ℕ} [NeZero q] {N dv dc : ℕ} (f : RegSample N dv dc → RegCoef q N dv → ℝ) : ℝ :=
  (Fintype.card (RegSample N dv dc) : ℝ)⁻¹ * (Fintype.card (RegCoef q N dv) : ℝ)⁻¹ *
    ∑ σ : RegSample N dv dc, ∑ a : RegCoef q N dv, f σ a

/-- The **ensemble probability** of an event of the regular ensemble. -/
def regProb {q : ℕ} [NeZero q] {N dv dc : ℕ} (E : RegSample N dv dc → RegCoef q N dv → Prop) :
    ℝ := by
  classical
  exact regAvg (fun σ a => if E σ a then 1 else 0)

/-- The **ensemble-average block-error probability** `P_block(N, W) = E_{C_N}[P(C_N, W)]`
(Eq. (18), PDF p. 25) of the decoder of Section 4 with depth `ℓ`, for the canonical symmetric PSC
with eigen list `λ`, on the regular ensemble. The decoder's outgoing edges `out σ i` and decoding
order `ord σ` are chosen as functions of the Tanner graph (the socket matching). -/
def Pblock {q : ℕ} [NeZero q] (lam : ZMod q → ℝ) (dv dc ℓ N : ℕ)
    (out : RegSample N dv dc → Fin N → Fin dv) (ord : RegSample N dv dc → Equiv.Perm (Fin N)) :
    ℝ :=
  regAvg (q := q) fun σ a => condBlockErr lam (regTanner σ) a ℓ (out σ) (ord σ)

/-- **Admissible blocklengths** of the regular ensemble: the limit `N → ∞` along `N` with
`d_c ∣ N d_v` (so that `m = N d_v / d_c` is an integer). -/
def admFilter (dv dc : ℕ) : Filter ℕ :=
  Filter.atTop ⊓ Filter.principal {N : ℕ | dc ∣ N * dv}

/-- The decoding depth `ℓ(N) = ⌊τ log log N⌋` (Theorem 30, PDF p. 28), natural logarithm, with
`⌊·⌋₊` (so `ℓ(N) = 0` when `τ log log N < 0`). -/
def depthLL (τ : ℝ) (N : ℕ) : ℕ :=
  ⌊τ * Real.log (Real.log (N : ℝ))⌋₊

/-! ## The irregular ensemble (Appendix A) -/

/-- The number `m = N L′(1)/P′(1)` of check nodes of the irregular ensemble (PDF p. 31), as the
floor; it is exact along admissible blocklengths. -/
def irrM (L P : ℕ →₀ ℝ) (N : ℕ) : ℕ :=
  ⌊(N : ℝ) * dist'1 L / dist'1 P⌋₊

/-- **Admissible blocklengths** of `E_N(L, P)` (PDF p. 31): the prescribed node counts `N L_i` and
`m P_j`, and `m = N L′(1)/P′(1)`, are integers. -/
def IrrAdmissible (L P : ℕ →₀ ℝ) (N : ℕ) : Prop :=
  (∀ k, ∃ n : ℕ, (n : ℝ) = N * L k) ∧ ((irrM L P N : ℕ) : ℝ) = N * dist'1 L / dist'1 P ∧
    ∀ k, ∃ n : ℕ, (n : ℝ) = (irrM L P N : ℝ) * P k

/-- The limit `N → ∞` along the admissible blocklengths of `E_N(L, P)`. -/
def admFilterIrr (L P : ℕ →₀ ℝ) : Filter ℕ :=
  Filter.atTop ⊓ Filter.principal {N : ℕ | IrrAdmissible L P N}

/-- **Degree assignments** of `E_N(L, P)` (PDF p. 31): variable degrees with exactly `N L_k` nodes of
degree `k` and check degrees with exactly `m P_k` nodes of degree `k` (all degrees are at most the
largest degree in the supports). -/
def DegAssign (L P : ℕ →₀ ℝ) (N : ℕ) : Type :=
  {d : (Fin N → Fin (degBound L P P + 1)) × (Fin (irrM L P N) → Fin (degBound L P P + 1)) //
    (∀ k, ((Finset.univ.filter fun i => d.1 i = k).card : ℝ) = N * L k) ∧
      ∀ k, ((Finset.univ.filter fun s => d.2 s = k).card : ℝ) = (irrM L P N : ℝ) * P k}

noncomputable instance (L P : ℕ →₀ ℝ) (N : ℕ) : Fintype (DegAssign L P N) := by
  classical
  unfold DegAssign
  infer_instance

/-- The socket matchings of a degree assignment. -/
abbrev IrrMatch {L P : ℕ →₀ ℝ} {N : ℕ} (d : DegAssign L P N) : Type :=
  (Σ i : Fin N, Fin (d.1.1 i).val) ≃ (Σ s : Fin (irrM L P N), Fin (d.1.2 s).val)

/-- The edge coefficients of a degree assignment (one nonzero element of `𝔽_q` per edge). -/
abbrev IrrCoef (q : ℕ) {L P : ℕ →₀ ℝ} {N : ℕ} (d : DegAssign L P N) : Type :=
  (Σ i : Fin N, Fin (d.1.1 i).val) → (ZMod q)ˣ

/-- The Tanner multigraph of a degree assignment and a socket matching. -/
def irrTanner {L P : ℕ →₀ ℝ} {N : ℕ} (d : DegAssign L P N) (σ : IrrMatch d) :
    Tanner N (irrM L P N) :=
  ⟨fun i => (d.1.1 i).val, fun s => (d.1.2 s).val, σ⟩

/-- The **ensemble average over `E_N(L, P)`** (PDF p. 31): the degree sequences are assigned
uniformly to the nodes, the sockets are matched uniformly, and the edge coefficients are
independent and uniform on `[q] ∖ {0}`. -/
def irrAvg {q : ℕ} [NeZero q] {L P : ℕ →₀ ℝ} {N : ℕ}
    (f : (d : DegAssign L P N) → IrrMatch d → IrrCoef q d → ℝ) : ℝ :=
  (Fintype.card (DegAssign L P N) : ℝ)⁻¹ * ∑ d : DegAssign L P N,
    ((Fintype.card (IrrMatch d) : ℝ)⁻¹ * ∑ σ : IrrMatch d,
      ((Fintype.card (IrrCoef q d) : ℝ)⁻¹ * ∑ a : IrrCoef q d, f d σ a))

/-- The **ensemble probability** of an event of `E_N(L, P)`. -/
def irrProb {q : ℕ} [NeZero q] {L P : ℕ →₀ ℝ} {N : ℕ}
    (E : (d : DegAssign L P N) → IrrMatch d → IrrCoef q d → Prop) : ℝ := by
  classical
  exact irrAvg (fun d σ a => if E d σ a then 1 else 0)

/-- The **ensemble-average block-error probability** `P^{L,P}_block(N, W) = E_{C_N ∼ E_N(L,P)}[P(C_N, W)]`
(Appendix A.2, PDF p. 33) of the decoder of Section 4 with depth `ℓ`, for the canonical symmetric
PSC with eigen list `λ`; outgoing edges and decoding order are functions of the Tanner graph. -/
def PblockIrr {q : ℕ} [NeZero q] (lam : ZMod q → ℝ) (L P : ℕ →₀ ℝ) (ℓ N : ℕ)
    (out : (d : DegAssign L P N) → IrrMatch d → (i : Fin N) → Fin (d.1.1 i).val)
    (ord : (d : DegAssign L P N) → IrrMatch d → Equiv.Perm (Fin N)) : ℝ :=
  irrAvg (q := q) fun d σ a => condBlockErr lam (irrTanner d σ) a ℓ (out d σ) (ord d σ)

/-- `d_{v,max} = max{i : L_i > 0}` (and `d_{c,max}` for `P`) (PDF p. 33). -/
def maxDeg (f : ℕ →₀ ℝ) : ℕ :=
  f.support.sup id

/-- `α_max = max{1, (d_{v,max} − 1)(d_{c,max} − 1)}` (PDF p. 33). -/
def alphaMax (L P : ℕ →₀ ℝ) : ℝ :=
  max 1 (((maxDeg L : ℝ) - 1) * ((maxDeg P : ℝ) - 1))

end BPQMLDPC


