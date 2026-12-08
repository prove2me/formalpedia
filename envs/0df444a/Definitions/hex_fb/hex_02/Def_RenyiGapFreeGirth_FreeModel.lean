-- Prove2me | Definitions.hex_fb.hex_02.Def_RenyiGapFreeGirth_FreeModel
-- name    : RenyiGapFreeGirth_FreeModel
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:19:10.163395+00:00
-- url     : https://prove2.me/theorems/fb02c840-1187-5750-9c9d-3a57a883be2d
-- title:
--   The free model $G=(F_k^\gamma)^r$, branch labels, tests $T_A,L_z$, $\tau_G$, condition (62), bounds (54), profiles $v_{\gamma,K},w$, $M_{\gamma,K}$, constants (76)-(77), encoding $c_{ij}$
-- statement:
--   Let $k\ge1,\gamma\ge2,r\ge1$, $G=(F_k^\gamma)^r=\prod_{\beta\le r}\prod_{\alpha\le\gamma}F_k^{(\alpha,\beta)}$, $K=2\gamma k$, $D=K^r$ (48). The alphabet is $S=\{g_{j,\alpha}^{\varepsilon}\}$ and $W=S^r$; for $s\in W$, $g_s\in G$ has the letter $g_{j_\beta}^{\varepsilon_\beta}$ on leg $(\alpha_\beta,\beta)$ and $e$ elsewhere (49). $\mathcal A_D$ is the set of Hermitian zero-diagonal $D\times D$ matrices. For a real orthogonal representation $\pi:G\to O(n)$ put $W_s=\pi(g_s)$, $T_A=\sum_{s\ne t}A_{st}W_s^*W_t$, $L_z=\sum_sz_sW_s$ (53); the free tests $T^f_A=\sum_{s\ne t}A_{st}u_s^*u_t$, $L^f_z=\sum_sz_su_s$ live in the group algebra with $u_s=\lambda_G(g_s)$ (51), and $\tau_G(T)=\langle e_e,Te_e\rangle$. Condition (62): $\tau_n(\pi(x))=1_{\{x=e\}}$ whenever every leg of $x$ has reduced length $\le4$. The compression bounds (54) are $\|FT_AF\|\le C\|A\|_{HS}$ ($A\in\mathcal A_D$) and $FL_z^*L_zF\preceq B\|z\|_2^2I_n$ ($z\in\mathbb C^D$). The Bell profile (60) is $v_{\gamma,K}=(1/K,(2/K^2)^{\times(\gamma-1)K^2/(2\gamma)},(1/K^2)^{\times(K^2/\gamma-K)},0^{\times(K^2-M_{\gamma,K})})$ with $M_{\gamma,K}=\frac{\gamma+1}{2\gamma}K^2-K+1$ (59), and $w=(1/K,(1/K^2)^{\times(K^2-K)},0^{\times(K-1)})$ (67). $Z_0=\Phi_0^{\otimes2}(\Omega_n)$, $Z_F=\Phi_F^{\otimes2}(\Omega_n)$, $\Phi_0=\Phi_{I_n}$. Main constants: $k=2048,\gamma=8,K=2^{15}$ (76), $C_r^2=(K+1000)^r-K^r$, $B_r=34^r-1$ (77). The encoding of Lemma 5.3 sends the generator $(i,j)$ of $F_{2048}$ to $c_{ij}=a_ib_ja_i^{-1}\in\langle a_1..a_{64},b_1..b_{32}\rangle$ (97).
--
--   **Formalization Note** $G$ is the function group from legs $\mathrm{Fin}\,\gamma\times\mathrm{Fin}\,r$ to `FreeGroup (Fin k)`; a letter is $(\alpha,j,\mathrm{inv})$ with `inv = true` for $\varepsilon=-1$, and $W$ is `Fin r → S` (no ordering is needed by any statement). $\tau_G$ of a group-algebra element is its coefficient at $e$, which is the regular trace. Condition (62) is stated for any map $G\to M_n(\mathbb R)$, so it applies to representations and to the explicit tensor-leg matrices alike. The entry counts of $v_{\gamma,K}$ are written as $2(\gamma-1)\gamma k^2$ and $4\gamma k^2-2\gamma k$.
-- source:
--   Zhen, Chen, Wang, Closed-Form Arbitrary-Gap Rényi Nonadditivity Above Any Positive Order via Direct Products of Free Groups and High-Girth Graphs, arXiv:2610.06533v1, Section 4.1, Eqs. (48)-(51), p. 13; Section 4.2, Eqs. (53)-(54), p. 14; Section 4.3, Eqs. (58)-(62), (67), pp. 15-16; Section 4.5, Eqs. (76)-(77), p. 20; Lemma 5.3, Eq. (97), p. 24

import Mathlib
import Definitions.hex_45.hex_a3.Def_RenyiGapFreeGirth_Quantum

open Matrix
open scoped ComplexOrder

namespace RenyiGapFreeGirth

/-!
# The direct-product free model, finite tests, the Bell profile

arXiv:2610.06533v1, Section 4.1, Eqs. (48)-(51), p. 13; Section 4.2, Eqs. (53)-(54), p. 14;
Section 4.3, Eqs. (58)-(62), (67), pp. 15-16; Section 4.5, Eqs. (76)-(77), p. 20.

* `G k γ r = (F_k^γ)^r = ∏_{β ≤ r} ∏_{α ≤ γ} F_k^{(α,β)}` (48), as functions from the tensor legs
  `Leg γ r = Fin γ × Fin r` (pairs `(α, β)`) to `FreeGroup (Fin k)`, multiplied componentwise.
* The alphabet `S = {g_{j,α}^ε}` is `Letter k γ = Fin γ × Fin k × Bool` (`(α, j, inv)`, `inv = true`
  meaning `ε = −1`) and `W = S^r` is `Br k γ r = Fin r → Letter k γ`; `D = card W = (2γk)^r = K^r`.
* `gs s` is the group element `g_s` of (49): letter `s_β` on leg `(α_β, β)`, identity elsewhere.
* `InAD A` : `A ∈ A_D` (Hermitian, zero diagonal).
* `testT W A = T_A = ∑_{s≠t} A_st W_s^* W_t`, `testL W z = L_z = ∑ z_s W_s` (53).
* `freeT A = T^f_A`, `freeL z = L^f_z`, `freeLstar z = (L^f_z)^*` (51) in the group algebra
  `ℂ[G]`, where `λ_G(g)` is `single g 1`; `tauG x` is the coefficient of `e`, i.e. the canonical
  trace `τ_G(λ_G(x)) = ⟨e_e, λ_G(x) e_e⟩`.
* `FourLetter ρ` : condition (62), `τₙ(ρ(x)) = 1{x = e}` whenever every leg has reduced length `≤ 4`.
* `Compress W F C B` : the two compression bounds (54).
* `vProf k γ = v_{γ,K}` (60), padded to length `K²`; `wProf k γ = w` (67); `MProf k γ = M_{γ,K}` (59).
* `cEnc` : the encoding `c_ij = a_i b_j a_i^{−1}` of (97) (Lemma 5.3).
* `Kmain = 2^15`, `Cr r = √((K+1000)^r − K^r)`, `Brr r = 34^r − 1` (76)-(77).
-/

noncomputable section

/-- Tensor legs `(α, β)`, `1 ≤ α ≤ γ`, `1 ≤ β ≤ r`. -/
abbrev Leg (γ r : ℕ) := Fin γ × Fin r

/-- `G = (F_k^γ)^r` (48): one free group `F_k` per tensor leg, componentwise product. -/
abbrev G (k γ r : ℕ) := Leg γ r → FreeGroup (Fin k)

/-- A letter `g_{j,α}^ε ∈ S`, encoded as `(α, j, inv)`, `inv = true` iff `ε = −1`. -/
abbrev Letter (k γ : ℕ) := Fin γ × Fin k × Bool

/-- Branch labels `W = S^r`. -/
abbrev Br (k γ r : ℕ) := Fin r → Letter k γ

/-- The free-group element `g_j^ε`. -/
def letterElt {k : ℕ} (j : Fin k) (inv : Bool) : FreeGroup (Fin k) :=
  if inv then (FreeGroup.of j)⁻¹ else FreeGroup.of j

/-- `g_s ∈ G` (49): `(g_s)_{α,β} = g_{j_β}^{ε_β}` if `α = α_β`, else `e`. -/
def gs {k γ r : ℕ} (s : Br k γ r) : G k γ r :=
  fun l => if l.1 = (s l.2).1 then letterElt (s l.2).2.1 (s l.2).2.2 else 1

/-- `A ∈ A_D`: Hermitian with zero diagonal. -/
def InAD {κ : Type*} (A : Matrix κ κ ℂ) : Prop :=
  A.IsHermitian ∧ ∀ s, A s s = 0

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Finite quadratic test `T_A = ∑_{s≠t} A_st W_s^* W_t` (53). -/
def testT (W : κ → Matrix ι ι ℝ) (A : Matrix κ κ ℂ) : Matrix ι ι ℂ :=
  ∑ s, ∑ t, if s ≠ t then A s t • ((toC (W s))ᴴ * toC (W t)) else 0

/-- Finite linear test `L_z = ∑_s z_s W_s` (53). -/
def testL (W : κ → Matrix ι ι ℝ) (z : κ → ℂ) : Matrix ι ι ℂ :=
  ∑ s, z s • toC (W s)

/-- The two compression bounds (54): `‖F T_A F‖ ≤ C ‖A‖_HS` for all `A ∈ A_D` and
`F L_z^* L_z F ⪯ B ‖z‖₂² Iₙ` for all `z ∈ ℂ^D`. -/
def Compress (W : κ → Matrix ι ι ℝ) (F : Matrix ι ι ℝ) (C B : ℝ) : Prop :=
  (∀ A : Matrix κ κ ℂ, InAD A → opNorm (toC F * testT W A * toC F) ≤ C * hsNorm A) ∧
  (∀ z : κ → ℂ, LoewnerLE (toC F * (testL W z)ᴴ * testL W z * toC F)
      (((B * ∑ s, ‖z s‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)))

/-- The first compression bound of (54) alone. -/
def CompressT (W : κ → Matrix ι ι ℝ) (F : Matrix ι ι ℝ) (C : ℝ) : Prop :=
  ∀ A : Matrix κ κ ℂ, InAD A → opNorm (toC F * testT W A * toC F) ≤ C * hsNorm A

/-- Branch matrices `W_s = π(g_s)` of a real orthogonal representation `π`. -/
def brOf {k γ r : ℕ} (π : G k γ r →* Matrix.orthogonalGroup ι ℝ) (s : Br k γ r) :
    Matrix ι ι ℝ :=
  (π (gs s) : Matrix ι ι ℝ)

/-- The four-letter trace condition (62) for a map `ρ : G → M_n(ℝ)`:
`τₙ(ρ(x)) = 1{x = e}` for every `x` with `|x_{α,β}| ≤ 4` on every leg. -/
def FourLetter {k γ r : ℕ} (ρ : G k γ r → Matrix ι ι ℝ) : Prop :=
  ∀ x : G k γ r, (∀ l, (x l).norm ≤ 4) → ntr (ρ x) = if x = 1 then 1 else 0

/-- Free quadratic test `T^f_A = ∑_{s≠t} A_st u_s^* u_t ∈ ℂ[G]` (51). -/
def freeT {k γ r : ℕ} (A : Matrix (Br k γ r) (Br k γ r) ℂ) : MonoidAlgebra ℂ (G k γ r) :=
  ∑ s, ∑ t, if s ≠ t then MonoidAlgebra.single ((gs s)⁻¹ * gs t) (A s t) else 0

/-- Free linear test `L^f_z = ∑_s z_s u_s ∈ ℂ[G]` (51). -/
def freeL {k γ r : ℕ} (z : Br k γ r → ℂ) : MonoidAlgebra ℂ (G k γ r) :=
  ∑ s, MonoidAlgebra.single (gs s) (z s)

/-- Its adjoint `(L^f_z)^* = ∑_s \bar z_s u_s^{-1}`. -/
def freeLstar {k γ r : ℕ} (z : Br k γ r → ℂ) : MonoidAlgebra ℂ (G k γ r) :=
  ∑ s, MonoidAlgebra.single (gs s)⁻¹ (star (z s))

/-- Canonical trace `τ_G`: the coefficient of the identity. -/
def tauG {k γ r : ℕ} (x : MonoidAlgebra ℂ (G k γ r)) : ℂ :=
  x.coeff 1

/-- `K = 2γk`. -/
def Kof (k γ : ℕ) : ℕ := 2 * γ * k

/-- The one-block Bell profile `v_{γ,K}` (60), padded to length `K²`:
one entry `1/K`, `(γ−1)K²/(2γ) = 2(γ−1)γk²` entries `2/K²`, `K²/γ − K = 4γk² − 2γk` entries
`1/K²`, zeros elsewhere. -/
def vProf (k γ : ℕ) : Fin (Kof k γ * Kof k γ) → ℝ := fun i =>
  let K : ℝ := Kof k γ
  let a : ℕ := 2 * (γ - 1) * γ * k ^ 2
  let b : ℕ := 4 * γ * k ^ 2 - 2 * γ * k
  if i.val = 0 then 1 / K
  else if i.val ≤ a then 2 / K ^ 2
  else if i.val ≤ a + b then 1 / K ^ 2
  else 0

/-- The comparison vector `w = (1/K, (1/K²)^{×(K²−K)}, 0^{×(K−1)})` (67). -/
def wProf (k γ : ℕ) : Fin (Kof k γ * Kof k γ) → ℝ := fun i =>
  let K : ℝ := Kof k γ
  if i.val = 0 then 1 / K
  else if i.val ≤ Kof k γ * Kof k γ - Kof k γ then 1 / K ^ 2
  else 0

/-- `M_{γ,K} = (γ+1)K²/(2γ) − K + 1 = 2(γ+1)γk² − 2γk + 1` (59). -/
def MProf (k γ : ℕ) : ℕ := 2 * (γ + 1) * γ * k ^ 2 - 2 * γ * k + 1

/-- `K = 2^15 = 32768` (76). -/
def Kmain : ℝ := 32768

/-- `C_r = √((K + 1000)^r − K^r)` (77). -/
def Cr (r : ℕ) : ℝ := Real.sqrt ((Kmain + 1000) ^ r - Kmain ^ r)

/-- `B_r = 34^r − 1` (77). -/
def Brr (r : ℕ) : ℝ := 34 ^ r - 1

/-- The length-three free encoding (97): `A ∗ B = F₉₆ = ⟨a₁, …, a₆₄, b₁, …, b₃₂⟩` is
`FreeGroup (Fin 64 ⊕ Fin 32)`, and the generator `(i, j)` of `F₂₀₄₈ = FreeGroup (Fin 64 × Fin 32)`
is sent to `c_ij = a_i b_j a_i^{−1}`. -/
def cEnc : FreeGroup (Fin 64 × Fin 32) →* FreeGroup (Fin 64 ⊕ Fin 32) :=
  FreeGroup.lift fun ij =>
    FreeGroup.of (Sum.inl ij.1) * FreeGroup.of (Sum.inr ij.2) * (FreeGroup.of (Sum.inl ij.1))⁻¹

/-- The unfiltered and filtered Bell outputs `Z_0 = Φ_0^{⊗2}(Ωₙ)`, `Z_F = Φ_F^{⊗2}(Ωₙ)`. -/
def Zout (W : κ → Matrix ι ι ℝ) (F : Matrix ι ι ℝ) : Matrix (κ × κ) (κ × κ) ℂ :=
  tensorSq (chanForm W F) (bell ι)

end

end RenyiGapFreeGirth


