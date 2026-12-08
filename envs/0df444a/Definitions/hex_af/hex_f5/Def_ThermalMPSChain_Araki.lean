-- Prove2me | Definitions.hex_af.hex_f5.Def_ThermalMPSChain_Araki
-- name    : ThermalMPSChain_Araki
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T04:48:04.495042+00:00
-- url     : https://prove2.me/theorems/aff55f45-3694-5311-9edb-d967703adcdc
-- title:
--   Araki expansional terms E_{t,ℓ}, the operators M and E of Lemma 8.4, and the quasilocal terms F_ℓ of Lemma 8.6
-- statement:
--   For a geometrically $K$-local Hamiltonian on the line (proofs of Lemmas 8.2, 8.4, 8.5, 8.6):
--
--   1. $W_1(Y)=H_1Y$, $W_j(Y)=[H_j,Y]$ for $j\ge2$; $E_{t,\ell}=\sum(-1)^tW_{j_t}\circ\cdots\circ W_{j_1}(I)$ over the valid growth sets $(e_{j_1},\dots,e_{j_t})$ with union $[\ell]$, so that $f_t(H,H_1)=\sum_\tau\binom t\tau(-H)^\tau(H-H_1)^{t-\tau}=\sum_{\ell}E_{t,\ell}$.
--   2. The Araki expansional $e^{-\beta H}e^{\beta(H-H_1)}$; $M=e^{-\beta H_{[1,m]}}e^{\beta(H_{[1,m]}-H_1)}$; $E=M^{-1}e^{-\beta H}e^{\beta(H-H_1)}-I$; $E'_{t,\lambda}=M^{-1}E_{t,\lambda}$.
--   3. $C_\tau(\lambda,\ell)$: index sequences $(i_1,\dots,i_\tau)$ of terms of $H-H_1$ ($i_s\ge2$) with $e_{i_s}\cap([\lambda]\cup\bigcup_{r<s}e_{i_r})\ne\emptyset$ and $[\lambda]\cup\bigcup_se_{i_s}=[\ell]$.
--   4. $E''_{t,\tau,\ell}=\sum_{\lambda=m+1}^{\ell}\sum_{(i)\in C_\tau(\lambda,\ell)}[H_{i_\tau},\dots,[H_{i_1},E'_{t,\lambda}]\dots]$.
--   5. $F_\ell=\sum_{t\ge\lceil m/K\rceil}\sum_{\tau\ge0}\frac{\beta^{t+\tau}}{t!\,\tau!}E''_{t,\tau,\ell}$.
--
--   **Formalization Note** $M^{-1}$ is the matrix inverse; $F_\ell$ is an unconditional sum (`tsum`) over pairs $(t,\tau)$, $\lceil m/K\rceil=\lfloor(m+K-1)/K\rfloor$; Lemma 8.6 states that this double series is summable.
-- source:
--   Bakshi, Choi, Pilatowsky-Cameo, Entanglement in quantum spin chains is strictly finite at any temperature, arXiv:2602.13386v2, Lemmas 8.2, 8.4-8.6 and proofs, pp. 20-24

import Mathlib
import Definitions.hex_28.hex_b3.Def_ThermalMPSChain_Hamiltonian
import Definitions.hex_3a.hex_a7.Def_ThermalMPSChain_GrowthSets

set_option autoImplicit false

open scoped BigOperators Matrix Nat

noncomputable section

namespace ThermalMPSChain

open Classical

namespace KLocalLine

variable {n K : ℕ}

/-- One step of the recurrence of the Araki expansional (proof of Lemma 8.2):
`W₁(Y) = H₁ Y` (left multiplication by the term containing the first site) and
`W_j(Y) = [H_j, Y]` for `j ≥ 2`. -/
def arakiStep (H : KLocalLine n K) (j : ℕ) (Y : Op n) : Op n :=
  if j = 1 then H.term 1 * Y else H.term j * Y - Y * H.term j

/-- The terms `E_{t,ℓ}` of the Araki expansional (proof of Lemma 8.2):
`E_{t,ℓ} = ∑ (-1)^t W_{j_t} ∘ ⋯ ∘ W_{j_1}(I)`, the sum over the valid growth sets
`(e_{j_1}, …, e_{j_t})` with union `[ℓ]` (all other index sequences contribute `0`), so that
`f_t(H, H₁) = ∑_{ℓ=0}^n E_{t,ℓ}` and `e^{-βH} e^{β(H-H₁)} = ∑_t (β^t/t!) f_t(H, H₁)`. -/
def arakiTerm (H : KLocalLine n K) (t ℓ : ℕ) : Op n :=
  ∑ e ∈ growthSeqs K n t ℓ,
    ((-1 : ℂ) ^ t) • (List.ofFn (fun s => (e s).val + 1)).foldl (fun Y j => H.arakiStep j Y) 1

/-- `M = e^{-βH_{[1,m]}} e^{β(H_{[1,m]} - H₁)}` (Lemma 8.4). -/
def arakiM (H : KLocalLine n K) (β : ℝ) (m : ℕ) : Op n :=
  expNeg β (H.hamPrefix m) * expNeg (-β) (H.hamPrefix m - H.hamFirst)

/-- The Araki expansional `e^{-βH} e^{β(H-H₁)}`. -/
def araki (H : KLocalLine n K) (β : ℝ) : Op n := expNeg β H.ham * expNeg (-β) H.hamRest

/-- The residual `E = M^{-1} e^{-βH} e^{β(H-H₁)} - I` of Lemma 8.4, so that
`e^{-βH} e^{β(H-H₁)} = M (I + E)` when `M` is invertible. -/
def arakiResidual (H : KLocalLine n K) (β : ℝ) (m : ℕ) : Op n :=
  (H.arakiM β m)⁻¹ * H.araki β - 1

/-- The shell terms `E'_{t,λ} = M^{-1} E_{t,λ}` of the proof of Lemma 8.4. -/
def shellTerm (H : KLocalLine n K) (β : ℝ) (m t lam : ℕ) : Op n :=
  (H.arakiM β m)⁻¹ * H.arakiTerm t lam

/-- The continuation sets `C_τ(λ, ℓ)` of the proof of Lemma 8.5, for the terms of `H − H₁`:
index sequences `(i_1, …, i_τ)` of edges `e_{i_s}` with `i_s ≥ 2` such that `e_{i_s}` meets
`[λ] ∪ ⋃_{r<s} e_{i_r}` and `[λ] ∪ ⋃_s e_{i_s} = [ℓ]` (stored as `i s : Fin (n + 1 - K)`, the
edge starting at vertex `(i s).val + 1`). -/
def contSeqs (K n τ lam ℓ : ℕ) : Finset (Fin τ → Fin (n + 1 - K)) :=
  Finset.univ.filter (fun i =>
    (∀ s, 1 ≤ (i s).val) ∧
    (∀ s : Fin τ, (edgeSites K ((i s).val + 1) ∩
        (Finset.Icc 1 lam ∪ (Finset.univ.filter (fun r : Fin τ => r < s)).biUnion
          (fun r => edgeSites K ((i r).val + 1)))).Nonempty) ∧
    Finset.Icc 1 lam ∪ Finset.univ.biUnion (fun s => edgeSites K ((i s).val + 1)) =
      Finset.Icc 1 ℓ)

/-- The nested commutator `[H_{i_τ}, …, [H_{i_1}, Y] …]` along an index sequence. -/
def commChain (H : KLocalLine n K) {τ : ℕ} (i : Fin τ → Fin (n + 1 - K)) (Y : Op n) : Op n :=
  (List.ofFn (fun s => (i s).val + 1)).foldl (fun Z j => H.term j * Z - Z * H.term j) Y

/-- `E''_{t,τ,ℓ} = ∑_{λ=m+1}^{ℓ} ∑_{(i) ∈ C_τ(λ,ℓ)} [H_{i_τ}, …, [H_{i_1}, E'_{t,λ}] …]`
(Lemma 8.5 applied to `H − H₁` and `A_{t,λ} = E'_{t,λ}`, `λ > m`, in the proof of Lemma 8.6). -/
def shellComm (H : KLocalLine n K) (β : ℝ) (m t τ ℓ : ℕ) : Op n :=
  ∑ lam ∈ Finset.Icc (m + 1) ℓ, ∑ i ∈ contSeqs K n τ lam ℓ, H.commChain i (H.shellTerm β m t lam)

/-- The quasilocal terms of the proof of Lemma 8.6:
`F_ℓ = ∑_{t ≥ ⌈m/K⌉} ∑_{τ ≥ 0} β^{t+τ}/(t! τ!) E''_{t,τ,ℓ}` (an unconditional sum over pairs
`(t, τ)`; `⌈m/K⌉` is `(m + K - 1) / K`). -/
def quasiTerm (H : KLocalLine n K) (β : ℝ) (m ℓ : ℕ) : Op n :=
  ∑' p : ℕ × ℕ, if (m + K - 1) / K ≤ p.1 then
    (β ^ (p.1 + p.2) / ((p.1)! * (p.2)! : ℝ)) • H.shellComm β m p.1 p.2 ℓ else 0

end KLocalLine

end ThermalMPSChain


