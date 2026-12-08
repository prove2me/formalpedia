-- Prove2me | Definitions.hex_bd.hex_04.Def_KeylQIT_EntMeasures_EDEC
-- name    : KeylQIT_EntMeasures_EDEC
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:22:17.355799+00:00
-- url     : https://prove2.me/theorems/bd047027-fb11-5bea-b564-c9353be89b55
-- title:
--   Entanglement of distillation $E_D$ (5.9) and entanglement cost $E_C$ (5.12)
-- statement:
--   For $\rho\in\mathcal S(\mathcal H\otimes\mathcal K)$:
--
--   * a **distillation protocol** is a sequence of LOCC channels $T_N^*:\mathcal S(\mathcal H^{\otimes N}\otimes\mathcal K^{\otimes N})\to\mathcal S(\mathbb C^{d_N}\otimes\mathbb C^{d_N})$ with $\lim_N\|T_N^*(\rho^{\otimes N})-|\Omega_N\rangle\langle\Omega_N|\|_1=0$ for maximally entangled $\Omega_N$ (5.7)–(5.8), and $E_D(\rho)=\sup_{(T_N)}\limsup_N\log_2(d_N)/N$ (5.9);
--   * a **dilution protocol** is a sequence of LOCC channels $T_N^*:\mathcal S(\mathbb C^{d_N}\otimes\mathbb C^{d_N})\to\mathcal S(\mathcal H^{\otimes N}\otimes\mathcal K^{\otimes N})$ with $\lim_N\|\rho^{\otimes N}-T_N^*(|\Omega_N\rangle\langle\Omega_N|)\|_1=0$ (5.10)–(5.11), and $E_C(\rho)=\inf_{(T_N)}\liminf_N\log_2(d_N)/N$ (5.12).
--
--   **Formalization Note** $E_D,E_C$ are `EReal`-valued, so the supremum, infimum, $\limsup$ and $\liminf$ are always defined. LOCC channels are the published `WildeQIT.EntManip.IsLOCC` in the Schrödinger picture (the book's $T_N^*$). The protocol also fixes $T_0,\Omega_0$, which always exist ($d_0=1$) and do not affect the limits.
-- source:
--   Keyl, Fundamentals of Quantum Information Theory, arXiv:quant-ph/0202122v1, Equations (5.7)–(5.12), pp. 64–65

import Mathlib
import Definitions.hex_13.hex_fd.Def_DHRUniq_tensorPowMat
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Definitions.hex_ce.hex_a5.Def_WildeQIT_EntManip_IsLOCC
import Definitions.hex_7d.hex_4b.Def_ObliviousRSP_pureState
import Definitions.hex_bb.hex_6f.Def_KeylQIT_EntMeasures_IsMaxEntVec

open Filter Topology

namespace KeylQIT.EntMeasures

/-!
# Entanglement of distillation `E_D` and entanglement cost `E_C`

Keyl, *Fundamentals of Quantum Information Theory*, arXiv:quant-ph/0202122v1, Subsection 5.1.3,
pp. 64–65, Equations (5.7)–(5.12). `H = ℂ^a`, `K = ℂ^b`; `ρ^{⊗N}` is the published
`DHRUniq.tensorPowMat ρ N` on `(Fin N → a) × (Fin N → b)` (Alice's factors first); LOCC channels
are the published `WildeQIT.EntManip.IsLOCC`, in the Schrödinger picture (the book's `T_N^*`);
`‖·‖₁` is the published `WildeQIT.traceNorm`. The rates are `EReal`-valued, so the supremum and
infimum over protocols and the `lim sup`/`lim inf` are always defined (no junk value).
-/

/-- **Distillation protocol** for `ρ ∈ S(H ⊗ K)` with output dimensions `d_N` ((5.7)–(5.8)):
LOCC channels `T_N^* : S(H^{⊗N} ⊗ K^{⊗N}) → S(ℂ^{d_N} ⊗ ℂ^{d_N})` and maximally entangled
vectors `Ω_N ∈ ℂ^{d_N} ⊗ ℂ^{d_N}` with `lim_N ‖T_N^*(ρ^{⊗N}) − |Ω_N⟩⟨Ω_N|‖₁ = 0`. -/
def IsDistillationProtocol {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : Matrix (a × b) (a × b) ℂ) (d : ℕ → ℕ) : Prop :=
  ∃ (T : ∀ N : ℕ, Matrix ((Fin N → a) × (Fin N → b)) ((Fin N → a) × (Fin N → b)) ℂ →
        Matrix (Fin (d N) × Fin (d N)) (Fin (d N) × Fin (d N)) ℂ)
    (Ω : ∀ N : ℕ, Fin (d N) × Fin (d N) → ℂ),
    (∀ N, WildeQIT.EntManip.IsLOCC (T N)) ∧ (∀ N, IsMaxEntVec (Ω N)) ∧
      Tendsto (fun N => WildeQIT.traceNorm
        (T N (DHRUniq.tensorPowMat ρ N) - ObliviousRSP.pureState (Ω N))) atTop (𝓝 0)

/-- **Entanglement of distillation** (5.9):
`E_D(ρ) = sup_{(T_N)} lim sup_{N→∞} log₂(d_N) / N`, the supremum over all distillation
protocols. -/
noncomputable def ED {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : Matrix (a × b) (a × b) ℂ) : EReal :=
  ⨆ (d : ℕ → ℕ) (_ : IsDistillationProtocol ρ d),
    Filter.limsup (fun N : ℕ => ((Real.logb 2 (d N) / N : ℝ) : EReal)) atTop

/-- **Dilution protocol** for `ρ ∈ S(H ⊗ K)` with input dimensions `d_N` ((5.10)–(5.11)): LOCC
channels `T_N^* : S(ℂ^{d_N} ⊗ ℂ^{d_N}) → S(H^{⊗N} ⊗ K^{⊗N})` and maximally entangled vectors
`Ω_N ∈ ℂ^{d_N} ⊗ ℂ^{d_N}` with `lim_N ‖ρ^{⊗N} − T_N^*(|Ω_N⟩⟨Ω_N|)‖₁ = 0`. -/
def IsDilutionProtocol {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : Matrix (a × b) (a × b) ℂ) (d : ℕ → ℕ) : Prop :=
  ∃ (T : ∀ N : ℕ, Matrix (Fin (d N) × Fin (d N)) (Fin (d N) × Fin (d N)) ℂ →
        Matrix ((Fin N → a) × (Fin N → b)) ((Fin N → a) × (Fin N → b)) ℂ)
    (Ω : ∀ N : ℕ, Fin (d N) × Fin (d N) → ℂ),
    (∀ N, WildeQIT.EntManip.IsLOCC (T N)) ∧ (∀ N, IsMaxEntVec (Ω N)) ∧
      Tendsto (fun N => WildeQIT.traceNorm
        (DHRUniq.tensorPowMat ρ N - T N (ObliviousRSP.pureState (Ω N)))) atTop (𝓝 0)

/-- **Entanglement cost** (5.12):
`E_C(ρ) = inf_{(S_N)} lim inf_{N→∞} log₂(d_N) / N`, the infimum over all dilution protocols. -/
noncomputable def EC {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : Matrix (a × b) (a × b) ℂ) : EReal :=
  ⨅ (d : ℕ → ℕ) (_ : IsDilutionProtocol ρ d),
    Filter.liminf (fun N : ℕ => ((Real.logb 2 (d N) / N : ℝ) : EReal)) atTop

end KeylQIT.EntMeasures


