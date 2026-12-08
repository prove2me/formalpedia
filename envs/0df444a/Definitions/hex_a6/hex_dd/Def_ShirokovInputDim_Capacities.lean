-- Prove2me | Definitions.hex_a6.hex_dd.Def_ShirokovInputDim_Capacities
-- name    : ShirokovInputDim_Capacities
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:34:30.049646+00:00
-- url     : https://prove2.me/theorems/a6ddcd95-1180-57f0-aa47-90d56d820dee
-- title:
--   Capacities $\bar C,C,\bar Q,Q,\bar C_p,C_p$ (26)-(31) and the erasure channels $\Phi_p$ with isometries $V_p$
-- statement:
--   For a map $T$ and a complementary map $T_c$:
--
--   1. $\bar C(T)=\sup\chi_T(\{p_i,\rho_i\})$ over all countable input ensembles (26), with $\chi_T=\sum_ip_iH(T(\rho_i)\,\|\,T(\bar\rho))$.
--   2. $C(\Phi)=\lim_n n^{-1}\bar C(\Phi^{\otimes n})$ (27).
--   3. $\bar Q(T)=\sup_\rho I_c(T,\rho)$, where $I_c(T,\rho)=I(B:R)_{T\otimes\mathrm{Id}_R(\hat\rho)}-H(\rho)$ and $\hat\rho$ is a purification (p. 15).
--   4. $Q(\Phi)=\lim_n n^{-1}\bar Q(\Phi^{\otimes n})$ (29).
--   5. $\bar C_p(T)=\sup[\chi_T-\chi_{T_c}]$ (31).
--   6. $C_p(\Phi)=\lim_n n^{-1}\bar C_p(\Phi^{\otimes n})$ (30), computed with the complement $\hat\Phi^{\otimes n}$.
--
--   The real suprema are used only for finite-dimensional $A$, where they are bounded by $\log d_A$. A limit value is only ever used together with the statement that the limit exists.
--
--   **Erasure channels.** $\Phi_p(\rho)=(1-p)\rho\oplus p\operatorname{Tr}\rho\,|\psi\rangle\langle\psi|$ maps $\mathbb C^d$ to $\mathbb C^d\oplus\mathbb C\psi$. Its Stinespring isometry is
--   $$V_p|\varphi\rangle=\sqrt{1-p}\,|\varphi\rangle\otimes|\psi\rangle\oplus\sqrt p\,|\psi\rangle\otimes|\varphi\rangle$$
--   into $H_B\otimes H_E$, with $H_E=H_B$ (p. 16).
-- source:
--   M. E. Shirokov, Continuity bounds for information characteristics of quantum channels depending on input dimension, arXiv:1604.00568v1, (26)-(31), pp. 13-15; erasure channels, p. 16

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_17.hex_43.Def_QAlgorithms_Papers_Independent_Frontier18_P01
import Definitions.hex_13.hex_76.Def_QAlgorithms_Papers_Independent_Intakenext100_P02
import Definitions.hex_29.hex_16.Def_ShirokovInputDim_Systems

/-!
# Capacities (26)-(31) and the erasure channels of p. 16

Shirokov, arXiv:1604.00568v1, Section 5, pp. 13-16. Natural logarithms throughout. The
capacities are the expressions (26)-(31), which the paper takes as valid also for
`dim H_B = +∞` (footnote 5, p. 15). Maps are raw coefficient maps so that they apply to the
tensor powers `tensorPow Φ.val n = Φ^{⊗n}`.

* `holevoCap T = C̄(T) = sup χ_T({pᵢ, ρᵢ})` over all (countable) input ensembles (26), with the
  published relative-entropy output Holevo quantity `χ_T = Σᵢ pᵢ H(T(ρᵢ) ‖ T(ρ̄))`.
* `classicalCapacity Φ = C(Φ) = lim n⁻¹ C̄(Φ^{⊗n})` (27).
* `coherentCap T = Q̄(T) = sup_ρ I_c(T, ρ)`, `I_c(T, ρ) = I(B:R)_{T ⊗ Id_R(ρ̂)} − H(ρ)` (p. 15),
  `ρ̂` a purification (published `finiteInputCoherentInfo`, reference `R ≅ A`).
* `quantumCapacity Φ = Q(Φ) = lim n⁻¹ Q̄(Φ^{⊗n})` (29).
* `privateHolevoCap T Tc = C̄_p(T) = sup [χ_T − χ_{Tc}]` (31), `Tc` a complementary map.
* `privateCapacity Φ Φc = C_p(Φ) = lim n⁻¹ C̄_p(Φ^{⊗n})` (30), the complement of `Φ^{⊗n}` being
  `Φc^{⊗n}`.
* `erasureMap d p` and `erasureIsometry d p`: the erasure channel
  `Φ_p(ρ) = (1 − p)ρ ⊕ p Tr ρ |ψ⟩⟨ψ|` from `ℂ^d` to `ℂ^d ⊕ ℂψ` and its Stinespring isometry
  `V_p φ = √(1−p) φ ⊗ ψ ⊕ √p ψ ⊗ φ` into `H_B ⊗ H_E`, `H_E = H_B = ℂ^d ⊕ ℂψ` (p. 16); the label
  `none : Option (Fin d)` is the vector `ψ`.

The real suprema `coherentCap` and `privateHolevoCap` are over nonempty sets that are bounded
above by `log dim H_A` when `A` is finite (the only case in which the paper uses them), so the
real `⨆` is the paper's supremum there. A `limUnder` value is only used together with the
`Tendsto` statement that the limit exists.
-/

noncomputable section

open Filter
open scoped ENNReal

namespace ShirokovInputDim

open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Frontier18.P01
  (Channel CountableStateEnsemble finiteInputCoherentInfo)
open QAlgorithms.Papers.Independent.Intakenext100.P02 (countableOutputHolevo)

/-- The Holevo capacity `C̄(T) = sup_{{pᵢ, ρᵢ}} χ_T({pᵢ, ρᵢ})` over all countable input
ensembles (p. 13, (26)). -/
def holevoCap {I J : Type} (T : Matrix I I ℂ → Matrix J J ℂ) : ℝ≥0∞ :=
  ⨆ e : CountableStateEnsemble I, countableOutputHolevo T e

/-- The classical capacity `C(Φ) = lim_{n→∞} n⁻¹ C̄(Φ^{⊗n})` (p. 14, (27)). -/
def classicalCapacity {A B : Type} (Φ : Channel A B) : ℝ :=
  limUnder atTop (fun n : ℕ => (holevoCap (tensorPow Φ.val n)).toReal / n)

/-- `Q̄(T) = sup_ρ I_c(T, ρ)` with `I_c(T, ρ) = I(B:R)_{T ⊗ Id_R(ρ̂)} − H(ρ)` (p. 14 and p. 15). -/
def coherentCap {I J : Type} (T : Matrix I I ℂ → Matrix J J ℂ) : ℝ :=
  ⨆ ρ : State I, finiteInputCoherentInfo ρ.coefficients T

/-- The quantum capacity `Q(Φ) = lim_{n→∞} n⁻¹ Q̄(Φ^{⊗n})` (p. 14, (29)). -/
def quantumCapacity {A B : Type} (Φ : Channel A B) : ℝ :=
  limUnder atTop (fun n : ℕ => coherentCap (tensorPow Φ.val n) / n)

/-- `C̄_p(T) = sup_{{pᵢ, ρᵢ}} [χ_T({pᵢ, ρᵢ}) − χ_{Tc}({pᵢ, ρᵢ})]` for a complementary map `Tc`
(pp. 14-15, (31)). -/
def privateHolevoCap {I J E : Type} (T : Matrix I I ℂ → Matrix J J ℂ)
    (Tc : Matrix I I ℂ → Matrix E E ℂ) : ℝ :=
  ⨆ e : CountableStateEnsemble I,
    ((countableOutputHolevo T e).toReal - (countableOutputHolevo Tc e).toReal)

/-- The private capacity `C_p(Φ) = lim_{n→∞} n⁻¹ C̄_p(Φ^{⊗n})` (p. 14, (30)), computed with the
complement `Φc^{⊗n}` of `Φ^{⊗n}`. -/
def privateCapacity {A B E : Type} (Φ : Channel A B) (Φc : Channel A E) : ℝ :=
  limUnder atTop (fun n : ℕ => privateHolevoCap (tensorPow Φ.val n) (tensorPow Φc.val n) / n)

/-- The erasure channel `Φ_p(ρ) = (1 − p)ρ ⊕ p Tr ρ |ψ⟩⟨ψ|` from `ℂ^d` to `ℂ^d ⊕ ℂψ` (p. 16);
`none` labels `ψ`. -/
def erasureMap (d : ℕ) (p : ℝ) (X : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Option (Fin d)) (Option (Fin d)) ℂ :=
  fun i j => match i, j with
  | some a, some b => ((1 - p : ℝ) : ℂ) * X a b
  | none, none => (p : ℂ) * ∑ a, X a a
  | _, _ => 0

/-- The Stinespring isometry `V_p : |φ⟩ ↦ √(1−p) |φ⟩ ⊗ |ψ⟩ ⊕ √p |ψ⟩ ⊗ |φ⟩` of `Φ_p`, from `ℂ^d` into
`H_B ⊗ H_E`, `H_B = H_E = ℂ^d ⊕ ℂψ` (p. 16); the first factor is `B`, the second `E`. -/
def erasureIsometry (d : ℕ) (p : ℝ) :
    Hilbert (Fin d) →L[ℂ] Hilbert (Option (Fin d) × Option (Fin d)) :=
  ∑ a : Fin d,
    ((lp.evalCLM ℂ (fun _ : Fin d => ℂ) 2 a).smulRight
        (((Real.sqrt (1 - p) : ℝ) : ℂ) • lp.single 2 ((some a, none) : Option (Fin d) × Option (Fin d)) 1 +
          ((Real.sqrt p : ℝ) : ℂ) • lp.single 2 ((none, some a) : Option (Fin d) × Option (Fin d)) 1))

end ShirokovInputDim


