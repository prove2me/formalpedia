-- Prove2me | Definitions.hex_13.hex_45.Def_AdvFaultPCP_AlphabetSim
-- name    : AdvFaultPCP_AlphabetSim
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T10:41:38.444863+00:00
-- url     : https://prove2.me/theorems/1345b61e-92d3-5a08-958f-5a99a5f30d2a
-- title:
--   Simulating $q$-ary gates by $r$-ary circuits: Equation (43), the gate-by-gate simulation $R$ of $\tilde R$, and the codes $(\phi^{-1})^{\sqcup[n]^u}\circ\mathrm{Enc}\circ\iota^{\sqcup K}$
-- statement:
--   Lemma 5.3 (p. 54), the construction of $R$ on pp. 60 and 65, and the codes $C(r,\epsilon,K,\bar N)$, $C(r,K,\bar N)$ (pp. 59, 64).
--
--   - $\mathbb F_r\subseteq\mathbb F_q$ with $\iota$ the inclusion and $\phi:\mathbb F_r^\kappa\simeq\mathbb F_q$ $\mathbb F_r$-linear. An $r$-ary circuit implements the $q$-ary gate $G$ under $\phi$ if $\phi^{\sqcup m_{out}}\circ R=G\circ\phi^{\sqcup m_{in}}$ (Equation (43)) with input dits $[m_{in}]\times[\kappa]$ and output dits $[m_{out}]\times[\kappa]$.
--   - $R$ on $[\kappa]\times\tilde N$ simulates $\tilde R$: $T=\kappa^3\tilde T$, and for every timestep $\tilde t$ of $\tilde R$ and every gate $G$ of it on dits $B$, $R$ applies in timesteps $\kappa^3(\tilde t-1)+1,\dots,\kappa^3\tilde t$ a circuit $R_G$ on $[\kappa]\times B$ over $\mathcal G$ satisfying (43).
--   - The $r$-ary decorated code with encoding $(\phi^{-1})^{\sqcup[n]^u}\circ\mathrm{Enc}\circ\iota^{\sqcup K}$ on codeword dits $[n]^u\times[\kappa]$.
-- source:
--   A. Anshu, N. P. Breuckmann, L. Golowich, Q. T. Nguyen, U. Vazirani, Classical Adversarial Fault-Tolerance and PCPs, arXiv:2608.16860v1, Lemma 5.3 and Sections 5.2-5.3, pp. 54, 59-65

import Mathlib
import Definitions.hex_d6.hex_37.Def_AdvFaultPCP_Circuits
import Definitions.hex_7a.hex_2a.Def_AdvFaultPCP_Gadgets

set_option autoImplicit false

/-!
# Simulating `q`-ary gates by `r`-ary circuits (Lemma 5.3, Sections 5.2-5.3)

A. Anshu, N. P. Breuckmann, L. Golowich, Q. T. Nguyen, U. Vazirani, *Classical Adversarial
Fault-Tolerance and PCPs*, arXiv:2608.16860v1, Lemma 5.3 (p. 54), the construction of `R` on
p. 60 (Equation (51)) and p. 65, and the codes `C(r, ε, K, N̄)`, `C(r, K, N̄)` of pp. 59, 64.

`F_r ⊆ F_q` is `[Algebra Fr Fq]` (embedding `ι = algebraMap`), and `ϕ : F_r^κ ≃ F_q` an
`F_r`-linear isomorphism.

* `ImplementsUnder ϕ g R ein eout` is Equation (43): `R` is a circuit over `F_r` whose input dits
  `[m_in] × [κ]` and output dits `[m_out] × [κ]` are labelled by `ein`, `eout`, and
  `ϕ^{⊔ m_out} ∘ R = g ∘ ϕ^{⊔ m_in}`.
* `IsLiftSimulation ϕ R̃ R` says that the `r`-ary circuit `R` on dits `[κ] × Ñ` is obtained from
  the `q`-ary circuit `R̃` as on pp. 60 and 65: time `T = κ^3 T̃`, and for each timestep `t̃` of
  `R̃`, decomposed into gate applications `G` on dits `B ⊆ Ñ`, `R` applies in timesteps
  `κ^3 (t̃ - 1) + 1, …, κ^3 t̃` an `r`-ary circuit `R_G` on the dits `[κ] × B` satisfying (43)
  and using `{Init, Term, X^*, CX^*, CCX^*}` over `F_r` (the circuits of Lemma 5.3).
* `liftDCode ϕ Enc λ` is the decorated code `(C(r, …), Enc_{C(r, …)}, 2^{[n]^u × [κ]}|_{≥λ})`
  with `Enc_{C(r, …)} = (ϕ^{-1})^{⊔ [n]^u} ∘ Enc ∘ ι^{⊔ K}`; its codeword dit `(j, c)` is the
  `c`-th `r`-ary dit of `q`-ary codeword dit `j`.
-/

noncomputable section

open Classical

namespace AdvFaultPCP

variable {Fr Fq : Type*} [Field Fr] [Field Fq] [Algebra Fr Fq] {κ : ℕ}

/-- Equation (43): `ϕ^{⊔ m_out} ∘ R = g ∘ ϕ^{⊔ m_in}`, for an `r`-ary circuit `R` with input
dits labelled by `ein : [m_in] × [κ] → N` and output dits by `eout : [m_out] × [κ] → N`. -/
def ImplementsUnder {N : Type*} (ϕ : (Fin κ → Fr) ≃ₗ[Fr] Fq) (g : Gate Fq) (R : Circuit Fr N)
    (ein : Fin g.nIn × Fin κ → N) (eout : Fin g.nOut × Fin κ → N) : Prop :=
  R.IOLabels ein eout ∧
  ∀ (x : Fin g.nIn × Fin κ → Fr) (k : Fin g.nOut) (c : Fin κ),
    R.outF Circuit.noFault ein eout x (k, c) =
      ϕ.symm (g.f (fun l => ϕ (fun c' => x (l, c'))) k) c

/-- `R` (on `r`-ary dits `[κ] × Ñ`) is the simulation of `R̃` (on `q`-ary dits `Ñ`) that
replaces every gate `G` of `R̃` on dits `B` by an `r`-ary circuit `R_G` on `[κ] × B` satisfying
(43), in a window of `κ^3` timesteps (pp. 60, 65). -/
def IsLiftSimulation {Nt : Type*} (ϕ : (Fin κ → Fr) ≃ₗ[Fr] Fq) (Rt : Circuit Fq Nt)
    (R : Circuit Fr (Fin κ × Nt)) : Prop :=
  R.T = κ ^ 3 * Rt.T ∧
  ∀ t, t < Rt.T → ∃ (m : ℕ) (apps : Fin m → GateApp Fq Nt) (sub : Fin m → Circuit Fr (Fin κ × Nt)),
    LayerRealizes Rt t apps ∧ (∀ a, (apps a).g ∈ stdGates Fq) ∧
    (∀ a, (sub a).T = κ ^ 3 ∧ UsesGateSet (sub a) (stdGates Fr) ∧
      ImplementsUnder ϕ (apps a).g (sub a) (fun p => (p.2, (apps a).ins p.1))
        (fun p => (p.2, (apps a).outs p.1)) ∧
      ∀ τ, τ ≤ κ ^ 3 → (sub a).act τ ⊆ Finset.univ ×ˢ (apps a).dits) ∧
    (∀ τ, τ ≤ κ ^ 3 → R.act (κ ^ 3 * t + τ) = Finset.univ.biUnion (fun a => (sub a).act τ)) ∧
    ∀ τ, τ < κ ^ 3 → ∀ (s : Fin κ × Nt → Fr) (a : Fin m), ∀ p ∈ (sub a).act (τ + 1),
      R.layer (κ ^ 3 * t + τ) s p = (sub a).layer τ (Circuit.mask ((sub a).act τ) s) p

/-- The `r`-ary decorated code `((ϕ^{-1})^{⊔ ι} ∘ Enc ∘ ι^{⊔ K}, 2^{ι × [κ]}|_{≥λ})` obtained from
a `q`-ary linear code with encoding map `Enc` (pp. 59, 64). -/
def liftDCode {ι K : Type*} {C : Submodule Fq (ι → Fq)} (ϕ : (Fin κ → Fr) ≃ₗ[Fr] Fq)
    (Enc : (K → Fq) ≃ₗ[Fq] C) (lam : ℝ) : DCode Fr (ι × Fin κ) (K → Fr) :=
  ⟨fun x p => ϕ.symm ((Enc (fun j => algebraMap Fr Fq (x j)) : ι → Fq) p.1) p.2, atLeast lam⟩

end AdvFaultPCP


