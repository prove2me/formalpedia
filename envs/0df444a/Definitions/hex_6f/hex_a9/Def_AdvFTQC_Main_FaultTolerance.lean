-- Prove2me | Definitions.hex_6f.hex_a9.Def_AdvFTQC_Main_FaultTolerance
-- name    : AdvFTQC_Main_FaultTolerance
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-09T09:00:48.345128+00:00
-- url     : https://prove2.me/theorems/6fa967fc-d221-53bc-8381-42afa178dbc8
-- title:
--   Fault-tolerant gadgets and mending gadgets
-- statement:
--   Let $D_\alpha=(C_\alpha,\mathrm{Enc}_\alpha,\Gamma_\alpha,\mathcal E_\alpha)$, $\alpha\in\{\rm in,out\}$, be decorated $[[n_\alpha,k_\alpha]]_q$ codes, $\bar{\mathcal O}$ a set of superoperators from $k_{\rm in}$ to $k_{\rm out}$ qudits, $\mathcal Q$ a circuit on $N$ with $N_{\rm in}\cong[n_{\rm in}]$, $N_{\rm out}\cong[n_{\rm out}]$, and $\mathcal E_{\rm run}\subseteq2^{N\times[T]}$.
--
--   $(\mathcal Q,\mathcal E_{\rm run},D_{\rm in},D_{\rm out})$ is a **fault-tolerant gadget** for $\bar{\mathcal O}$ if for every $\ell\in\mathbb N$, every operator $\rho$ on $k_{\rm in}+\ell$ qudits, every $\mathcal E_{\rm in}\sqcup[\ell]$-deviation $\sigma$ of $\mathrm{Enc}_{\rm in}\otimes I_\ell(\rho\otimes\Gamma_{\rm in})$, every $\mathcal E_{\rm run}$-avoiding fault $\mathcal F$ and every postselection $\zeta$, $\mathcal Q[\mathcal F,\zeta]\otimes I_\ell(\sigma)$ is an $\mathcal E_{\rm out}\sqcup[\ell]$-deviation of $(\mathrm{Enc}_{\rm out}\circ\bar{\mathcal O})\otimes I_\ell(\rho\otimes\Gamma_{\rm out})$.
--
--   It is **mending** if moreover for every $\ell$, $\rho$, every $[\ell]$-deviation $\sigma$ of $\mathrm{Enc}_{\rm in}\otimes I_\ell(\rho\otimes\Gamma_{\rm in})$, every $\mathcal E_{\rm run}$-avoiding $\mathcal F$ and every $\zeta$, $\mathcal Q[\mathcal F,\zeta]\otimes I_\ell(\sigma)=\sum_{i=1}^m\sigma_i$ with each $\sigma_i$ an $\mathcal E_{\rm out}\sqcup[\ell]$-deviation of $(\mathrm{Enc}_{\rm out}\circ\bar{\mathcal O}\circ L_i)\otimes I_\ell(\rho\otimes\Gamma_{\rm out})$ for some superoperator $L_i$ on $k_{\rm in}$ qudits.
--
--   **Formalization Note** `IsFTGadget` includes the standing assumptions of the definition: $\mathcal Q$ is a well-formed circuit and $\mathrm{Enc}_{\rm in}$, $\mathrm{Enc}_{\rm out}$ are CSS encoding maps. `IsMending` includes `IsFTGadget` and quantifies over every $\ell$. $\mathcal E\sqcup[\ell]$ is the family $\mathcal E$ on the code block with no bad sets on the external system `Fin ℓ`; an $[\ell]$-deviation has no bad sets. $(\mathrm{Enc}_{\rm out}\circ\bar{\mathcal O})\otimes I_\ell(\rho\otimes\Gamma_{\rm out})$ is the set of $(\mathrm{Enc}_{\rm out}\otimes I_\ell)(((O\otimes I_\ell)\rho)\otimes\gamma)$, $O\in\bar{\mathcal O}$, $\gamma\in\Gamma_{\rm out}$. The page writes "of the form $\mathcal Q[\mathcal F]\otimes I_\ell(\sigma)=\sum\sigma_i$" after introducing $\mathcal Q[\mathcal F,\zeta]\otimes I_\ell(\sigma)$; it is read as $\mathcal Q[\mathcal F,\zeta]$, as in Lemmas 3.28 and 3.30.
--
--   This definition item repeats `AdvFTQC.Gadgets.FaultTolerance` of mission I (a draft) declaration for declaration, under the same short names (as does mission III's `AdvFTQC.ErrorCorrection.FaultTolerance`), because drafts cannot import drafts; the consolidation step is expected to merge the two copies.
--
--   Mission VI copy: mission VI's item repeats `AdvFTQC.LargeAlphabet.FaultTolerance` of mission V (a draft) declaration for declaration, under the same short names, because drafts cannot import drafts; the consolidation step is expected to merge the copies.
--
--   Mission VII copy: this definition item repeats `AdvFTQC.AlphabetReduction.FaultTolerance` of mission VI (a draft) declaration for declaration, under the same short names, because drafts cannot import drafts; the consolidation step is expected to merge the copies.
-- source:
--   Breuckmann, Golowich, Vazirani, Fault-Tolerant Quantum Computation with Adversarial Errors, arXiv:2608.16857v2, Definition 3.27, pp. 28-29

import Mathlib
import Definitions.hex_72.hex_91.Def_AdvFTQC_Main_Circuits

open scoped BigOperators Matrix

namespace AdvFTQC.Main

/-!
# Fault-tolerant gadgets and mending gadgets

Mission VII copy: this module repeats `AdvFTQC.AlphabetReduction`
(`Definitions.Def_AdvFTQC_AlphabetReduction_FaultTolerance`, mission VI) declaration for declaration, under the
same short names: mission VI is a draft and drafts cannot import drafts. Mission VI in turn copies
mission V (`AdvFTQC.LargeAlphabet`).

This module repeats `AdvFTQC.Gadgets` (`Definitions.Def_AdvFTQC_Gadgets_FaultTolerance`, mission I) declaration
for declaration, under the same short names: mission I is a draft and drafts cannot import drafts.

N. P. Breuckmann, L. Golowich, U. Vazirani, *Fault-Tolerant Quantum Computation with Adversarial
Errors*, arXiv:2608.16857v2, Definition 3.27 (pp. 28-29).

**Formalization Note.**
* The external system `[ℓ]` is the qudit type `Fin ℓ`; `ρ` is an operator on the logical register
  `K_in` together with `[ℓ]` (`K_in ⊕ Fin ℓ`), `σ` an operator on `N_in ⊔ [ℓ]` (`I ⊕ Fin ℓ`).
* `E ⊔ [ℓ]` is `extBad E (Fin ℓ)`: no bad sets on the external system; an `[ℓ]`-deviation is an
  `extBad ∅ (Fin ℓ)`-deviation (no bad sets at all).
* `(Enc_out ∘ Ō) ⊗ I_ℓ(ρ ⊗ Γ_out)` is the set `{(Enc_out ⊗ I_ℓ)(((O ⊗ I_ℓ)ρ) ⊗ γ) : O ∈ Ō,
  γ ∈ Γ_out}` (Definition 3.23 for a set of superoperators).
* Being a fault-tolerant gadget includes the standing assumptions of Definition 3.27: `Q` is a
  (well-formed) quantum circuit and `Enc_in`, `Enc_out` are CSS encoding maps. Mending
  ("furthermore") includes being a fault-tolerant gadget; it quantifies over every `ℓ ∈ ℕ`.
* In the mending condition the page writes `Q[F] ⊗ I_ℓ(σ) = Σ σ_i` after introducing
  `Q[F, ζ] ⊗ I_ℓ(σ)`; it is read as `Q[F, ζ] ⊗ I_ℓ(σ)`, as in Lemmas 3.28 and 3.30.
-/

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
variable {Kin K'in Kout K'out : Type} [Fintype Kin] [DecidableEq Kin] [Fintype K'in]
  [DecidableEq K'in] [Fintype Kout] [DecidableEq Kout] [Fintype K'out] [DecidableEq K'out]

/-- The set `{(O ⊗ I_L)(ρ) : O ∈ Ō}` of logical outputs of a set `Ō` of superoperators on an
operator `ρ` of the logical register and the external system `L`. -/
noncomputable def logicalImage (Ob : Set (AdvFTQC.Gadgets.SupOp F Kin Kout)) (L : Type) [Fintype L] [DecidableEq L]
    (ρ : AdvFTQC.Gadgets.Op F (Kin ⊕ L)) : Set (AdvFTQC.Gadgets.Op F (Kout ⊕ L)) :=
  {τ | ∃ O ∈ Ob, τ = AdvFTQC.Gadgets.tensorId O L ρ}

/-- `Ō ∘ L' = {O ∘ L' : O ∈ Ō}`. -/
def compRight (Ob : Set (AdvFTQC.Gadgets.SupOp F Kin Kout)) (L' : AdvFTQC.Gadgets.SupOp F Kin Kin) : Set (AdvFTQC.Gadgets.SupOp F Kin Kout) :=
  {O | ∃ O₀ ∈ Ob, O = O₀ ∘ₗ L'}

variable {N I O M : Type} {T : ℕ} [Fintype N] [DecidableEq N] [Fintype I] [DecidableEq I]
  [Fintype O] [DecidableEq O]

/-- **Fault-tolerant gadget** (Definition 3.27, pp. 28-29). The data `(Q, E_run, D_in, D_out)`
provides a fault-tolerant gadget for the set `Ō` of superoperators if (`Q` is a quantum circuit and
`Enc_in`, `Enc_out` are CSS encoding maps, and) for every `ℓ ∈ ℕ`, every operator `ρ` on
`K_in ⊔ [ℓ]`, every `E_in ⊔ [ℓ]`-deviation `σ` of `Enc_in ⊗ I_ℓ(ρ ⊗ Γ_in)`, every
`E_run`-avoiding fault `F` and every postselection `ζ`, `Q[F, ζ] ⊗ I_ℓ(σ)` is an
`E_out ⊔ [ℓ]`-deviation of `(Enc_out ∘ Ō) ⊗ I_ℓ(ρ ⊗ Γ_out)`. -/
def IsFTGadget (Q : Circuit F N I O M T) (Erun : Set (Finset (N × Fin T)))
    (Din : DecoratedCode F I Kin K'in) (Dout : DecoratedCode F O Kout K'out)
    (Ob : Set (AdvFTQC.Gadgets.SupOp F Kin Kout)) : Prop :=
  Q.IsWellFormed ∧ Din.IsValid ∧ Dout.IsValid ∧
  ∀ (ℓ : ℕ) (ρ : AdvFTQC.Gadgets.Op F (Kin ⊕ Fin ℓ)) (σ : AdvFTQC.Gadgets.Op F (I ⊕ Fin ℓ)),
    AdvFTQC.ErrorCorrection.IsDev (AdvFTQC.ErrorCorrection.extBad Din.E (Fin ℓ)) (Din.encSet (Fin ℓ) {ρ}) σ →
    ∀ Fa : Fin T → AdvFTQC.Gadgets.SupOp F N N, IsAvoidingFault Erun Fa → ∀ ζ : M → ℂ,
      AdvFTQC.ErrorCorrection.IsDev (AdvFTQC.ErrorCorrection.extBad Dout.E (Fin ℓ)) (Dout.encSet (Fin ℓ) (logicalImage Ob (Fin ℓ) ρ))
        (Q.corruptedRun Fa ζ (Fin ℓ) σ)

/-- **Mending gadget** (Definition 3.27, p. 29). A fault-tolerant gadget is mending if for every
`ℓ`, every `ρ`, every `[ℓ]`-deviation `σ` of `Enc_in ⊗ I_ℓ(ρ ⊗ Γ_in)` (no bad sets), every
`E_run`-avoiding fault `F` and every postselection `ζ`, `Q[F, ζ] ⊗ I_ℓ(σ) = Σ_i σ_i` where each
`σ_i` is an `E_out ⊔ [ℓ]`-deviation of `(Enc_out ∘ Ō ∘ L_i) ⊗ I_ℓ(ρ ⊗ Γ_out)` for some
superoperator `L_i` on `K_in`. -/
def IsMending (Q : Circuit F N I O M T) (Erun : Set (Finset (N × Fin T)))
    (Din : DecoratedCode F I Kin K'in) (Dout : DecoratedCode F O Kout K'out)
    (Ob : Set (AdvFTQC.Gadgets.SupOp F Kin Kout)) : Prop :=
  IsFTGadget Q Erun Din Dout Ob ∧
  ∀ (ℓ : ℕ) (ρ : AdvFTQC.Gadgets.Op F (Kin ⊕ Fin ℓ)) (σ : AdvFTQC.Gadgets.Op F (I ⊕ Fin ℓ)),
    AdvFTQC.ErrorCorrection.IsDev (AdvFTQC.ErrorCorrection.extBad (∅ : Set (Finset I)) (Fin ℓ)) (Din.encSet (Fin ℓ) {ρ}) σ →
    ∀ Fa : Fin T → AdvFTQC.Gadgets.SupOp F N N, IsAvoidingFault Erun Fa → ∀ ζ : M → ℂ,
      ∃ (r : ℕ) (σs : Fin r → AdvFTQC.Gadgets.Op F (O ⊕ Fin ℓ)) (Ls : Fin r → AdvFTQC.Gadgets.SupOp F Kin Kin),
        Q.corruptedRun Fa ζ (Fin ℓ) σ = ∑ j, σs j ∧
        ∀ j, AdvFTQC.ErrorCorrection.IsDev (AdvFTQC.ErrorCorrection.extBad Dout.E (Fin ℓ))
          (Dout.encSet (Fin ℓ) (logicalImage (compRight Ob (Ls j)) (Fin ℓ) ρ)) (σs j)

end AdvFTQC.Main


