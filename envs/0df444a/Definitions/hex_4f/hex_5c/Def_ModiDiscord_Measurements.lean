-- Prove2me | Definitions.hex_4f.hex_5c.Def_ModiDiscord_Measurements
-- name    : ModiDiscord_Measurements
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:20:57.563484+00:00
-- url     : https://prove2.me/theorems/4f5cdac7-4f0f-5588-9e42-3346a7742365
-- title:
--   Outcome mutual information $I(a:b)$ of local POVMs and its supremum (Eq. (25)); demon's work $W_t$ (40); goblins' work $W_l$ (41) for local instruments and their mixtures
-- statement:
--   * **Joint outcome distribution** $p_{ab}=\mathrm{tr}((E_a\otimes F_b)\rho_{AB})$ of POVMs $E$ on $A$ and $F$ on $B$, its **classical mutual information** $I(a:b)=S(\{p_a\})+S(\{p_b\})-S(\{p_{ab}\})$, and the **classical part of symmetric discord** $\max_{E,F}I(a:b)$ over all pairs of finite-outcome POVMs (Eq. (25)).
--   * **General measurement on the whole system** with operators $M_m$: $p_m=\mathrm{tr}(M_m\rho M_m^\dagger)$, normalised post-measurement state $M_m\rho M_m^\dagger/p_m$, and the **demon's work** $W_t=\log_2d-\sum_mp_mS(\rho_{|m})-S(\{p_m\})$ (Eq. (40)).
--   * **Local instrument of $A$** given by Kraus operators $K_{aj}$: POVM $E_a=\sum_jK_{aj}^\dagger K_{aj}$, unnormalised outputs $\mathcal E_a(\sigma)=\sum_jK_{aj}\sigma K_{aj}^\dagger$; a measurement with operators $M_a$ is the case of one Kraus operator per outcome.
--   * **Goblins' work** (Eq. (41)) $W_l=\log_2d_{AB}-\sum_ap_aS(\rho_{A|a})-\sum_ap_aS(\rho_{B|a})-S(\{p_a\})$, with $p_a=\mathrm{tr}(E_a\rho_{AB})$, $\rho_{A|a}=\mathcal E_a(\rho_A)/p_a$ and $\rho_{B|a}=\mathrm{tr}_A(E_a\rho_{AB})/p_a$.
--   * **Mixture of instruments** $\mathcal E_a=p\mathcal E^{1}_a+(1-p)\mathcal E^{0}_a$ (p. 12), by the Kraus operators $\sqrt p\,K^1_{aj}$ and $\sqrt{1-p}\,K^0_{aj}$.
--
--   **Formalization Note** The supremum is `sSup` of a nonempty set bounded above by $\log_2(d_Ad_B)$. Zero-probability outcomes enter multiplied by $p=0$. Instruments carry several Kraus operators per outcome because a mixture of single-operator measurements is not a single-operator measurement.
-- source:
--   Modi, Brodutch, Cable, Paterek, Vedral, The classical-quantum boundary for correlations: discord and related measures, arXiv:1112.6238v3, Eq. (25), p. 7; Sec. II.I.2, p. 11; Eqs. (40)-(42), p. 12

import Definitions.hex_95.hex_f3.Def_ModiDiscord_Discord

open scoped ComplexConjugate Kronecker Matrix

namespace ModiDiscord

/-!
# Local-measurement mutual information and the work of demons and goblins

Modi et al., arXiv:1112.6238v3: symmetric discord, Eq. (25), p. 7, and the outcome mutual
information `I(a:b)` of `p_ab = tr(E_a ⊗ E_b ρ)`, Sec. II.I.2, p. 11, Sec. III.F.1, p. 23;
demons, Eq. (40), and goblins, Eq. (41), Sec. II.I.4, p. 12.
-/

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- **Joint outcome distribution** `p_ab = tr((E_a ⊗ F_b) ρ_AB)` of local POVMs `E` on `A` and `F`
on `B` (Sec. II.I.2, p. 11; real part of the trace). -/
noncomputable def jointProb {O P : Type} (ρ : Matrix (A × B) (A × B) ℂ) (E : O → Matrix A A ℂ)
    (F : P → Matrix B B ℂ) (op : O × P) : ℝ :=
  (Matrix.trace ((E op.1 ⊗ₖ F op.2) * ρ)).re

/-- **Classical mutual information** `I(a:b) = S({p_a}) + S({p_b}) − S({p_ab})` of a finite joint
distribution (Eq. (1), p. 3, for classical variables; bits). -/
noncomputable def classicalMI {O P : Type} [Fintype O] [Fintype P] (q : O × P → ℝ) : ℝ :=
  shannon (fun o => ∑ p, q (o, p)) + shannon (fun p => ∑ o, q (o, p)) - shannon q

/-- **Outcome mutual information** `I(a:b)` of the local measurement `{E_a ⊗ F_b}` on `ρ_AB`. -/
noncomputable def outcomeMI {O P : Type} [Fintype O] [Fintype P] (ρ : Matrix (A × B) (A × B) ℂ)
    (E : O → Matrix A A ℂ) (F : P → Matrix B B ℂ) : ℝ :=
  classicalMI (jointProb ρ E F)

/-- **Classical part of symmetric discord** `max_{E_a ⊗ E_b} I(ρ'_AB)` (Eq. (25), p. 7; Sec.
III.F.1, p. 23): the supremum of `I(a:b)` over all pairs of POVMs on `A` and on `B` with any
finite numbers of outcomes (`sSup`; nonempty, bounded above by `log₂ (d_A d_B)`). -/
noncomputable def symClassicalCorr (ρ : Matrix (A × B) (A × B) ℂ) : ℝ :=
  sSup {x : ℝ | ∃ (n m : ℕ) (E : Fin n → Matrix A A ℂ) (F : Fin m → Matrix B B ℂ),
    QAlgorithms.IsPOVM E ∧ QAlgorithms.IsPOVM F ∧ x = outcomeMI ρ E F}

/-- **Probability of the outcome with measurement operator `M`**, `p_m = tr(M ρ M†)` (Sec. II.I.4,
p. 12). -/
noncomputable def measProb {ι : Type} [Fintype ι] (ρ M : Matrix ι ι ℂ) : ℝ :=
  (Matrix.trace (M * ρ * Mᴴ)).re

/-- **Normalised post-measurement state** `M ρ M†/p_m` (Sec. II.I.4, p. 12; the page writes
`ρ_{AB|m} = M_m ρ_AB M_m†` without the normalisation; zero matrix when `p_m = 0`). -/
noncomputable def postState {ι : Type} [Fintype ι] (ρ M : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ((measProb ρ M : ℂ)⁻¹) • (M * ρ * Mᴴ)

/-- **Demon's work** `W_t = log₂ d − Σ_m p_m S(ρ_{|m}) − S({p_m})`, Eq. (40), p. 12, for a general
measurement with operators `M_m` (any finite outcome type) on the whole system `ι` (`d = |ι|`). -/
noncomputable def workTotal {ι O : Type} [Fintype ι] [DecidableEq ι] [Fintype O]
    (ρ : Matrix ι ι ℂ) (M : O → Matrix ι ι ℂ) : ℝ :=
  Real.logb 2 (Fintype.card ι) -
    ∑ m, measProb ρ (M m) * QAlgorithms.vnEntropy (postState ρ (M m)) -
    shannon (fun m => measProb ρ (M m))

/-- **POVM of a local instrument** on `A` given by Kraus operators `K a j` (outcome `a`, Kraus index
`j`): `E_a = Σ_j K_{aj}† K_{aj}`. A measurement with operators `M_a` (Sec. II.I.4) is the case of
one Kraus operator per outcome (`R = Unit`). -/
noncomputable def instrPOVM {O R : Type} [Fintype R] (K : O → R → Matrix A A ℂ) (a : O) :
    Matrix A A ℂ :=
  ∑ j, (K a j)ᴴ * K a j

/-- **Unnormalised output** `ℰ_a(σ) = Σ_j K_{aj} σ K_{aj}†` of outcome `a` of the instrument. -/
noncomputable def instrOut {O R : Type} [Fintype R] (K : O → R → Matrix A A ℂ) (a : O)
    (σ : Matrix A A ℂ) : Matrix A A ℂ :=
  ∑ j, K a j * σ * (K a j)ᴴ

/-- **Goblins' local work** `W_l = log₂ d_AB − Σ_a p_a S(ρ_{A|a}) − Σ_a p_a S(ρ_{B|a}) − S({p_a})`,
Eq. (41), p. 12, when goblin `A` measures with the instrument `K`: `p_a = tr(E_a ρ_AB)`,
`ρ_{A|a} = ℰ_a(ρ_A)/p_a` (the post-measurement state of `A`), `ρ_{B|a} = tr_A(E_a ρ_AB)/p_a`. -/
noncomputable def workLocal {O R : Type} [Fintype O] [Fintype R] (ρ : Matrix (A × B) (A × B) ℂ)
    (K : O → R → Matrix A A ℂ) : ℝ :=
  Real.logb 2 (Fintype.card (A × B)) -
    ∑ a, probA ρ (instrPOVM K a) * QAlgorithms.vnEntropy
      (((probA ρ (instrPOVM K a) : ℂ)⁻¹) • instrOut K a (QAlgorithms.traceRight ρ)) -
    ∑ a, probA ρ (instrPOVM K a) * QAlgorithms.vnEntropy (condStateB ρ (instrPOVM K a)) -
    shannon (fun a => probA ρ (instrPOVM K a))

/-- **Convex mixture of two instruments** `ℰ_a = p ℰ¹_a + (1 − p) ℰ⁰_a` (p. 12), realised by the
Kraus operators `√p K¹_{aj}` and `√(1−p) K⁰_{aj}` (Kraus index `R₁ ⊕ R₀`); its POVM is
`p E¹_a + (1 − p) E⁰_a`. -/
noncomputable def mixInstr {O R₁ R₀ : Type} (p : ℝ) (K₁ : O → R₁ → Matrix A A ℂ)
    (K₀ : O → R₀ → Matrix A A ℂ) : O → R₁ ⊕ R₀ → Matrix A A ℂ :=
  fun a j => Sum.elim (fun j₁ => (Real.sqrt p : ℂ) • K₁ a j₁)
    (fun j₀ => (Real.sqrt (1 - p) : ℂ) • K₀ a j₀) j

/-! ### Sanity tests -/

example {O P : Type} [Fintype O] [Fintype P] : classicalMI (fun _ : O × P => (0 : ℝ)) = 0 := by
  simp [classicalMI, shannon]

end ModiDiscord


