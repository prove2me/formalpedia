-- Prove2me | Definitions.hex_b7.hex_3e.Def_AdvFTQC_AlphabetReduction_SmoothMending
-- name    : AdvFTQC_AlphabetReduction_SmoothMending
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-09T09:03:54.742085+00:00
-- url     : https://prove2.me/theorems/b73e0549-3626-5a6d-a707-a135ccc17588
-- title:
--   Definition 7.8 — smoothly-mending fault-tolerant gadgets; the classical function gates, partial runs and bad sets of the proof of Lemma 7.9 (corrected: $2^S\to$ nonempty subsets of $S$)
-- statement:
--   Definition 7.8 (pp. 90-91). Let $\mathcal Q=\mathcal Q_{G,D_{\rm in},D_{\rm out},T}$ be the circuit of Definition 7.6, Item 2, for $G=CF_{Z,f}$ on $\bar b$ qudits, and let $\lambda_{\rm run}\ge0$. Then $(\mathcal Q,\lambda_{\rm run},D_{\rm in}^{\sqcup\bar b},D_{\rm out}^{\sqcup\bar b})$ is a **smoothly-mending fault-tolerant gadget** for $\bar{\mathcal O}[*]=\{(\phi^{-1})^{\sqcup\bar b}\circ G[\bar\zeta]\circ\phi^{\sqcup\bar b}:\bar\zeta\in\mathbb C^{\mathbb F_{q'}^{\bar b}}\}$ if the following holds.
--
--   Fix any $B_{\rm in},B_{\rm run}\subseteq[\bar b]$, any $\lambda_{{\rm run},1},\dots,\lambda_{{\rm run},\bar b}\in[0,\lambda_{\rm run}]$ and any $\ell$. The bad sets are:
--   * $\mathcal E_{{\rm in},b}=\mathcal E_{\rm in}$ for $b\in B_{\rm in}$, and $\emptyset$ otherwise;
--   * $\mathcal E_{{\rm run},b}=2^{N_0\sqcup N_1'}|^{\sqcup T}_{\ge\lambda_{{\rm run},b}}$ for $b\in B_{\rm run}$, and "no fault in $S=(N_1'\times(\{2,\dots,T_1\}\sqcup\{T-T_2+1,\dots,T-1\}))\sqcup((N_1'\setminus N_1)\times\{T_1+1,T\})$" for $b\notin B_{\rm run}$;
--   * $\mathcal E_{{\rm out},b}=2^{[n]^u}|_{\ge\lambda_{\min}(u,n,\lambda_{{\rm run},b})}$ for $b\in B_{\rm run}$, and $\emptyset$ otherwise.
--
--   Then for every $\rho$, every $\mathcal E'_{\rm in}$-deviation $\sigma$ of $\mathrm{Enc}^{\sqcup\bar b}\otimes I_\ell(\rho)$, every $\mathcal E'_{\rm run}$-avoiding fault $F$ and every postselection $\zeta$, $\mathcal Q[F,\zeta]\otimes I_\ell(\sigma)=\sum_i\sigma_i$. Each $\sigma_i$ is an $\mathcal E'_{\rm out}$-deviation of $(\mathrm{Enc}^{\sqcup\bar b}\circ\bar{\mathcal O}[\bar\zeta_i]\circ L_i)\otimes I_\ell(\rho)$, with $L_i$ supported in $([\bar b]\setminus B_{\rm in})\times K$.
--
--   The module also defines:
--   * the classical function gate $CF^\zeta_{Z,g}$ between two registers (Claim 7.10);
--   * the isometry $|x\rangle\langle x'|\mapsto|g(x)\rangle\langle g(x')|$ (Claim 7.11);
--   * the state after the first $t$ time steps, $\mathcal Q_{\le t}[F,\zeta]\otimes I_\ell(\sigma)$ (p. 102);
--   * the families $\bigsqcup_b\mathcal E_b$ with $\mathcal E_b=2^{[n]^u}|_{\ge\lambda_b}$ on a subset of the blocks.
--
--   **Formalization Note** The source prints $\mathcal E_{{\rm run},b}=2^S$ for $b\notin B_{\rm run}$. That family contains $\emptyset$, and no set avoids a family containing $\emptyset$ (Definition 3.21), so the definition would be vacuous. The text (p. 90: no errors during the initialization and error-correction subroutines) and its use on p. 104 mean that the fault has no support in $S$. The family is therefore taken to be the nonempty subsets of $S$; this is a disclosed correction. Time step $t$ is index $t-1$. $\mathcal E'_{\rm in}$ and $\mathcal E'_{\rm out}$ carry no bad sets on the external system (mission I's convention).
-- source:
--   Breuckmann, Golowich, Vazirani, Fault-Tolerant Quantum Computation with Adversarial Errors, arXiv:2608.16857v2, Definition 7.8, pp. 90-91; proof of Lemma 7.9, pp. 92-97

import Mathlib
import Definitions.hex_91.hex_72.Def_AdvFTQC_AlphabetReduction_SimCircuits

open scoped BigOperators Matrix

namespace AdvFTQC.AlphabetReduction

/-!
# Smoothly-mending fault-tolerant gadgets (Definition 7.8) and the objects of the proof of Lemma 7.9

N. P. Breuckmann, L. Golowich, U. Vazirani, *Fault-Tolerant Quantum Computation with Adversarial
Errors*, arXiv:2608.16857v2: Definition 7.8 (pp. 90-91) and the proof of Lemma 7.9, Item 2
(Claims 7.10-7.12, pp. 92-97).

**Formalization Note.**
* Definition 7.8 is stated for the circuits of Definition 7.6, Item 2, on the qudits
  `CFQudits b̄ V A₁ = (N₀ ⊔ N'₁)^{⊔b̄}`; it uses their times `T₁`, `T₂`.
* Time step `t` of the paper is index `t − 1`. The family `E_{run,b}` for `b ∉ B_run` is printed as
  `2^S` with `S = (N'₁ × ({2, …, T₁} ⊔ {T − T₂ + 1, …, T − 1})) ⊔ ((N'₁ ∖ N₁) × {T₁ + 1, T})`;
  `2^S` contains `∅`, and a family containing `∅` is avoided by no set (Definition 3.21), which would
  make the definition vacuous. The text (p. 90: "does not allow for any errors during the execution
  of the initialization and error-correction subroutines") and its use on p. 104 mean "no fault
  inside `S`": the family is the nonempty subsets of `S` (`cfRunBad`). This is a disclosed
  correction.
* `E'_in`, `E'_out` carry no bad sets on the external system `[ℓ]` (mission I's `extBad`).
* "`L_i` supported inside `([b̄] ∖ B_in) × [κ]`" is `supp(L_i) ⊆ {(b, κ) : b ∉ B_in}`.
* `cfZMap g ζ` is the classical function gate `ρ ↦ Σ_x ζ_x ⟨x|ρ|x⟩ |g(x)⟩⟨g(x)|` between two
  registers (`CF_{Z,F₀}` of Claim 7.10 maps `N₀^{⊔b̄}` to `K^{⊔b̄}`); `basisMapSup g` is
  `|x⟩⟨x'| ↦ |g(x)⟩⟨g(x')|` (the isometry `Enc₀` of Claim 7.11).
* `Q.partialRun F ζ L t σ` is the state of `N ⊔ L` after the first `t` time steps of `Q[F, ζ] ⊗ I_L`
  (the notation `Q_{≤t}` of p. 102).
-/

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

section Gates

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- The `ζ`-postselected classical function gate from the register `A` to the register `B`:
`ρ ↦ Σ_x ζ_x ⟨x|ρ|x⟩ |g(x)⟩⟨g(x)|` (Definition 3.13; `CF_{Z,F₀}` in Claim 7.10). -/
noncomputable def cfZMap (g : (A → F) → (B → F)) (ζ : (A → F) → ℂ) : AdvFTQC.Gadgets.SupOp F A B :=
  AdvFTQC.Gadgets.ofLiouville fun yy xx => if xx.1 = xx.2 ∧ yy.1 = g xx.1 ∧ yy.2 = g xx.1 then ζ xx.1 else 0

/-- `|x⟩⟨x'| ↦ |g(x)⟩⟨g(x')|` (the isometry `Enc₀` of Claim 7.11 for `g = (Enc₀)^{⊔b̄}`). -/
noncomputable def basisMapSup (g : (A → F) → (B → F)) : AdvFTQC.Gadgets.SupOp F A B :=
  AdvFTQC.Gadgets.ofLiouville fun yy xx => if yy.1 = g xx.1 ∧ yy.2 = g xx.2 then 1 else 0

end Gates

section PartialRun

variable {N I O M : Type} {T : ℕ} [Fintype N] [DecidableEq N] [Fintype I] [DecidableEq I]

/-- The state of the qudits `N` (and the external system `L`) after the first `t` time steps of
`Q[F, ζ] ⊗ I_L` on input `σ` (p. 102): `F_t ∘ Q_t[ζ] ∘ ⋯ ∘ F_1 ∘ Q_1[ζ](σ ⊗ |0⟩⟨0|)`. -/
noncomputable def Circuit.partialRun (Q : Circuit F N I O M T) (Fa : Fin T → AdvFTQC.Gadgets.SupOp F N N)
    (ζ : M → ℂ) (L : Type) [Fintype L] [DecidableEq L] (t : ℕ) (σ : AdvFTQC.Gadgets.Op F (I ⊕ L)) : AdvFTQC.Gadgets.Op F (N ⊕ L) :=
  ((List.finRange T).filter fun s => s.val < t).foldl
    (fun X s => AdvFTQC.Gadgets.tensorId (Fa s) L (AdvFTQC.Gadgets.tensorId (Q.step s ζ) L X))
    (embedZero (Q.inE.sumMap (Function.Embedding.refl L)) σ)

end PartialRun

section BadSets

variable {V A₁ : Type} [Fintype V] [DecidableEq V] [Fintype A₁] [DecidableEq A₁]

/-- Block `i` of `(N₀ ⊔ N'₁)^{⊔b̄} × [T]`. -/
def blockTime (b : ℕ) (T : ℕ) (i : Fin b) :
    ((V ⊕ (V ⊕ A₁)) × Fin T) ↪ (CFQudits b V A₁ × Fin T) :=
  (Function.Embedding.sigmaMk (β := fun _ : Fin b => V ⊕ (V ⊕ A₁)) i).prodMap
    (Function.Embedding.refl (Fin T))

open Classical in
/-- The set `S = (N'₁ × ({2, …, T₁} ⊔ {T − T₂ + 1, …, T − 1})) ⊔ ((N'₁ ∖ N₁) × {T₁ + 1, T})` of one
block (Definition 7.8), with time step `t` at index `t − 1`. -/
noncomputable def cfForbidden (T₁ T₂ T : ℕ) : Finset ((V ⊕ (V ⊕ A₁)) × Fin T) :=
  Finset.univ.filter fun p =>
    (p.1.isRight = true ∧
      ((1 ≤ p.2.val ∧ p.2.val + 1 ≤ T₁) ∨ (T - T₂ ≤ p.2.val ∧ p.2.val + 2 ≤ T))) ∨
    ((∃ a, p.1 = Sum.inr (Sum.inr a)) ∧ (p.2.val = T₁ ∨ p.2.val + 1 = T))

/-- `E_{run,b}` of Definition 7.8 for `b ∉ B_run`: the nonempty subsets of `S` (a fault avoids it
iff it has no support in `S`; see the Formalization Note). -/
noncomputable def cfRunBad (T₁ T₂ T : ℕ) : Set (Finset ((V ⊕ (V ⊕ A₁)) × Fin T)) :=
  {e | e.Nonempty ∧ e ⊆ cfForbidden T₁ T₂ T}

/-- `E'_run = ⊔_{b ∈ [b̄]} E_{run,b}` of Definition 7.8: `2^{N₀ ⊔ N'₁}|^{⊔T}_{≥λ_{run,b}}` on block
`b ∈ B_run`, `cfRunBad` on block `b ∉ B_run`. -/
noncomputable def smoothRunBad (b T₁ T₂ T : ℕ) (Brun : Finset (Fin b)) (lamB : Fin b → ℝ) :
    Set (Finset (CFQudits b V A₁ × Fin T)) :=
  ⋃ i : Fin b, (fun e => e.map (blockTime b T i)) ''
    (if i ∈ Brun then badPow (atLeast (allSubsets (V ⊕ (V ⊕ A₁))) (lamB i)) T
      else cfRunBad T₁ T₂ T)

/-- `⊔_{b ∈ [b̄]} E_b` with `E_b = 2^V|_{≥λ_b}` for `b ∈ B` and `E_b = ∅` for `b ∉ B`
(`E_{in,b}`, `E_{out,b}` of Definition 7.8, `E_1` of Claim 7.12). -/
def blockBad (b : ℕ) (B : Finset (Fin b)) (lam : Fin b → ℝ) : Set (Finset (Σ _ : Fin b, V)) :=
  badSigma fun i => if i ∈ B then atLeast (allSubsets V) (lam i) else ∅

end BadSets

section Smooth

variable {F' : Type} [Field F'] [Fintype F'] [DecidableEq F'] [Algebra F F']
variable {u n k : ℕ} {K₀' : Type} [Fintype K₀'] [DecidableEq K₀'] {A₁ : Type} [Fintype A₁]
  [DecidableEq A₁]

/-- `Ō[ζ̄] = (ϕ^{-1}_{q,q'})^{⊔b̄} ∘ CF^{ζ̄}_{Z,f} ∘ ϕ^{⊔b̄}_{q,q'}` (Definition 7.8), for `f : F_{q'}^{b̄} →
F_{q'}^{b̄}` and a postselection `ζ̄ ∈ C^{F_{q'}^{b̄}}`. -/
noncomputable def cfLogical {K : Type} [Fintype K] [DecidableEq K] (φ : (K → F) ≃ₗ[F] F') (b : ℕ)
    (f : (Fin b → F') → (Fin b → F')) (ζb : (Fin b → F') → ℂ) :
    AdvFTQC.Gadgets.SupOp F (Σ _ : Fin b, K) (Σ _ : Fin b, K) :=
  conjOp (phiLabels (Fin b) φ) (phiLabels (Fin b) φ) (AdvFTQC.ErrorCorrection.cfZOn f ζb)

/-- **Smoothly-mending fault-tolerant gadget** (Definition 7.8, pp. 90-91). For the circuit
`Q = Q_{G, D_in, D_out, T}` of Definition 7.6, Item 2 (`G = CF_{Z,f}` on `b̄` qudits, with times `T₁`,
`T₂` of `Q₁`, `Q₂`) and `λ_run ≥ 0`, `(Q, λ_run, D_in^{⊔b̄}, D_out^{⊔b̄})` is smoothly mending for
`Ō[*] = {Ō[ζ̄] : ζ̄}` if for all `B_in, B_run ⊆ [b̄]`, all `λ_{run,1}, …, λ_{run,b̄} ∈ [0, λ_run]`, all
`ℓ`, all `ρ`, every `E'_in`-deviation `σ` of `Enc^{⊔b̄} ⊗ I_ℓ(ρ)`, every `E'_run`-avoiding fault `F`
and every postselection `ζ`, `Q[F, ζ] ⊗ I_ℓ(σ) = Σ_i σ_i` with each `σ_i` an `E'_out`-deviation of
`(Enc^{⊔b̄} ∘ Ō[ζ̄_i] ∘ L_i) ⊗ I_ℓ(ρ)` for a postselection `ζ̄_i` and a superoperator `L_i`
supported in `([b̄] ∖ B_in) × K`. Here `E_in = 2^{[n]^u}|_{≥λ_max}` (Definition 7.6) and
`λ_{out,b} = λ_min(u, n, λ_{run,b})`. -/
def IsSmoothlyMending (η : ℝ) (C₀ : EncodedCode F (Fin u → Fin n) (Fin u → Fin k) K₀')
    (K : Finset (Fin u → Fin k)) (φ : (↥K → F) ≃ₗ[F] F') (b : ℕ)
    (f : (Fin b → F') → (Fin b → F')) {M : Type} {T : ℕ}
    (Q : Circuit F (CFQudits b (Fin u → Fin n) A₁) (Σ _ : Fin b, Fin u → Fin n)
      (Σ _ : Fin b, Fin u → Fin n) M T) (T₁ T₂ : ℕ) (lamRun : ℝ) : Prop :=
  ∀ (Bin Brun : Finset (Fin b)) (lamB : Fin b → ℝ), (∀ i, 0 ≤ lamB i ∧ lamB i ≤ lamRun) →
  ∀ (ℓ : ℕ) (ρ : AdvFTQC.Gadgets.Op F ((Σ _ : Fin b, ↥K) ⊕ Fin ℓ))
    (σ : AdvFTQC.Gadgets.Op F ((Σ _ : Fin b, Fin u → Fin n) ⊕ Fin ℓ)),
    IsDev (extBad (blockBad b Bin fun _ => lamMax u n) (Fin ℓ))
      ((simCodePow C₀ K b 0).encSet (Fin ℓ) {ρ}) σ →
    ∀ Fa : Fin T → AdvFTQC.Gadgets.SupOp F (CFQudits b (Fin u → Fin n) A₁) (CFQudits b (Fin u → Fin n) A₁),
      IsAvoidingFault (smoothRunBad b T₁ T₂ T Brun lamB) Fa → ∀ ζ : M → ℂ,
      ∃ (r : ℕ) (σs : Fin r → AdvFTQC.Gadgets.Op F ((Σ _ : Fin b, Fin u → Fin n) ⊕ Fin ℓ))
        (ζs : Fin r → (Fin b → F') → ℂ) (Ls : Fin r → AdvFTQC.Gadgets.SupOp F (Σ _ : Fin b, ↥K) (Σ _ : Fin b, ↥K)),
        Q.corruptedRun Fa ζ (Fin ℓ) σ = ∑ j, σs j ∧
        ∀ j, AdvFTQC.Gadgets.supSupp (Ls j) ⊆ Finset.univ.filter (fun p => p.1 ∉ Bin) ∧
          IsDev (extBad (blockBad b Brun fun i => lamMin η u n (lamB i)) (Fin ℓ))
            ((simCodePow C₀ K b 0).encSet (Fin ℓ)
              {AdvFTQC.Gadgets.tensorId (cfLogical φ b f (ζs j) ∘ₗ Ls j) (Fin ℓ) ρ}) (σs j)

end Smooth

end AdvFTQC.AlphabetReduction


