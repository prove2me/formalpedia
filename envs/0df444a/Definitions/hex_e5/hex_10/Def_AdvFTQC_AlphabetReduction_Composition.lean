-- Prove2me | Definitions.hex_e5.hex_10.Def_AdvFTQC_AlphabetReduction_Composition
-- name    : AdvFTQC_AlphabetReduction_Composition
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-09T09:04:23.072687+00:00
-- url     : https://prove2.me/theorems/e5108f61-0093-5d20-be7f-7cc41daf5c14
-- title:
--   Proof of Lemma 7.15 — circuits $\mathcal Q''$, $\tilde{\mathcal Q}$, support of $\tilde{\mathbf F}'$, sets $A_{t'}$ (corrected: middle gate of $\mathcal Q''$ is $CF_{Z,f}$)
-- statement:
--   The objects that the proof of Lemma 7.15 constructs (pp. 99-102).
--
--   * **$\mathcal Q''$** (`tripleCircuit`, pp. 99-100). It has time $T''=3T'+1$. Each time step of $\mathcal Q'$ becomes three time steps:
--     * a gate $CF_{X,f}$ becomes $H^{\otimes\bar b}\circ CF_{Z,f}\circ(H^\dagger)^{\otimes\bar b}$;
--     * every other gate $G$ becomes $I\circ G\circ I$.
--
--     The last step applies the identity to the output qudits $[n'_{\rm out}]$ and $\mathrm{Init}_Z$ to $N'\setminus[n'_{\rm out}]$. Idle qudits carry the identity gate $I=X^0$, so the gates $G_{t',1},\dots,G_{t',m_{t'}}$ of each layer act on qudits $B_{t',1}\sqcup\dots\sqcup B_{t',m_{t'}}=N'$.
--   * **The ingredients of Definition 7.6** (`SimGadgets`):
--     * the gadgets $\mathcal Q_1^G$, $\mathcal Q_2^G$ of Item 1 for every gate $G$ of Lemma 7.4;
--     * the gadgets $\mathcal Q_1$, $\mathcal Q_2$, $\mathrm{Enc}_0$ and $x_{\min}$ of Item 2.
--
--     They are placed on $N^{\sqcup\bar b}$ for the set $N=N_0\sqcup(N_1\sqcup A_1)$, with $N_0\cong N_1\cong[n]^u$.
--   * **$\tilde{\mathcal Q}$** (`substCircuit`, p. 100). It has qudits $\tilde N=N'\times N$ and time $\tilde T=TT''$. For every $t'\in[T'']$, time steps $T(t'-1)+1,\dots,Tt'$ apply, for every gate $G$ of $\mathcal Q''_{t'}$, the circuit $\mathcal Q_{G,D_{\rm in},D_{\rm out},T}$ of Definition 7.6 on the qudits $B\times N$ of $G$. The postselection coordinates are those of the gadgets.
--   * **$\mathrm{supp}(\tilde{\mathbf F}')\subseteq\tilde N\times\{0,\dots,\tilde T\}$** (`swapSupport`, pp. 100-102). It follows cases 1(a), 1(b), 2(a), 2(b) of the proof, depending on whether (76) resp. (77) holds in the window. It contains:
--     * the qudits on which $\tilde{\mathbf F}'$ applies the Paulis of $\tilde{\mathbf F}$;
--     * the qudits of $\tilde N$ swapped with the ancilla register $\tilde A$, at times $T(t'-1)$ and $Tt'$ (case 1(b)), resp. $T(t'-1)+\{1,T_1+1,T-T_2,T\}$ (case 2(b)).
--
--     Time $0$ is the pre-step superoperator $\tilde F'_0$.
--   * **$A_{t'}$** (`badBlocks`, p. 102): the $b\in N'$ for which swaps are inserted in window $t'$.
--   * $((\phi^{-1})^{\sqcup Y}\circ O'\circ\phi^{\sqcup X})\otimes I_\ell$ with an external system of $q$-dimensional qudits (`phiTensor`), the encoding channel $\mathrm{Enc}'$ (`encLin`), and $((\phi^{-1})^{\sqcup N'}\circ\mathcal Q''_{\le t'}[\mathbf F',\zeta'])\otimes I_\ell$ (`phiPartialRun`, Claim 7.17).
--
--   **Formalization Note**
--   * **Middle gate of $\mathcal Q''$.** The page prints "$G$ is replaced by $H^{\otimes\bar b}\circ G\circ(H^\dagger)^{\otimes\bar b}$" for $G\in CF_{X,*}$. Since $CF_{X,f}=H\,CF_{Z,f}\,H^\dagger$ (Definition 3.13) and $\mathcal Q''$ uses no $CF_X$ gate (p. 99), the middle gate is $CF_{Z,f}$; this is a disclosed correction.
--   * **Labelling.** The page labels the qudits between consecutive gadgets by $[n]^u\times N'$. A $CF_{Z,*}$ gadget (Definition 7.6, Item 2) has inputs $N_0$ and outputs $N_1\neq N_0$, so one fixed labelling is impossible.
--     * The construction keeps a flag per block (`homeFlag`) recording whether its data sits on $N_0$ or on $N_1$. The flag flips at every $CF_{Z,*}$ gadget.
--     * Every gadget is placed with $N_0\leftrightarrow N_1$ exchanged on flagged blocks. This is a relabelling of qudits, not an extra gate.
--     * The data qudits at the end of window $t'$ are `dataEmb t'`.
--   * **Indexing.** $\tilde N$ is written $N'\times N$ (outer index first, as in $(C,\mathrm{Enc})\diamond(C',\mathrm{Enc}')$). Paper time step $\tau$ is index $\tau-1$.
--   * **$N$.** $N$ is the qudit set of Definition 7.6, Item 2, and every Item-1 gadget is required to act within $N^{\sqcup\bar b}$ with inputs and outputs $N_0^{\sqcup\bar b}$. This is the page's "let $N$ be a set … such that $\mathcal Q_{G,D_{\rm in},D_{\rm out},T}$ acts on qudits labeled by a subset of $N^{\sqcup\bar b}$".
-- source:
--   Breuckmann, Golowich, Vazirani, Fault-Tolerant Quantum Computation with Adversarial Errors, arXiv:2608.16857v2, proof of Lemma 7.15, pp. 99-103; Definition 7.6, pp. 88-89; Definition 3.29, p. 30

import Mathlib
import Definitions.hex_b7.hex_3e.Def_AdvFTQC_AlphabetReduction_SmoothMending
import Definitions.hex_4f.hex_94.Def_AdvFTQC_AlphabetReduction_Concatenation

open scoped BigOperators Matrix

namespace AdvFTQC.AlphabetReduction

/-!
# The constructions of the proof of Lemma 7.15: `Q''`, `Q̃`, `supp(F̃')`, `A_{t'}`

N. P. Breuckmann, L. Golowich, U. Vazirani, *Fault-Tolerant Quantum Computation with Adversarial
Errors*, arXiv:2608.16857v2, proof of Lemma 7.15 (pp. 99-103).

**Formalization Note.**
* `Q''` (p. 99-100): each time step of `Q'` becomes three time steps. A `CF_{X,f}` gate becomes
  `H^{⊗b̄} ∘ CF_{Z,f} ∘ (H†)^{⊗b̄}`, using `CF_{X,f} = H CF_{Z,f} H†` (Definition 3.13). The page prints
  `H^{⊗b̄} ∘ G ∘ (H†)^{⊗b̄}` with `G` the `CF_X` gate itself; the middle gate is read as `CF_{Z,f}`,
  because `Q''` uses no `CF_X` gate. Every other gate `G` becomes `I ∘ G ∘ I`. The last step applies
  the identity to the output qudits and `Init_Z` to the others. As on p. 100 ("the identity gate
  `G = I` is equal to `X^0`"), every qudit on which a layer has no gate gets an explicit `X^0`
  gate (`idleFill`), so that the gates of each layer partition `N'` (`B_{t',1} ⊔ ⋯ ⊔ B_{t',m} = N'`).
* The circuits `Q_{G,D_in,D_out,T}` of Definition 7.6 are built from a choice of ingredients
  `SimGadgets`:
  * for each gate `G` of Lemma 7.4, the gadgets `Q₁^G` (for `Ō_G`) and `Q₂^G` (for `I`);
  * for the classical function gates, `Q₁` (for `Init_Z^{⊗K}`), `Q₂` (for `I_K`), `Enc₀` and `x_min`.
* **Labels.** Following p. 100, a set `N` contains the qudits of every `Q_{G,D_in,D_out,T}` on
  `N^{⊔b̄}`. Here `N = [n]^u ⊔ ([n]^u ⊔ A₁)` is the qudit set `N₀ ⊔ N'₁` of Definition 7.6, Item 2:
  * `N₀ = Sum.inl`;
  * `N₁ = Sum.inr ∘ Sum.inl`;
  * `A₁ = Sum.inr ∘ Sum.inr`.

  An Item-1 gadget acts on `N^{⊔b̄}`, with inputs and outputs on `N₀^{⊔b̄}`.
  * The page labels the qudits between consecutive gadgets by `[n]^u × N'`. A `CF_{Z,*}` gadget has
    input `N₀` and output `N₁ ≠ N₀`, so a single labelling cannot do this.
  * The Lean construction therefore keeps, for every `b ∈ N'`, a flag `homeFlag` recording whether
    the data of block `b` currently sits on `N₀` or on `N₁`. The flag flips at every `CF_{Z,*}` gadget.
  * Each gadget is placed with `N₀ ↔ N₁` swapped on the blocks whose flag is set (`relHome`). This
    relabelling changes no gate; the data qudits `[n]^u × N'` at the end of window `t'` are `dataEmb t'`.
* `Q̃` (p. 100) acts on `Ñ = N' × N`. The paper writes `N × N'`; the outer index comes first here, as
  in the concatenated code. `Q̃` uses time `T̃ = T T''`, with paper time step `T(t'−1)+s` at index
  `T(t'−1) + s − 1`. Its postselection coordinates are, for every window `t'` and every gate `i` of
  `Q''_{t'}`, those of the gadget replacing that gate.
* `supp(F̃') ⊆ Ñ × {0, …, T̃}` (pp. 100-102) is `swapSupport`, with paper times (`0` is the pre-step
  superoperator `F̃'_0`). In each case it collects:
  * the qudits of `Ñ` on which `F̃'` applies the Paulis of `F̃`;
  * the qudits of `Ñ` touched by the swaps with `Ã`.

  The parts of `F̃'` acting only on `Ã` (`Init_Z` and the noisy gadgets run in `Ã`) do not enter
  `supp(F̃') = ⊔_t (supp(F̃'_t) ∩ Ñ)` (Definition 3.29). In case 2, `(N₀ ⊔ N'₁) × {b}` is all of
  `N × {b}`.
* `A_{t'}` (p. 102) is `badBlocks`.
-/

variable {F F' : Type} [Field F] [Fintype F] [DecidableEq F] [Field F'] [Fintype F']
  [DecidableEq F']

section Tripled

variable {N' M' : Type} [Fintype N'] [DecidableEq N']

/-- The gate is a classical function gate `CF_{Z,*}`. -/
def Gate.isCFZ : Gate F' N' M' → Bool
  | Gate.cf false _ _ _ _ _ => true
  | _ => false

/-- `H` (`dagger = false`) or `H†` (`dagger = true`) on every qudit of a `CF_{X,*}` gate; no gate
for the other gates. -/
def Gate.hadLayer (dagger : Bool) : Gate F' N' M' → List (Gate F' N' M')
  | Gate.cf true m₁ m₂ _ e _ => (List.finRange (max m₁ m₂)).map fun j => Gate.had dagger (e j)
  | _ => []

/-- `CF_{X,f} ↦ CF_{Z,f}` on the same qudits and postselection block; other gates unchanged. -/
def Gate.toCFZ : Gate F' N' M' → Gate F' N' M'
  | Gate.cf true m₁ m₂ f e b => Gate.cf false m₁ m₂ f e b
  | g => g

open Classical in
/-- The gates of a layer together with an identity gate `X^0` on every qudit no gate acts on. -/
noncomputable def idleFill (gs : List (Gate F' N' M')) : List (Gate F' N' M') :=
  gs ++ (Finset.univ.filter fun v => ∀ g ∈ gs, v ∉ g.qudits).toList.map (Gate.pauliX 0)

open Classical in
/-- The layers of `Q''` (proof of Lemma 7.15, pp. 99-100), from the layers of `Q'` and the output
qudits `out ⊆ N'`. Paper time step `3j + 1` (index `3j`) applies `H†` on the qudits of each `CF_X`
gate of `Q'_{j+1}`, step `3j + 2` applies `Q'_{j+1}` with every `CF_{X,f}` replaced by `CF_{Z,f}`,
and step `3j + 3` applies `H` on the qudits of each `CF_X` gate. The last step `T'' = 3T' + 1`
applies `Init_Z` to `N' ∖ out` and the identity to `out`. Idle qudits get `X^0`. -/
noncomputable def tripleLayers {T' : ℕ} (layers : Fin T' → List (Gate F' N' M')) (out : Set N') :
    Fin (3 * T' + 1) → List (Gate F' N' M') := fun t =>
  if h : t.val < 3 * T' then
    if t.val % 3 = 0 then
      idleFill ((layers ⟨t.val / 3, by omega⟩).flatMap (Gate.hadLayer true))
    else if t.val % 3 = 1 then
      idleFill ((layers ⟨t.val / 3, by omega⟩).map Gate.toCFZ)
    else
      idleFill ((layers ⟨t.val / 3, by omega⟩).flatMap (Gate.hadLayer false))
  else
    idleFill ((Finset.univ.filter fun v => v ∉ out).toList.map (Gate.init false))

/-- **The circuit `Q''`** of the proof of Lemma 7.15 (pp. 99-100): time `T'' = 3T' + 1`, the same
qudits, inputs, outputs and postselection coordinates as `Q'`, and layers `tripleLayers` built from
the layers `layers` of `Q'`. -/
noncomputable def tripleCircuit {V'in V'out : Type} {T' : ℕ} (Q' : Circuit F' N' V'in V'out M' T')
    (layers : Fin T' → List (Gate F' N' M')) : Circuit F' N' V'in V'out M' (3 * T' + 1) where
  inE := Q'.inE
  outE := Q'.outE
  step t ζ := layerSup (tripleLayers layers (Set.range Q'.outE) t) ζ

end Tripled

section Gadgets

variable (F F')

/-- **The ingredients of the circuits `Q_{G,D_in,D_out,T}` of Definition 7.6** (with time `T`),
placed on `N^{⊔b̄}` for `N = V ⊔ (V ⊔ A)` (`V = [n]^u`):
* for each gate `G` of Lemma 7.4 on `b̄` qudits, the gadgets `Q₁^G` (times `T₁^G`) and `Q₂^G`
  (times `T₂^G`) of Item 1, on `N^{⊔b̄}`;
* the gadgets `Q₁` (for `Init_Z^{⊗K}`) and `Q₂` (for `I_K`) of Item 2, on `N'₁ = V ⊔ A`;
* `Enc₀` and `x_min` of Item 2 (Equations (54)-(56)). -/
structure SimGadgets (V A K : Type) where
  /-- Postselection coordinates of `Q₁^G`. -/
  M₁ : SimGate F' → Type
  /-- Postselection coordinates of `Q₂^G`. -/
  M₂ : SimGate F' → Type
  /-- Time of `Q₁^G`. -/
  T₁ : SimGate F' → ℕ
  /-- Time of `Q₂^G`. -/
  T₂ : SimGate F' → ℕ
  /-- The gadget `Q₁^G` of Item 1 on `N^{⊔b̄}`. -/
  Q₁ : ∀ G : SimGate F', Circuit F (Σ _ : Fin G.arity, V ⊕ (V ⊕ A)) (Σ _ : Fin G.arity, V)
    (Σ _ : Fin G.arity, V) (M₁ G) (T₁ G)
  /-- The gadget `Q₂^G` of Item 1 on `N^{⊔b̄}`. -/
  Q₂ : ∀ G : SimGate F', Circuit F (Σ _ : Fin G.arity, V ⊕ (V ⊕ A)) (Σ _ : Fin G.arity, V)
    (Σ _ : Fin G.arity, V) (M₂ G) (T₂ G)
  /-- Postselection coordinates of the Item-2 gadget `Q₁`. -/
  cM₁ : Type
  /-- Postselection coordinates of the Item-2 gadget `Q₂`. -/
  cM₂ : Type
  /-- Time `T₁` of the Item-2 gadget `Q₁`. -/
  cT₁ : ℕ
  /-- Time `T₂` of the Item-2 gadget `Q₂`. -/
  cT₂ : ℕ
  /-- The gadget `Q₁` for `Init_Z^{⊗K}` of Item 2, on `N'₁ = V ⊔ A`. -/
  cQ₁ : Circuit F (V ⊕ A) V V cM₁ cT₁
  /-- The gadget `Q₂` for `I_K` of Item 2, on `N'₁ = V ⊔ A`. -/
  cQ₂ : Circuit F (V ⊕ A) V V cM₂ cT₂
  /-- `Enc₀ : F^K → C_Z` of Item 2(a). -/
  Enc0 : (K → F) →ₗ[F] (V → F)
  /-- `x_min` of Equations (54)-(55). -/
  xmin : (V → F) → (K → F)

variable {F F'}
variable {V A K : Type} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] [Fintype K]
  [DecidableEq K]

/-- The relabelling `N₀ ↔ N₁` of `N = N₀ ⊔ (N₁ ⊔ A₁)`. -/
def swapHome (V A : Type) : V ⊕ (V ⊕ A) ≃ V ⊕ (V ⊕ A) where
  toFun
    | Sum.inl v => Sum.inr (Sum.inl v)
    | Sum.inr (Sum.inl v) => Sum.inl v
    | Sum.inr (Sum.inr a) => Sum.inr (Sum.inr a)
  invFun
    | Sum.inl v => Sum.inr (Sum.inl v)
    | Sum.inr (Sum.inl v) => Sum.inl v
    | Sum.inr (Sum.inr a) => Sum.inr (Sum.inr a)
  left_inv x := by rcases x with v | v | a <;> rfl
  right_inv x := by rcases x with v | v | a <;> rfl

/-- `swapHome` if the flag is set, the identity otherwise. -/
def relHome (V A : Type) (h : Bool) : V ⊕ (V ⊕ A) ≃ V ⊕ (V ⊕ A) :=
  if h then swapHome V A else Equiv.refl _

variable {N' M' : Type} [Fintype N'] [DecidableEq N']

/-- The placement of a gadget on `N^{⊔b̄}` onto the qudits `B × N ⊆ Ñ = N' × N` of a gate with
qudits `e : Fin b̄ ↪ N'`, relabelled by `relHome` on the blocks whose flag `hm` is set. -/
def blockEmb (b : ℕ) (e : Fin b ↪ N') (hm : N' → Bool) :
    (Σ _ : Fin b, V ⊕ (V ⊕ A)) ↪ N' × (V ⊕ (V ⊕ A)) where
  toFun p := (e p.1, relHome V A (hm (e p.1)) p.2)
  inj' := by
    rintro ⟨i, x⟩ ⟨j, y⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hij : i = j := e.injective h1
    subst hij
    have hxy : x = y := (relHome V A _).injective h2
    subst hxy
    rfl

/-- The single qudit `v` as an embedding of `Fin 1`. -/
def finOneEmb (v : N') : Fin 1 ↪ N' :=
  ⟨fun _ => v, fun a b _ => Subsingleton.elim a b⟩

/-- The postselection coordinates of the gadget replacing the gate `g` of `Q''`: those of
`Q₁^G ⊔ Q₂^G` for a gate `G` of Lemma 7.4, those of the circuit of Definition 7.6, Item 2, for
`CF_{Z,*}`, none for `CF_{X,*}` (which `Q''` does not contain). -/
def SimGadgets.PostOf (S : SimGadgets F F' V A K) : Gate F' N' M' → Type
  | Gate.had d _ => S.M₁ (SimGate.had d) ⊕ S.M₂ (SimGate.had d)
  | Gate.pauliX a _ => S.M₁ (SimGate.pauliX a) ⊕ S.M₂ (SimGate.pauliX a)
  | Gate.pauliZ a _ => S.M₁ (SimGate.pauliZ a) ⊕ S.M₂ (SimGate.pauliZ a)
  | Gate.cx a _ => S.M₁ (SimGate.cx a) ⊕ S.M₂ (SimGate.cx a)
  | Gate.ccx a _ => S.M₁ (SimGate.ccx a) ⊕ S.M₂ (SimGate.ccx a)
  | Gate.init α _ => S.M₁ (SimGate.init α) ⊕ S.M₂ (SimGate.init α)
  | Gate.cf false m₁ m₂ _ _ _ => CFPost F (max m₁ m₂) V S.cM₁ S.cM₂
  | Gate.cf true _ _ _ _ _ => Empty

/-- Time step `s` of `Q_{G,D_in,D_out,T}` of Definition 7.6, Item 1 (`idleSeq Q₁^G Q₂^G T`), placed on
the qudits `e` of `Ñ`. -/
noncomputable def SimGadgets.item1Win (S : SimGadgets F F' V A K) (T : ℕ) (G : SimGate F')
    (e : Fin G.arity ↪ N') (hm : N' → Bool) (s : Fin T) (ζ : S.M₁ G ⊕ S.M₂ G → ℂ) :
    AdvFTQC.Gadgets.SupOp F (N' × (V ⊕ (V ⊕ A))) (N' × (V ⊕ (V ⊕ A))) :=
  placeSup (blockEmb G.arity e hm) ((idleSeq (S.Q₁ G) (S.Q₂ G) T).step s ζ)

/-- Time step `s` of the circuit `Q_{g,D_in,D_out,T}` replacing the gate `g` of `Q''`, placed on the
qudits of `g` in `Ñ = N' × N`:
* Definition 7.6, Item 1, for the gates of Lemma 7.4;
* Item 2, with `F` of Equation (56) for `f` padded as in Definition 3.13 (`cfWord`), for `CF_{Z,f}`;
* the identity for `CF_{X,*}`, which does not occur in `Q''`. -/
noncomputable def SimGadgets.gateWin [Algebra F F'] (S : SimGadgets F F' V A K)
    (φ : (K → F) ≃ₗ[F] F') (T : ℕ) (hm : N' → Bool) (s : Fin T) :
    (g : Gate F' N' M') → (S.PostOf g → ℂ) → AdvFTQC.Gadgets.SupOp F (N' × (V ⊕ (V ⊕ A))) (N' × (V ⊕ (V ⊕ A)))
  | Gate.had d v, ζ => S.item1Win T (SimGate.had d) (finOneEmb v) hm s ζ
  | Gate.pauliX a v, ζ => S.item1Win T (SimGate.pauliX a) (finOneEmb v) hm s ζ
  | Gate.pauliZ a v, ζ => S.item1Win T (SimGate.pauliZ a) (finOneEmb v) hm s ζ
  | Gate.cx a e, ζ => S.item1Win T (SimGate.cx a) e hm s ζ
  | Gate.ccx a e, ζ => S.item1Win T (SimGate.ccx a) e hm s ζ
  | Gate.init α v, ζ => S.item1Win T (SimGate.init α) (finOneEmb v) hm s ζ
  | Gate.cf false m₁ m₂ f e _, ζ =>
      placeSup (blockEmb (max m₁ m₂) e hm)
        ((cfCircuit (max m₁ m₂) (cfMap (max m₁ m₂) S.Enc0 φ (AdvFTQC.Gadgets.cfWord f) S.xmin) S.cQ₁ S.cQ₂ T).step
          s ζ)
  | Gate.cf true _ _ _ _ _, _ => LinearMap.id

open Classical in
/-- `homeFlag L t' b`: whether, after the first `t'` windows, the data of block `b ∈ N'` sits on
`N₁` (`true`) or on `N₀` (`false`). It flips at every window in which `b` is a qudit of a
`CF_{Z,*}` gate. -/
noncomputable def homeFlag {T'' : ℕ} (L : Fin T'' → List (Gate F' N' M')) : ℕ → N' → Bool
  | 0, _ => false
  | t + 1, b => xor (homeFlag L t b)
      (if h : t < T'' then decide (∃ g ∈ L ⟨t, h⟩, g.isCFZ = true ∧ b ∈ g.qudits) else false)

/-- The data qudits `[n]^u × N' ⊆ Ñ` after the first `t'` windows: block `b`, position `v` sits at
`(b, N₀(v))` or `(b, N₁(v))` according to `homeFlag`. -/
noncomputable def dataEmb {T'' : ℕ} (L : Fin T'' → List (Gate F' N' M')) (t' : ℕ) :
    (Σ _ : N', V) ↪ N' × (V ⊕ (V ⊕ A)) where
  toFun p := (p.1, relHome V A (homeFlag L t' p.1) (Sum.inl p.2))
  inj' := by
    rintro ⟨a, x⟩ ⟨a', x'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    subst h1
    have := Sum.inl_injective ((relHome V A _).injective h2)
    subst this
    rfl

/-- The postselection coordinates of `Q̃`: for every window `t'` and every gate `i` of `Q''_{t'}`,
those of the gadget replacing it. -/
abbrev SimGadgets.SubstPost (S : SimGadgets F F' V A K) {T'' : ℕ}
    (L : Fin T'' → List (Gate F' N' M')) : Type :=
  Σ w : Fin T'', Σ i : Fin (L w).length, S.PostOf ((L w).get i)

/-- **The circuit `Q̃`** of the proof of Lemma 7.15 (p. 100). It has qudits `Ñ = N' × N`, time
`T̃ = T T''`, inputs `V'_in × [n]^u` and outputs `V'_out × [n]^u`. For every `t' ∈ [T'']` (index `w`),
the time steps `T(t'−1)+1, …, Tt'` (indices `Tw, …, Tw + T − 1`) apply, for every gate `G` of
`Q''_{t'}`, the circuit `Q_{G,D_in,D_out,T}` of Definition 7.6 on the qudits of `G` (times `N`),
relabelled by `homeFlag`. The data input of block `v'` sits at `N₀`; its data output sits at
`N₀` or `N₁`, according to `homeFlag` after the last window. -/
noncomputable def SimGadgets.substCircuit [Algebra F F'] (S : SimGadgets F F' V A K)
    (φ : (K → F) ≃ₗ[F] F') (T : ℕ) {V'in V'out : Type} {T'' : ℕ} (inE'' : V'in ↪ N')
    (outE'' : V'out ↪ N') (L : Fin T'' → List (Gate F' N' M')) :
    Circuit F (N' × (V ⊕ (V ⊕ A))) (V'in × V) (V'out × V) (S.SubstPost L) (T * T'') where
  inE := ⟨fun p => (inE'' p.1, Sum.inl p.2), by
    rintro ⟨a, x⟩ ⟨a', x'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    rw [inE''.injective h1, Sum.inl_injective h2]⟩
  outE := ⟨fun p => (outE'' p.1, relHome V A (homeFlag L T'' (outE'' p.1)) (Sum.inl p.2)), by
    rintro ⟨a, x⟩ ⟨a', x'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have := outE''.injective h1
    subst this
    have := Sum.inl_injective ((relHome V A _).injective h2)
    subst this
    rfl⟩
  step t ζ :=
    have hT : 0 < T := Nat.pos_of_ne_zero fun h0 => by
      have := t.isLt
      simp [h0] at this
    let w : Fin T'' := ⟨t.val / T, Nat.div_lt_of_lt_mul t.isLt⟩
    (List.finRange (L w).length).foldr
      (fun i acc => S.gateWin φ T (fun b => homeFlag L w.val b) ⟨t.val % T, Nat.mod_lt _ hT⟩
        ((L w).get i) (fun m => ζ ⟨w, i, m⟩) ∘ₗ acc) LinearMap.id

end Gadgets

section Support

variable {X : Type} [Fintype X] [DecidableEq X]

/-- `supp(F_τ)` for paper time `τ ∈ [T]` (index `τ − 1`); `∅` outside `[T]`. -/
noncomputable def faultAt {T : ℕ} (Fa : Fin T → AdvFTQC.Gadgets.SupOp F X X) (τ : ℕ) : Finset X :=
  if h : 1 ≤ τ ∧ τ ≤ T then AdvFTQC.Gadgets.supSupp (Fa ⟨τ - 1, by omega⟩) else ∅

variable {V A : Type} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
variable {N' M' : Type} [Fintype N'] [DecidableEq N']

open Classical in
/-- Equations (76)-(77) (pp. 100-101) for the gate `g` of `Q''_{t'}` (`t' = w + 1`) and `b ∈ N'`:
* for `g ∉ CF_{Z,*}`, (76): `|supp(F̃_τ) ∩ (N × B)| < λ_run` for every `τ ∈ {T(t'−1)+1, …, Tt'}`,
  where `B` is the set of qudits of `g`;
* for `g ∈ CF_{Z,*}`, (77): `|supp(F̃_τ) ∩ (N × {b})| < λ_run` for every such `τ`. -/
def windowGood {T Tt : ℕ} (Fa : Fin Tt → AdvFTQC.Gadgets.SupOp F (N' × (V ⊕ (V ⊕ A))) (N' × (V ⊕ (V ⊕ A))))
    (lamRun : ℝ) (w : ℕ) (g : Gate F' N' M') (b : N') : Prop :=
  ∀ τ, T * w + 1 ≤ τ → τ ≤ T * w + T →
    (((faultAt Fa τ).filter fun x => if g.isCFZ then x.1 = b else x.1 ∈ g.qudits).card : ℝ) <
      lamRun

/-- **The sets `A_{t'}`** (p. 102), `t' = w + 1`: every `b ∈ N'` such that, for the gate `G_{t',i}` of
`Q''_{t'}` whose qudits contain `b`, Equation (76) fails (`G_{t',i} ∉ CF_{Z,*}`) or Equation (77) fails
for `b` (`G_{t',i} ∈ CF_{Z,*}`). -/
def badBlocks {T Tt T'' : ℕ} (L : Fin T'' → List (Gate F' N' M'))
    (Fa : Fin Tt → AdvFTQC.Gadgets.SupOp F (N' × (V ⊕ (V ⊕ A))) (N' × (V ⊕ (V ⊕ A)))) (lamRun : ℝ)
    (w : Fin T'') : Set N' :=
  {b | ∃ g ∈ L w, b ∈ g.qudits ∧ ¬ windowGood (T := T) Fa lamRun w.val g b}

/-- **The support `supp(F̃') ⊆ Ñ × {0, …, T̃}` of the extended fault `F̃'`** (pp. 100-102), in paper
times (`0` is the pre-step superoperator `F̃'_0`). For each window `t' = w + 1`, with `t₀ = T(t'−1)`,
each gate `g` of `Q''_{t'}` with qudits `B`, and the data positions `N₀`, `N₁` of block `b` relabelled by
`homeFlag` at the start of the window:
* **1(a)** `g ∉ CF_{Z,*}` and (76) holds: the qudits of `supp(F̃_τ) ∩ (N × B)`, for `τ ∈ (t₀, t₀ + T]`.
* **1(b)** `g ∉ CF_{Z,*}` and (76) fails: the swaps on `[n]^u × B` at times `t₀` and `t₀ + T`.
* **2(a)** `g ∈ CF_{Z,*}`, `b ∈ B` and (77) holds: the qudits of `supp(F̃_τ) ∩ (N × {b})`, for
  `τ ∈ (t₀, t₀ + T]`.
* **2(b)** `g ∈ CF_{Z,*}`, `b ∈ B` and (77) fails:
  * `supp(F̃_τ) ∩ (N₀ × {b})` for `τ ∈ (t₀, t₀ + T]`;
  * `supp(F̃_τ) ∩ (N'₁ × {b})` for `τ − t₀ ∈ [T] ∖ ({2, …, T₁ + 1} ⊔ {T − T₂ + 1, …, T})`;
  * the swaps on `N₁ × {b}` at `τ − t₀ ∈ {1, T₁ + 1, T − T₂, T}`.

Here `T₁`, `T₂` are the times of the Item-2 gadgets `Q₁`, `Q₂`. -/
def swapSupport {T Tt T'' : ℕ} (T₁ T₂ : ℕ) (L : Fin T'' → List (Gate F' N' M'))
    (Fa : Fin Tt → AdvFTQC.Gadgets.SupOp F (N' × (V ⊕ (V ⊕ A))) (N' × (V ⊕ (V ⊕ A)))) (lamRun : ℝ) :
    Set ((N' × (V ⊕ (V ⊕ A))) × ℕ) :=
  {p | ∃ w : Fin T'', ∃ g ∈ L w, p.1.1 ∈ g.qudits ∧
    let t₀ := T * w.val
    let τ := p.2
    let hm := homeFlag L w.val p.1.1
    let inWin := t₀ + 1 ≤ τ ∧ τ ≤ t₀ + T
    let inF := p.1 ∈ faultAt Fa τ
    let good := windowGood (T := T) Fa lamRun w.val g p.1.1
    if g.isCFZ then
      (good ∧ inWin ∧ inF) ∨
      (¬ good ∧
        ((inWin ∧ inF ∧ ∃ v, p.1.2 = relHome V A hm (Sum.inl v)) ∨
         (inF ∧ (∃ z, p.1.2 = relHome V A hm (Sum.inr z)) ∧
           (τ = t₀ + 1 ∨ (t₀ + T₁ + 2 ≤ τ ∧ τ ≤ t₀ + (T - T₂)))) ∨
         ((∃ v, p.1.2 = relHome V A hm (Sum.inr (Sum.inl v))) ∧
           (τ = t₀ + 1 ∨ τ = t₀ + T₁ + 1 ∨ τ = t₀ + (T - T₂) ∨ τ = t₀ + T))))
    else
      (good ∧ inWin ∧ inF) ∨
      (¬ good ∧ (τ = t₀ ∨ τ = t₀ + T) ∧ ∃ v, p.1.2 = relHome V A hm (Sum.inl v))}

end Support

section PhiRuns

variable [Algebra F F']

/-- `((ϕ^{-1})^{⊔Y} ∘ O' ∘ ϕ^{⊔X}) ⊗ I_L` for a superoperator `O'` over `F_{q'}`, through the label
equivalences `e`, `e'`, with an external system `L` of `q`-dimensional qudits: Liouville entries
`O'(|e x⟩⟨e x'|)_{e' y, e' y'} · [y, y' = x, x' on L]`. -/
noncomputable def phiTensor {A B X Y : Type} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
    (e : (A → F) ≃ (X → F')) (e' : (B → F) ≃ (Y → F')) (O' : AdvFTQC.Gadgets.SupOp F' X Y) (L : Type) [Fintype L]
    [DecidableEq L] : AdvFTQC.Gadgets.SupOp F (A ⊕ L) (B ⊕ L) :=
  AdvFTQC.Gadgets.ofLiouville fun yy xx =>
    AdvFTQC.Gadgets.liouville O' (e' (yy.1 ∘ Sum.inl), e' (yy.2 ∘ Sum.inl)) (e (xx.1 ∘ Sum.inl), e (xx.2 ∘ Sum.inl)) *
      (if yy.1 ∘ Sum.inr = xx.1 ∘ Sum.inr ∧ yy.2 ∘ Sum.inr = xx.2 ∘ Sum.inr then 1 else 0)

/-- The encoding channel `ρ ↦ Enc ρ Enc†` of a code with empty gauge register, as a superoperator
`F^K → F^V`. -/
noncomputable def encLin {V K : Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
    (D : EncodedCode F' V K Empty) : AdvFTQC.Gadgets.SupOp F' K V :=
  AdvFTQC.Gadgets.ofLiouville fun yy xx =>
    D.isometry yy.1 (Sum.elim xx.1 Empty.elim) * star (D.isometry yy.2 (Sum.elim xx.2 Empty.elim))

/-- `((ϕ^{-1})^{⊔N'} ∘ Q_{≤t}[F, ζ] ∘ ϕ^{⊔N'_in}) ⊗ I_L` for a circuit `Q` over `F_{q'}`, with an external
system `L` of `q`-dimensional qudits. This is the state of `N'` (each `q'`-dimensional qudit written as
`K` qudits of dimension `q` through `ϕ`) after the first `t` time steps (p. 102). -/
noncomputable def phiPartialRun {N' I' O' M' K : Type} {T : ℕ} [Fintype N'] [DecidableEq N']
    [Fintype I'] [DecidableEq I'] [Fintype K] [DecidableEq K] (Q : Circuit F' N' I' O' M' T)
    (Fa : Fin T → AdvFTQC.Gadgets.SupOp F' N' N') (ζ : M' → ℂ) (φ : (K → F) ≃ₗ[F] F') (L : Type) [Fintype L]
    [DecidableEq L] (t : ℕ) (σ : AdvFTQC.Gadgets.Op F ((Σ _ : I', K) ⊕ L)) : AdvFTQC.Gadgets.Op F ((Σ _ : N', K) ⊕ L) :=
  ((List.finRange T).filter fun s => s.val < t).foldl
    (fun X s => phiTensor (phiLabels N' φ) (phiLabels N' φ) (Fa s ∘ₗ Q.step s ζ) L X)
    (embedZero ((Function.Embedding.sigmaMap Q.inE fun _ => Function.Embedding.refl K).sumMap
      (Function.Embedding.refl L)) σ)

end PhiRuns

end AdvFTQC.AlphabetReduction


