-- Prove2me | Definitions.hex_10.hex_bf.Def_AdvFTQC_Main_Simulation
-- name    : AdvFTQC_Main_Simulation
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-09T09:02:03.929186+00:00
-- url     : https://prove2.me/theorems/10bfc921-27a2-5cdf-aa19-eb0d679d19d2
-- title:
--   Proof of Lemma 7.19 — the simulating circuit $\tilde{\mathcal Q}$, the support of the extended fault $\tilde{\mathcal F}'$, and runs through $\phi$
-- statement:
--   The objects that the proof of Lemma 7.19 (pp. 110-115) constructs. Let $F=\mathbb F_r$, $F'=\mathbb F_{q'}$ with $q'=r^\kappa$, $\phi=\phi_{r,q'}$, and let $\mathcal Q'$ be a circuit over $\mathbb F_{q'}$ on qudits $N'$ with time $T'$, given by its layers of gates in $\mathcal G$.
--
--   * $N=[16\kappa^3]\supseteq[\kappa]$ and $T=32\log\kappa+256$; $\tilde N=N'\times N$ and $\tilde T=T\cdot T'$.
--   * **Ingredients.** For each gate $G\in\{H_*,X_*,Z_*,CX_*,CCX_*,\mathrm{Init}_*\}$ over $\mathbb F_{q'}$ on $\bar b$ qudits, a circuit $\bar{\mathcal Q}_G$ over $\mathbb F_r$ (as given by Lemma 7.4) on the allotted qudits $[\bar b]\times N$, with input and output qudits $[\bar b]\times[\kappa]$.
--   * **The circuit $\tilde{\mathcal Q}$.** It has inputs $[n'_{\rm in}]\times[\kappa]$ and outputs $[n'_{\rm out}]\times[\kappa]$. Each gate $G_{B,t}$ of $\mathcal Q'_t$ on qudits $B$ is replaced by a subcircuit $\tilde{\mathcal Q}_{B,t}$ on $N\times B$ in time steps $T(t-1)+1,\dots,Tt$:
--     * steps $T(t-1)+1$ and $Tt$ apply $\mathrm{Init}_Z$ on $(N\setminus[\kappa])\times B$;
--     * if $G_{B,t}\notin CF_*$, steps $T(t-1)+2,\dots$ run $\bar{\mathcal Q}_{G_{B,t}}$ and then idle;
--     * if $G_{B,t}=CF_{\alpha,f}$, step $T(t-1)+1$ applies $CF_{\alpha,F}$ on $[\kappa]\times B$. Here $F=(\phi^{-1})^{\sqcup B}\circ f\circ\phi^{\sqcup B}$ for $\alpha=Z$, and $F=(A\circ\phi^{-1})^{\sqcup B}\circ f\circ(\phi\circ A^{-1})^{\sqcup B}$ for $\alpha=X$, with $z^\top Ax=\mathrm{tr}_{\mathbb F_{q'}/\mathbb F_r}(\phi(x)\phi(z))$.
--   * **Postselections** of $\tilde{\mathcal Q}$ and of $\mathcal Q'$ are identified through $\phi$ and $A$ (Equation (93)).
--   * **The support of the extended fault $\tilde{\mathcal F}'$**, for a fault $\tilde{\mathcal F}$ of $\tilde{\mathcal Q}$, in times $0,\dots,\tilde T$. For window $t$ and gate $G_{t,i}$ on $B$:
--     * if $G_{t,i}\notin CF_*$ and $\tilde{\mathcal F}$ meets $N\times B$ in the window (Equation (94) violated), the swaps of $[\kappa]\times B$ at times $T(t-1)$ and $Tt$;
--     * if $G_{t,i}\in CF_*$, the qudits of $[\kappa]\times B$ that $\tilde{\mathcal F}$ hits in the window, at time $Tt$.
--   * **Runs.** The state after a pre-step superoperator $\tilde F_0$ and the first $t$ time steps of a corrupted circuit, and the run $((\phi^{-1})^{\sqcup N'}\circ\mathcal Q'_{\le t}[\mathcal F',\zeta])\otimes I_\ell$ of $\mathcal Q'$ seen on $\mathbb F_r$-qudits.
--   * **Block bad sets.** The family $2^{[n']}|_{\ge\lambda}$ of $q'$-dimensional qudits, seen on $[n']\times[\kappa]$.
--
--   **Formalization Note**
--   * Qudits on which a layer of $\mathcal Q'$ has no gate get the identity gate $X^0$, so that the gates of every layer partition $N'$ (p. 112: $B_{t,1}\sqcup\dots\sqcup B_{t,m_t}=N'$).
--   * $T$ is the integer $\lfloor32\log_2\kappa\rfloor+256$; it equals the page's value when $\kappa$ is a power of two, as in the proof of Theorem 7.1.
--   * The block index comes first: $\tilde N=N'\times N$ and inputs $[n'_{\rm in}]\times[\kappa]$.
--   * The $\mathcal F_{t,i}$-part of case 2 is recorded through the superset $\bigcup_\tau\mathrm{supp}(\tilde F_\tau)\cap([\kappa]\times B)$ of its support, because a product of Paulis can only lose support. The parts of $\tilde{\mathcal F}'$ acting only on the ancillas $\tilde A$ do not enter $\mathrm{supp}(\tilde{\mathcal F}')$ (Definition 3.29).
--   * The pre-step superoperator $\tilde F'_0$ is the page's "slight departure" (p. 112).
--   * `phiTensor` and `encLin` repeat mission VI's declarations of the same names.
-- source:
--   Breuckmann, Golowich, Vazirani, Fault-Tolerant Quantum Computation with Adversarial Errors, arXiv:2608.16857v2, proof of Lemma 7.19, pp. 110-115; Definition 3.29, p. 30; Lemma 7.4, p. 85

import Mathlib
import Definitions.hex_31.hex_eb.Def_AdvFTQC_Main_FieldExt
import Definitions.hex_6f.hex_a9.Def_AdvFTQC_Main_FaultTolerance
import Definitions.hex_8e.hex_ef.Def_AdvFTQC_ErrorCorrection_LogicalOps

open scoped BigOperators Matrix

namespace AdvFTQC.Main

/-!
# The constructions of the proof of Lemma 7.19: the circuit `Q̃`, `supp(F̃')` and the runs

N. P. Breuckmann, L. Golowich, U. Vazirani, *Fault-Tolerant Quantum Computation with Adversarial
Errors*, arXiv:2608.16857v2, proof of Lemma 7.19 (pp. 110-115).

**Formalization Note.**
* `F = F_r`, `F' = F_{q'}`, `q' = r^κ`, `φ : F_r^κ ≅ F_{q'}` (Definition 7.3). The circuit `Q'` over
  `F_{q'}` on the qudits `N'` is given by its layers of gates (`Q'` uses gate set `G`).
  As on p. 112 ("`B_{t,1} ⊔ ⋯ ⊔ B_{t,m_t} = N'`") every qudit of every layer belongs to a gate:
  qudits on which a layer has no gate get the identity gate `X^0` (`idleFill`), as in mission VI.
* `N = [16κ³]` is `Fin (16κ³)`, `[κ] ⊆ N` its first `κ` elements (`kEmb`), and
  `T = 32 log₂ κ + 256` is `simT κ = ⌊32 log₂ κ⌋ + 256` (an integer; for `κ` a power of two, as in
  the proof of Theorem 7.1, the two agree). `Q̃` acts on `Ñ = N' × N` (the page writes `N × N'`;
  the block index comes first here, as for the codes `C̃`), uses time `T̃ = T·T'`, and has inputs
  `[n'_in] × [κ]` and outputs `[n'_out] × [κ]`. Paper time step `T(t−1) + s` (`s ∈ [T]`) has index
  `T(t−1) + s − 1`.
* **The circuits of Lemma 7.4** are a choice of ingredients `SimCircs`: for each gate `G` of
  `{H*, X*, Z*, CX*, CCX*, Init*}` over `F_{q'}` on `b̄` qudits, a circuit over `F_r` placed on the
  allotted qudits `N × B ≅ [b̄] × N` with input and output qudits `[b̄] × [κ]`. (Lemma 7.4 gives a
  circuit on at most `16κ³ ≤ |N × B|` qudits; any such circuit can be placed there.) Its properties
  (gate set, time `≤ T − 2`, Equation (52)) are hypotheses of the statements that use it.
* **`Q̃`** (p. 110-111). In window `t` (paper steps `T(t−1)+1, …, Tt`), for every gate `G_{B,t}` of
  `Q'_t` on the qudits `B`:
  * steps `T(t−1)+1` and `Tt` apply `Init_Z` on `(N ∖ [κ]) × B`;
  * if `G_{B,t} ∈ {H*, X*, Z*, CX*, CCX*, Init*}`, steps `T(t−1)+2, …` run the circuit `Q̄_{G_{B,t}}`
    on `N × B`, then idle until `Tt`;
  * if `G_{B,t} = CF_{α,f}`, step `T(t−1)+1` applies `CF_{α,F}` on `[κ] × B` with
    `F = (ϕ^{-1})^{⊔B} ∘ f ∘ ϕ^{⊔B}` (`α = Z`) or `F = (A ∘ ϕ^{-1})^{⊔B} ∘ f ∘ (ϕ ∘ A^{-1})^{⊔B}`
    (`α = X`), where `z^⊤ A x = tr_{F_{q'}/F_r}(ϕ(x)ϕ(z))` (`traceMat`), and then idles. `f` is the
    gate's function `F_{q'}^{m₁} → F_{q'}^{m₂}` padded as in Definition 3.13 (`cfWord`).
* **Postselections.** The page identifies the postselections of `Q̃` and of `Q'` through `ϕ` and `A`
  (p. 111): a postselection of `Q̃` is a vector `ζ̃ ∈ C^{M'}` indexed by the postselection coordinates
  of `Q'`, and the `CF_{α,F}` gate replacing a `CF_{α,f}` gate with block `b` is postselected by
  `ζ̃ ∘ b ∘ ϕ^{⊔B}` (`α = Z`) or `ζ̃ ∘ b ∘ (ϕ ∘ A^{-1})^{⊔B}` (`α = X`), Equation (93).
* **`supp(F̃')`** (pp. 112-113), in paper times `0, …, T̃` (`0` is the pre-step superoperator `F̃'_0`):
  for window `t`, with `t₀ = T(t−1)`, and each gate `G_{t,i}` on `B`:
  * case 1(a) (no fault of `F̃` on `N × B` in the window): nothing;
  * case 1(b): the swaps of `[κ] × B` with `Ã` at times `t₀` and `t₀ + T`;
  * case 2 (`G_{t,i} ∈ CF*`): the Pauli `β_{t,i} F_{t,i}` on `[κ] × B` at time `t₀ + T`, where
    `F_{t,i}` is the product of the restrictions of `F̃_{t₀+1}, …, F̃_{t₀+T}` to `[κ] × B`. Its support
    is recorded through the superset `∪_τ supp(F̃_τ) ∩ ([κ] × B)` (the product of Paulis can only
    cancel).
  The parts of `F̃'` acting only on `Ã` do not enter `supp(F̃') = ⊔_t (supp(F̃'_t) ∩ Ñ)`
  (Definition 3.29).
* `Q.partialRunPre F₀ F ζ L t σ` is the state of `N ⊔ L` after a pre-step superoperator `F₀` (the
  page's `F̃'_0`, "applied before the first timestep") and the first `t` time steps of
  `Q[F, ζ] ⊗ I_L`; `Q.corruptedRunPre` traces out `N ∖ N_out` after all `T` steps.
* `blockBad V κ λ` is `2^{V}|_{≥λ}` for `q'`-dimensional qudits `V` written as blocks of `κ`
  `r`-dimensional qudits; an `E'_in ⊔ [ℓ]`-deviation over `F_{q'}` (Claim 7.21) is written over `F_r`
  through `ϕ` as a `blockBad ⊔ [ℓ]`-deviation, because its external system `[ℓ]` consists of
  `r`-dimensional qudits.
* `phiPartialRun Q' F' ζ φ L t σ` is `((ϕ^{-1})^{⊔N'} ∘ Q'_{≤t}[F', ζ] ∘ ϕ^{⊔N'_in}) ⊗ I_L(σ)`: the run of
  `Q'` over `F_{q'}`, each `q'`-dimensional qudit written as `κ` qudits over `F_r` through `ϕ`, with an
  external system `L` of `r`-dimensional qudits.
-/

section Basic

/-- `κ ≤ 16κ³`, so that `[κ] ⊆ [16κ³]`. -/
theorem kappa_le_sixteen_cube (κ : ℕ) : κ ≤ 16 * κ ^ 3 := by
  rcases Nat.eq_zero_or_pos κ with h | h
  · simp [h]
  · have h1 : 1 ≤ κ ^ 2 := Nat.one_le_pow _ _ h
    calc κ = κ * 1 := (mul_one κ).symm
      _ ≤ κ * (16 * κ ^ 2) := Nat.mul_le_mul_left _ (by omega)
      _ = 16 * κ ^ 3 := by ring

/-- `[κ] ⊆ N = [16κ³]`. -/
def kEmb (κ : ℕ) : Fin κ ↪ Fin (16 * κ ^ 3) := Fin.castLEEmb (kappa_le_sixteen_cube κ)

/-- `N ∖ [κ] = {κ, …, 16κ³ − 1}`, as `Fin (16κ³ − κ) ↪ Fin (16κ³)`, `j ↦ κ + j`. -/
def ancOffset (κ : ℕ) : Fin (16 * κ ^ 3 - κ) ↪ Fin (16 * κ ^ 3) where
  toFun j := ⟨κ + j.val, by have := j.isLt; have := kappa_le_sixteen_cube κ; omega⟩
  inj' a b h := by
    apply Fin.ext
    have := congrArg Fin.val h
    simp only at this
    omega

/-- The time `T = 32 log₂ κ + 256` of the proof of Lemma 7.19, as the integer
`⌊32 log₂ κ⌋ + 256`. -/
noncomputable def simT (κ : ℕ) : ℕ := ⌊32 * Real.logb 2 κ⌋₊ + 256

theorem simT_pos (κ : ℕ) : 0 < simT κ := by
  unfold simT
  omega

/-- The single qudit `v` as an embedding of `Fin 1`. -/
def finOneEmb {N' : Type} (v : N') : Fin 1 ↪ N' :=
  ⟨fun _ => v, fun a b _ => Subsingleton.elim a b⟩

end Basic

section Layers

variable {F' : Type} [Field F'] [Fintype F'] [DecidableEq F'] {N' M' : Type} [Fintype N']
  [DecidableEq N']

/-- The gate is a classical function gate `CF_{α,*}` (`α ∈ {X, Z}`). -/
def Gate.isCF : Gate F' N' M' → Bool
  | Gate.cf _ _ _ _ _ _ => true
  | _ => false

open Classical in
/-- The gates of a layer together with an identity gate `X^0` on every qudit no gate acts on (so
that the gates of the layer partition `N'`, as on p. 112). -/
noncomputable def idleFill (gs : List (Gate F' N' M')) : List (Gate F' N' M') :=
  gs ++ (Finset.univ.filter fun v => ∀ g ∈ gs, v ∉ g.qudits).toList.map (Gate.pauliX 0)

/-- A gate of `{H*, X*, Z*, CX*, CCX*, Init*}` of `Q'` as a gate of Lemma 7.4 together with the
qudits `Fin b̄ ↪ N'` it acts on; `none` for a classical function gate. -/
def Gate.toSim : Gate F' N' M' → Option (Σ G : SimGate F', Fin G.arity ↪ N')
  | Gate.had d v => some ⟨SimGate.had d, finOneEmb v⟩
  | Gate.pauliX a v => some ⟨SimGate.pauliX a, finOneEmb v⟩
  | Gate.pauliZ a v => some ⟨SimGate.pauliZ a, finOneEmb v⟩
  | Gate.cx a e => some ⟨SimGate.cx a, e⟩
  | Gate.ccx a e => some ⟨SimGate.ccx a, e⟩
  | Gate.init α v => some ⟨SimGate.init α, finOneEmb v⟩
  | Gate.cf _ _ _ _ _ _ => none

end Layers

section Ingredients

variable (F F' : Type) [Field F] [Fintype F] [DecidableEq F] [Field F'] [Fintype F'] [DecidableEq F']

/-- **The circuits `Q̄_G` of Lemma 7.4 used in the proof of Lemma 7.19**: for every gate `G` of
`{H*, X*, Z*, CX*, CCX*, Init*}` over `F_{q'}` on `b̄` qudits, a circuit over `F_r` on the allotted
qudits `[b̄] × N`, `N = [16κ³]`, with input and output qudits `[b̄] × [κ]`. -/
structure SimCircs (κ : ℕ) where
  /-- Postselection coordinates of `Q̄_G` (it uses no `CF*` gate). -/
  M : SimGate F' → Type
  /-- Time of `Q̄_G`. -/
  T : SimGate F' → ℕ
  /-- The circuit `Q̄_G`. -/
  Q : ∀ G : SimGate F', Circuit F (Fin G.arity × Fin (16 * κ ^ 3)) (Fin G.arity × Fin κ)
    (Fin G.arity × Fin κ) (M G) (T G)

end Ingredients

section Placement

variable {F F' : Type} [Field F] [Fintype F] [DecidableEq F] [Field F'] [Fintype F']
  [DecidableEq F'] [Algebra F F']
variable {κ : ℕ} {N' M' : Type} [Fintype N'] [DecidableEq N']

/-- `N × B ⊆ Ñ = N' × N` for the qudits `e : Fin b ↪ N'` of a gate. -/
def blockEmb (κ : ℕ) {b : ℕ} (e : Fin b ↪ N') : (Fin b × Fin (16 * κ ^ 3)) ↪ N' × Fin (16 * κ ^ 3) :=
  e.prodMap (Function.Embedding.refl _)

/-- `[κ] × B ⊆ Ñ` for the qudits `e : Fin b ↪ N'` of a gate. -/
def dataBlockEmb (κ : ℕ) {b : ℕ} (e : Fin b ↪ N') : (Fin b × Fin κ) ↪ N' × Fin (16 * κ ^ 3) :=
  e.prodMap (kEmb κ)

/-- `[κ] × N' ⊆ Ñ`: the data qudits. -/
def dataEmb (κ : ℕ) (N' : Type) : (N' × Fin κ) ↪ N' × Fin (16 * κ ^ 3) :=
  (Function.Embedding.refl N').prodMap (kEmb κ)

/-- `(N ∖ [κ]) × N' ⊆ Ñ`: the ancilla qudits. -/
def ancEmb (κ : ℕ) (N' : Type) : (N' × Fin (16 * κ ^ 3 - κ)) ↪ N' × Fin (16 * κ ^ 3) :=
  (Function.Embedding.refl N').prodMap (ancOffset κ)

/-- The matrix `A ∈ F_r^{κ×κ}` with `z^⊤ A x = tr_{F_{q'}/F_r}(ϕ(x)ϕ(z))` (p. 111):
`A_{ij} = tr(ϕ(e_j)ϕ(e_i))`. -/
noncomputable def traceMat (φ : (Fin κ → F) ≃ₗ[F] F') : Matrix (Fin κ) (Fin κ) F :=
  Matrix.of fun i j => Algebra.trace F F' (φ (Pi.single j 1) * φ (Pi.single i 1))

/-- `(ϕ ∘ A^{-1})^{⊔X}` on labels: `x ↦ (v ↦ φ(A^{-1} x(v, ·)))`. -/
noncomputable def phiAinv (X : Type) (φ : (Fin κ → F) ≃ₗ[F] F') (x : (X × Fin κ) → F) : X → F' :=
  fun v => φ ((traceMat φ)⁻¹ *ᵥ fun j => x (v, j))

/-- `(A ∘ ϕ^{-1})^{⊔X}` on labels: `y ↦ ((v, j) ↦ (A φ^{-1}(y(v)))_j)`. -/
noncomputable def aPhiInv (X : Type) (φ : (Fin κ → F) ≃ₗ[F] F') (y : X → F') : (X × Fin κ) → F :=
  fun p => (traceMat φ *ᵥ φ.symm (y p.1)) p.2

/-- The `F_r` classical function gate `CF^{ζ̃}_{α,F}` on `[κ] × B` (`B ≅ Fin m`) replacing the gate
`CF_{α,f}` of `Q'` with postselection vector `ζ'` of that gate (p. 111, Equation (93)):
* `α = Z` (`false`): `F = (ϕ^{-1})^{⊔B} ∘ f ∘ ϕ^{⊔B}`, `ζ̃ = ζ' ∘ ϕ^{⊔B}`;
* `α = X` (`true`): `F = (A ∘ ϕ^{-1})^{⊔B} ∘ f ∘ (ϕ ∘ A^{-1})^{⊔B}`, `ζ̃ = ζ' ∘ (ϕ ∘ A^{-1})^{⊔B}`. -/
noncomputable def cfSim (φ : (Fin κ → F) ≃ₗ[F] F') {m : ℕ} (α : Bool) (f : (Fin m → F') → (Fin m → F'))
    (ζ' : (Fin m → F') → ℂ) : AdvFTQC.Gadgets.SupOp F (Fin m × Fin κ) (Fin m × Fin κ) :=
  if α then
    AdvFTQC.ErrorCorrection.cfXOn (fun x => aPhiInv (Fin m) φ (f (phiAinv (Fin m) φ x))) (fun x => ζ' (phiAinv (Fin m) φ x))
  else
    AdvFTQC.ErrorCorrection.cfZOn (fun x => (phiLabelsProd (Fin m) φ).symm (f (phiLabelsProd (Fin m) φ x)))
      (fun x => ζ' (phiLabelsProd (Fin m) φ x))

/-- Step `o ∈ {0, …, T − 1}` (paper step `T(t−1) + o + 1`) of the subcircuit `Q̃_{B,t}` replacing the
gate `g` of `Q'_t`, without the `Init_Z` on the ancillas `(N ∖ [κ]) × B`:
* `g ∈ {H*, X*, Z*, CX*, CCX*, Init*}`: step `o − 1` of `Q̄_g` on `N × B` for `1 ≤ o ≤ T_g`, the
  identity otherwise;
* `g = CF_{α,f}`: `CF^{ζ̃}_{α,F}` on `[κ] × B` at `o = 0`, the identity otherwise. -/
noncomputable def SimCircs.gateStep (S : SimCircs F F' κ) (φ : (Fin κ → F) ≃ₗ[F] F') (o : ℕ)
    (ζ : M' → ℂ) : Gate F' N' M' → AdvFTQC.Gadgets.SupOp F (N' × Fin (16 * κ ^ 3)) (N' × Fin (16 * κ ^ 3))
  | Gate.cf α _ _ f e b =>
      if o = 0 then placeSup (dataBlockEmb κ e) (cfSim φ α (AdvFTQC.Gadgets.cfWord f) (ζ ∘ b)) else LinearMap.id
  | g =>
      match g.toSim with
      | some ⟨G, e⟩ =>
          if h : 1 ≤ o ∧ o - 1 < S.T G then
            placeSup (blockEmb κ e) ((S.Q G).step ⟨o - 1, h.2⟩ fun _ => 1)
          else LinearMap.id
      | none => LinearMap.id

/-- **The circuit `Q̃`** of the proof of Lemma 7.19 (pp. 110-111), from the layers `layers` of `Q'`
(with its input and output qudits `inE`, `outE`) and the circuits of Lemma 7.4: qudits
`Ñ = N' × N`, time `T̃ = T·T'`, inputs `[n'_in] × [κ]`, outputs `[n'_out] × [κ]`, postselection
coordinates those of `Q'`. Step index `s` lies in window `w = ⌊s/T⌋` (paper window `t = w + 1`)
at offset `o = s mod T`; it applies `Init_Z` on `(N ∖ [κ]) × N'` if `o ∈ {0, T − 1}` and the
step `o` of every subcircuit `Q̃_{B,t}` of the gates of `Q'_t` (`idleFill`). -/
noncomputable def SimCircs.simCircuit (S : SimCircs F F' κ) (φ : (Fin κ → F) ≃ₗ[F] F') {V'in V'out : Type}
    {T' : ℕ} (inE : V'in ↪ N') (outE : V'out ↪ N') (layers : Fin T' → List (Gate F' N' M')) :
    Circuit F (N' × Fin (16 * κ ^ 3)) (V'in × Fin κ) (V'out × Fin κ) M' (simT κ * T') where
  inE := inE.prodMap (kEmb κ)
  outE := outE.prodMap (kEmb κ)
  step s ζ :=
    let w : Fin T' := ⟨s.val / simT κ, Nat.div_lt_of_lt_mul s.isLt⟩
    let o := s.val % simT κ
    (if o = 0 ∨ o = simT κ - 1 then placeSup (ancEmb κ N') (AdvFTQC.Gadgets.initZ _) else LinearMap.id) ∘ₗ
      (idleFill (layers w)).foldr (fun g acc => S.gateStep φ o ζ g ∘ₗ acc) LinearMap.id

end Placement

section Support

variable {F F' : Type} [Field F] [Fintype F] [DecidableEq F] [Field F'] [Fintype F']
  [DecidableEq F']
variable {X : Type} [Fintype X] [DecidableEq X]

/-- `supp(F_τ)` for paper time `τ ∈ [T]` (index `τ − 1`); `∅` outside `[T]`. -/
noncomputable def faultAt {T : ℕ} (Fa : Fin T → AdvFTQC.Gadgets.SupOp F X X) (τ : ℕ) : Finset X :=
  if h : 1 ≤ τ ∧ τ ≤ T then AdvFTQC.Gadgets.supSupp (Fa ⟨τ - 1, by omega⟩) else ∅

variable {κ : ℕ} {N' M' : Type} [Fintype N'] [DecidableEq N']

/-- Some `F̃_τ`, `τ ∈ {T w + 1, …, T w + T}`, has support meeting `N × B` for the qudits `B` of `g`
(Equation (94) is violated). -/
def windowHit {Tt : ℕ} (T : ℕ) (Ft : Fin Tt → AdvFTQC.Gadgets.SupOp F (N' × Fin (16 * κ ^ 3)) (N' × Fin (16 * κ ^ 3)))
    (w : ℕ) (g : Gate F' N' M') : Prop :=
  ∃ τ, T * w + 1 ≤ τ ∧ τ ≤ T * w + T ∧ ∃ x ∈ faultAt Ft τ, x.1 ∈ g.qudits

/-- **The support `supp(F̃') ⊆ Ñ × {0, …, T̃}` of the extended fault `F̃'`** (pp. 112-113), in paper
times, for the layers `layers` of `Q'` and the fault `F̃` of `Q̃`. For the window `t = w + 1`
(`t₀ = T w`) and a gate `g` of `Q'_t` (`idleFill`) on the qudits `B`, a point `((b, j), τ)` with
`b ∈ B`, `j ∈ [κ]` belongs to it if
* `g ∉ CF*` and some `F̃_{τ'}`, `τ' ∈ (t₀, t₀ + T]`, meets `N × B` (case 1(b)), and `τ ∈ {t₀, t₀ + T}`;
* `g ∈ CF*` (case 2), `τ = t₀ + T`, and `(b, j) ∈ supp(F̃_{τ'})` for some `τ' ∈ (t₀, t₀ + T]`. -/
def extSupp {T' Tt : ℕ} (T : ℕ) (layers : Fin T' → List (Gate F' N' M'))
    (Ft : Fin Tt → AdvFTQC.Gadgets.SupOp F (N' × Fin (16 * κ ^ 3)) (N' × Fin (16 * κ ^ 3))) :
    Set ((N' × Fin (16 * κ ^ 3)) × ℕ) :=
  {p | ∃ w : Fin T', ∃ g ∈ idleFill (layers w), p.1.1 ∈ g.qudits ∧
    (∃ j : Fin κ, p.1.2 = kEmb κ j) ∧
    if g.isCF then
      p.2 = T * w.val + T ∧
        ∃ τ, T * w.val + 1 ≤ τ ∧ τ ≤ T * w.val + T ∧ p.1 ∈ faultAt Ft τ
    else
      windowHit T Ft w.val g ∧ (p.2 = T * w.val ∨ p.2 = T * w.val + T)}

end Support

section Runs

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
variable {N I O M : Type} {T : ℕ} [Fintype N] [DecidableEq N] [Fintype I] [DecidableEq I]
  [Fintype O] [DecidableEq O]

/-- The state of the qudits `N` (and the external system `L`) after a pre-step superoperator `F₀`
and the first `t` time steps of `Q[F, ζ] ⊗ I_L` on input `σ` (p. 112-113):
`F_t ∘ Q_t[ζ] ∘ ⋯ ∘ F_1 ∘ Q_1[ζ] ∘ F₀ (σ ⊗ |0⟩⟨0|_{N ∖ N_in})`. -/
noncomputable def Circuit.partialRunPre (Q : Circuit F N I O M T) (F₀ : AdvFTQC.Gadgets.SupOp F N N)
    (Fa : Fin T → AdvFTQC.Gadgets.SupOp F N N) (ζ : M → ℂ) (L : Type) [Fintype L] [DecidableEq L] (t : ℕ)
    (σ : AdvFTQC.Gadgets.Op F (I ⊕ L)) : AdvFTQC.Gadgets.Op F (N ⊕ L) :=
  ((List.finRange T).filter fun s => s.val < t).foldl
    (fun X s => AdvFTQC.Gadgets.tensorId (Fa s) L (AdvFTQC.Gadgets.tensorId (Q.step s ζ) L X))
    (AdvFTQC.Gadgets.tensorId F₀ L (embedZero (Q.inE.sumMap (Function.Embedding.refl L)) σ))

/-- `Q[F, ζ] ⊗ I_L(σ)` for a fault `F = (F₀, F_1, …, F_T)` with a pre-step superoperator `F₀`: the
full run `partialRunPre … T σ`, traced out onto the output qudits `N_out` (and `L`). -/
noncomputable def Circuit.corruptedRunPre (Q : Circuit F N I O M T) (F₀ : AdvFTQC.Gadgets.SupOp F N N)
    (Fa : Fin T → AdvFTQC.Gadgets.SupOp F N N) (ζ : M → ℂ) (L : Type) [Fintype L] [DecidableEq L]
    (σ : AdvFTQC.Gadgets.Op F (I ⊕ L)) : AdvFTQC.Gadgets.Op F (O ⊕ L) :=
  ptraceTo (Q.outE.sumMap (Function.Embedding.refl L)) (Q.partialRunPre F₀ Fa ζ L T σ)

end Runs

section PhiRuns

variable {F F' : Type} [Field F] [Fintype F] [DecidableEq F] [Field F'] [Fintype F']
  [DecidableEq F'] [Algebra F F']

/-- `((ϕ^{-1})^{⊔Y} ∘ O' ∘ ϕ^{⊔X}) ⊗ I_L` for a superoperator `O'` over `F_{q'}`, through the label
equivalences `e`, `e'`, with an external system `L` of `F_r`-qudits: Liouville entries
`O'(|e x⟩⟨e x'|)_{e' y, e' y'} · [y, y' = x, x' on L]` (as in mission VI). -/
noncomputable def phiTensor {A B X Y : Type} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
    (e : (A → F) ≃ (X → F')) (e' : (B → F) ≃ (Y → F')) (O' : AdvFTQC.Gadgets.SupOp F' X Y) (L : Type) [Fintype L]
    [DecidableEq L] : AdvFTQC.Gadgets.SupOp F (A ⊕ L) (B ⊕ L) :=
  AdvFTQC.Gadgets.ofLiouville fun yy xx =>
    AdvFTQC.Gadgets.liouville O' (e' (yy.1 ∘ Sum.inl), e' (yy.2 ∘ Sum.inl)) (e (xx.1 ∘ Sum.inl), e (xx.2 ∘ Sum.inl)) *
      (if yy.1 ∘ Sum.inr = xx.1 ∘ Sum.inr ∧ yy.2 ∘ Sum.inr = xx.2 ∘ Sum.inr then 1 else 0)

/-- The encoding channel `ρ ↦ Enc ρ Enc†` of a code with empty gauge register, as a superoperator
`F^K → F^V` (as in mission VI). -/
noncomputable def encLin {V K : Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
    (D : EncodedCode F' V K Empty) : AdvFTQC.Gadgets.SupOp F' K V :=
  AdvFTQC.Gadgets.ofLiouville fun yy xx =>
    D.isometry yy.1 (Sum.elim xx.1 Empty.elim) * star (D.isometry yy.2 (Sum.elim xx.2 Empty.elim))

/-- The bad sets `2^{V}|_{≥λ}` of `q'`-dimensional qudits `V`, seen on the `r`-dimensional qudits
`V × [κ]` through `ϕ` (each `v ∈ V` is the block `{v} × [κ]`): the sets of `r`-dimensional qudits that
meet at least `λ` blocks. A Pauli superoperator over `F_r` on `V × [κ]` avoids them exactly when its
`ϕ`-conjugate, a Pauli superoperator over `F_{q'}` on `V`, avoids `2^{V}|_{≥λ}`. -/
def blockBad (V : Type) [DecidableEq V] (κ : ℕ) (lam : ℝ) : Set (Finset (V × Fin κ)) :=
  {e | lam ≤ ((e.image Prod.fst).card : ℝ)}

/-- `((ϕ^{-1})^{⊔N'} ∘ Q'_{≤t}[F', ζ] ∘ ϕ^{⊔N'_in}) ⊗ I_L(σ)` for a circuit `Q'` over `F_{q'}`, with an
external system `L` of `F_r`-qudits: the state of `N'` (each `q'`-dimensional qudit written as `κ`
qudits of dimension `r` through `ϕ`) after the first `t` time steps (Equation (97)). -/
noncomputable def phiPartialRun {κ : ℕ} {N' I' O' M' : Type} {T : ℕ} [Fintype N'] [DecidableEq N']
    [Fintype I'] [DecidableEq I'] (Q : Circuit F' N' I' O' M' T) (Fa : Fin T → AdvFTQC.Gadgets.SupOp F' N' N')
    (ζ : M' → ℂ) (φ : (Fin κ → F) ≃ₗ[F] F') (L : Type) [Fintype L] [DecidableEq L] (t : ℕ)
    (σ : AdvFTQC.Gadgets.Op F ((I' × Fin κ) ⊕ L)) : AdvFTQC.Gadgets.Op F ((N' × Fin κ) ⊕ L) :=
  ((List.finRange T).filter fun s => s.val < t).foldl
    (fun X s => phiTensor (phiLabelsProd N' φ) (phiLabelsProd N' φ) (Fa s ∘ₗ Q.step s ζ) L X)
    (embedZero ((Q.inE.prodMap (Function.Embedding.refl (Fin κ))).sumMap
      (Function.Embedding.refl L)) σ)

end PhiRuns

end AdvFTQC.Main


