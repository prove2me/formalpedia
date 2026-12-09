-- Prove2me | Definitions.hex_ca.hex_26.Def_AdvFTQC_ErrorCorrection_ErrCorr
-- name    : AdvFTQC_ErrorCorrection_ErrCorr
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-09T08:13:45.510486+00:00
-- url     : https://prove2.me/theorems/ca265964-ed01-5bc0-a835-27a258839596
-- title:
--   The syndrome-extraction and error-correction circuits $\mathrm{ErrCorr}(\cdot;\alpha,(H_i)_i,\mathrm{Dec})$ (Algorithms 1 and 2) and the decoder $\mathrm{Dec}_\alpha$
-- statement:
--   Let $u,n\in\mathbb N$, $N=[n]^u$ (data qudits), $H_i\in\mathbb F_q^{m_i\times n}$, $H$ the product-code parity-check matrix and $S=\bigsqcup_iS_i$ its rows (syndrome qudits), and $\mathrm{Dec}:\mathbb F_q^S\to\mathbb F_q^N$.
--
--   * **Decoder** (proof of Lemma 5.2, p. 38): $\mathrm{Dec}_\alpha(s)$ first takes an $s'\in\mathrm{im}(H_\alpha)$ closest to $s$ in Hamming distance, then a $c$ with $H_\alpha c=s'$ closest to $C^\perp_{\alpha'}$ ($\alpha'$ the opposite basis). `IsSyndromeDecoder H G dec` states both minimality properties for $G=C^\perp_{\alpha'}$; ties are broken arbitrarily.
--   * **$\mathrm{ErrCorr}(\sigma;\alpha,(H_i)_i,\mathrm{Dec})$** (Algorithms 1 and 2, pp. 39-40) acts on $N\sqcup A$ with $A$ a block of $\max\{|S|,|N|\}$ ancilla qudits, input and output qudits $N$, and $T=3+\sum_in\,m_i$ time steps:
--     1. initialize every ancilla qudit to $|0\rangle$ ($\alpha=Z$) or $|+\rangle$ ($\alpha=X$);
--     2. for each $(i,j_i,j'_i)\in[u]\times[n]\times[m_i]$ in lexicographic order, one time step applying, for all $j_{-i}$ in parallel, $CX^{H^i_{j'_i,j_i}}$ from data qudit $(j_i,j_{-i})$ to syndrome qudit $(j'_i,j_{-i})\in S_i$ ($\alpha=Z$), or $CX^{-H^i_{j'_i,j_i}}$ from that syndrome qudit to that data qudit ($\alpha=X$);
--     3. one time step applying $CF_{\alpha,\mathrm{Dec}}$ to the syndrome register together with the $|N|-|S|$ extra ancillas (if $|N|>|S|$), writing $\mathrm{Dec}(s)$ into the first $|N|$ ancillas ($\sigma_2$);
--     4. one time step applying, for every $j\in N$, $CX^{+1}$ from data qudit $j$ to the $j$-th qudit of $\sigma_2$ ($\alpha=X$), or $CX^{-1}$ from the $j$-th qudit of $\sigma_2$ to data qudit $j$ ($\alpha=Z$).
--     The output is the data register.
--
--   **Formalization Note** The syndrome qudits are the first $|S|$ qudits of the ancilla block and $\sigma_2$ its first $|N|$ qudits (identifications by `Fintype.equivFin`). Definition 3.18 requires every non-input qudit to be initialized in step 1, so the extra $|N|-|S|$ ancillas of Line 3 of Algorithm 2 are initialized there too. The only $CF$ gate has the whole postselection space $\mathbb F_q^{\max\{|S|,|N|\}}$ as its block. `α = true` denotes $X$. Each step is a list of gates in the sense of `GateSet`, so the circuit uses gate set $\{CX_*,\mathrm{Init}_*,CF_*\}$, space $|N|+\max\{|N|,|S|\}$ and time $3+\sum_in\,m_i$.
-- source:
--   Breuckmann, Golowich, Vazirani, Fault-Tolerant Quantum Computation with Adversarial Errors, arXiv:2608.16857v2, proof of Lemma 5.2, pp. 38-40 (Algorithms 1 and 2)

import Mathlib
import Definitions.hex_11.hex_ec.Def_AdvFTQC_ErrorCorrection_GateSet
import Definitions.hex_9a.hex_be.Def_AdvFTQC_ErrorCorrection_Filling

open scoped BigOperators Matrix

namespace AdvFTQC.ErrorCorrection

/-!
# The syndrome-extraction and error-correction circuits (Algorithms 1 and 2) and the decoder

N. P. Breuckmann, L. Golowich, U. Vazirani, *Fault-Tolerant Quantum Computation with Adversarial
Errors*, arXiv:2608.16857v2: proof of Lemma 5.2 (pp. 38-40), Algorithm 1 (`SyndExt`, p. 39),
Algorithm 2 (`ErrCorr`, p. 40) and the decoder `Dec_α` (p. 38).

**Formalization Note.**
* All factor codes have length `n` (Lemma 5.2: `n_i = n`). Data qudits `N = [n]^u` are
  `Fin u → Fin n`; the parity-check matrices are `H_i ∈ F^{m_i × n}` (`Fin (m i)` rows), and the
  syndrome qudits `S = ⊔_i S_i` are `Σ i, AdvFTQC.Codes.ProductCheckRow …` (Definition 3.2).
* The ancilla qudits of `ErrCorr` are one block `A = Fin (max{|S|, |N|})`: the syndrome qudits
  `S` are its first `|S|` qudits and the `|N| − |S|` extra qudits of Line 3 of Algorithm 2 (if
  `|N| > |S|`) the rest; `σ₂` (the output of the `CF` gate) is its first `|N|` qudits. The
  identifications `S ≅ [|S|]`, `N ≅ [|N|]` are `Fintype.equivFin`. The circuit acts on `N ⊔ A`,
  with input and output qudits `N` (`Sum.inl`); it uses space `|N| + max{|N|, |S|}`.
* Time steps (`T = 3 + Σ_i n m_i`): step 1 (index `0`) initializes every ancilla qudit to
  `|0⟩` (`α = Z`) or `|+⟩` (`α = X`) (Line 2 of Algorithm 1; Definition 3.18 requires every
  non-input qudit to be initialized in step 1, so the extra qudits of Line 3 are initialized there
  as well); steps `2, …, 1 + Σ_i n m_i` are the outer iterations `(i, j_i, j'_i)` of Line 3 of
  Algorithm 1 in lexicographic order, each applying the parallel `CX` gates of Line 4 for all
  `j_{-i}`; step `2 + Σ_i n m_i` applies `CF_{α, Dec}` (Line 3 of Algorithm 2) to the ancilla block,
  with its single postselection block; the last step applies the correction `CX` gates of Line 4 of
  Algorithm 2.
* `α = true` is the basis `X`, `α = false` is `Z`. `CX` gates are written control first: Line 6 of
  Algorithm 1 is `CX^{−H^i_{j'_i, j_i}}` with control the ancilla `(j'_i, j_{-i})` and target the
  data qudit `(j_i, j_{-i})`; Line 8 is `CX^{H^i_{j'_i, j_i}}` with control the data qudit and target
  the ancilla; Line 6 of Algorithm 2 is `CX^{+1}` with control the data qudit `j` and target the
  `j`-th qudit of `σ₂`, Line 8 is `CX^{−1}` with control the `j`-th qudit of `σ₂` and target the
  data qudit `j`.
* The decoder: `Dec_α(s)` first takes a closest `s' ∈ im(H_α)` to `s`, then a `c` with `H_α c = s'`
  closest to `C^⊥_{α'}`. The paper does not fix how ties are broken; `IsSyndromeDecoder` accepts
  every such choice, and the statements about the circuit hold for every one of them.
-/

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

section Registers

/-- The data qudits `N = [n]^u`. -/
abbrev DataQ (u n : ℕ) : Type := Fin u → Fin n

/-- The syndrome qudits `S = ⊔_{i ∈ [u]} S_i` for parity-check matrices with `m_i` rows
(Definition 3.2, Algorithm 1). -/
abbrev SyndQ (u n : ℕ) (m : Fin u → ℕ) : Type :=
  Σ i : Fin u, AdvFTQC.Codes.ProductCheckRow (fun i => Fin (m i)) (fun _ : Fin u => Fin n) i

/-- The ancilla block `Fin (max{|S|, |N|})` of `ErrCorr`. -/
abbrev AncQ (u n : ℕ) (m : Fin u → ℕ) : Type :=
  Fin (max (Fintype.card (SyndQ u n m)) (Fintype.card (DataQ u n)))

/-- All qudits `N ⊔ A` of `ErrCorr`. -/
abbrev ECQ (u n : ℕ) (m : Fin u → ℕ) : Type := DataQ u n ⊕ AncQ u n m

variable {u n : ℕ} {m : Fin u → ℕ}

/-- The syndrome qudit `s ∈ S` inside the ancilla block (its first `|S|` qudits). -/
noncomputable def syndAnc : SyndQ u n m ↪ AncQ u n m :=
  (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (le_max_left _ _))

/-- The qudit `j` of `σ₂` (the output register of the `CF` gate) inside the ancilla block (its
first `|N|` qudits). -/
noncomputable def dataAnc : DataQ u n ↪ AncQ u n m :=
  (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (le_max_right _ _))

/-- The data qudit `(j_i, j_{-i}) ∈ [n]^u`. -/
def insertCoord (i : Fin u) (j : Fin n) (jm : ∀ _ : {k // k ≠ i}, Fin n) : DataQ u n :=
  fun k => if h : k = i then j else jm ⟨k, h⟩

/-- Two distinct qudits `a, b` as the ordered qudit pair `(a, b)` of a two-qudit gate. -/
def pairEmb {X : Type} (a b : X) (h : a ≠ b) : Fin 2 ↪ X :=
  ⟨![a, b], by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all [eq_comm]⟩

/-- The enumeration of the outer loop of Algorithm 1 (Line 3), `(i, j_i, j'_i)` in lexicographic
order. -/
def outerEnum (n : ℕ) (m : Fin u → ℕ) : Fin (∑ i, n * m i) ≃ Σ i : Fin u, Fin n × Fin (m i) :=
  finSigmaFinEquiv.symm.trans (Equiv.sigmaCongrRight fun _ => finProdFinEquiv.symm)

end Registers

section Circuits

variable {u n : ℕ} {m : Fin u → ℕ}

/-- The postselection coordinates of `ErrCorr`: the single block `F^{max{|S|,|N|}}` of its `CF` gate. -/
abbrev ECPost (u n : ℕ) (m : Fin u → ℕ) : Type := AncQ u n m → F

/-- Step 1 of `ErrCorr`: `Init_α` on every ancilla qudit (Line 2 of Algorithm 1). -/
noncomputable def initLayer (α : Bool) : List (Gate F (ECQ u n m) (ECPost (F := F) u n m)) :=
  (Finset.univ : Finset (AncQ u n m)).toList.map fun a => Gate.init α (Sum.inr a)

/-- One outer iteration `(i, j_i, j'_i)` of Algorithm 1 (Lines 4-8): for every `j_{-i}`,
`CX^{−H^i_{j'_i,j_i}}` from ancilla `(j'_i, j_{-i})` to data `(j_i, j_{-i})` (`α = X`), or
`CX^{H^i_{j'_i,j_i}}` from data `(j_i, j_{-i})` to ancilla `(j'_i, j_{-i})` (`α = Z`). -/
noncomputable def syndLayer (α : Bool) (H : ∀ i, Matrix (Fin (m i)) (Fin n) F)
    (p : Σ i : Fin u, Fin n × Fin (m i)) : List (Gate F (ECQ u n m) (ECPost (F := F) u n m)) :=
  (Finset.univ : Finset (∀ _ : {k // k ≠ p.1}, Fin n)).toList.map fun jm =>
    let dq : ECQ u n m := Sum.inl (insertCoord p.1 p.2.1 jm)
    let aq : ECQ u n m := Sum.inr (syndAnc ⟨p.1, (p.2.2, jm)⟩)
    if α then Gate.cx (-(H p.1 p.2.2 p.2.1)) (pairEmb aq dq Sum.inr_ne_inl)
    else Gate.cx (H p.1 p.2.2 p.2.1) (pairEmb dq aq Sum.inl_ne_inr)

/-- The classical function `F^{|S|} → F^{|N|}` computed by the `CF` gate of Line 3 of Algorithm 2,
`Dec` transported along `S ≅ [|S|]`, `N ≅ [|N|]`. -/
noncomputable def decWord (dec : (SyndQ u n m → F) → (DataQ u n → F)) :
    (Fin (Fintype.card (SyndQ u n m)) → F) → (Fin (Fintype.card (DataQ u n)) → F) :=
  fun x j => dec (fun s => x (Fintype.equivFin _ s)) ((Fintype.equivFin _).symm j)

/-- Line 3 of Algorithm 2: `CF_{α, Dec}` on the ancilla block (the syndrome register and the extra
qudits), with the whole postselection space as its block. -/
noncomputable def cfLayer (α : Bool) (dec : (SyndQ u n m → F) → (DataQ u n → F)) :
    List (Gate F (ECQ u n m) (ECPost (F := F) u n m)) :=
  [Gate.cf α _ _ (decWord dec) Function.Embedding.inr (Function.Embedding.refl _)]

/-- Line 4 of Algorithm 2: for every `j ∈ N`, `CX^{+1}` from data qudit `j` to the `j`-th qudit of
`σ₂` (`α = X`), or `CX^{−1}` from the `j`-th qudit of `σ₂` to data qudit `j` (`α = Z`). -/
noncomputable def corrLayer (α : Bool) : List (Gate F (ECQ u n m) (ECPost (F := F) u n m)) :=
  (Finset.univ : Finset (DataQ u n)).toList.map fun j =>
    if α then Gate.cx 1 (pairEmb (Sum.inl j) (Sum.inr (dataAnc j)) Sum.inl_ne_inr)
    else Gate.cx (-1) (pairEmb (Sum.inr (dataAnc j)) (Sum.inl j) Sum.inr_ne_inl)

/-- The time steps of `ErrCorr(·; α, (H_i)_i, Dec)` (Algorithms 1 and 2), `T = 3 + Σ_i n m_i`. -/
noncomputable def errCorrLayers (α : Bool) (H : ∀ i, Matrix (Fin (m i)) (Fin n) F)
    (dec : (SyndQ u n m → F) → (DataQ u n → F)) (t : Fin (3 + ∑ i, n * m i)) :
    List (Gate F (ECQ u n m) (ECPost (F := F) u n m)) :=
  if h0 : t.val = 0 then initLayer α
  else if h : t.val ≤ ∑ i, n * m i then
    syndLayer α H (outerEnum n m ⟨t.val - 1, by omega⟩)
  else if t.val = (∑ i, n * m i) + 1 then cfLayer α dec
  else corrLayer α

/-- The **error-correction circuit** `Q_α = ErrCorr(·; α, (H_i)_{i ∈ [u]}, Dec)` of the proof of
Lemma 5.2 (p. 40, Algorithms 1 and 2), on the qudits `N' = N ⊔ A`, with input and output qudits
`N`, time `3 + Σ_i n m_i`, and postselection coordinates those of its single `CF` gate. -/
noncomputable def errCorrCircuit (α : Bool) (H : ∀ i, Matrix (Fin (m i)) (Fin n) F)
    (dec : (SyndQ u n m → F) → (DataQ u n → F)) :
    Circuit F (ECQ u n m) (DataQ u n) (DataQ u n) (ECPost (F := F) u n m) (3 + ∑ i, n * m i) where
  inE := Function.Embedding.inl
  outE := Function.Embedding.inl
  step t ζ := layerSup (errCorrLayers α H dec t) ζ

end Circuits

/-- `dec` is a **decoder** `Dec_α` for the parity-check matrix `H = H_α` and the gauge code
`G = C^⊥_{α'}` (proof of Lemma 5.2, p. 38): for every `s`, `s' = H · Dec(s)` is a vector of
`im(H)` closest to `s` in Hamming distance, and `Dec(s)` is a vector `c` with `H c = s'` closest to
`G` (ties broken arbitrarily). -/
def IsSyndromeDecoder {S N : Type} [Fintype S] [Fintype N] (H : Matrix S N F)
    (G : Submodule F (N → F)) (dec : (S → F) → (N → F)) : Prop :=
  ∀ s : S → F,
    (∀ x : N → F, hammingDist (H *ᵥ dec s) s ≤ hammingDist (H *ᵥ x) s) ∧
    (∀ c : N → F, H *ᵥ c = H *ᵥ dec s → distToCode (dec s) G ≤ distToCode c G)

end AdvFTQC.ErrorCorrection


