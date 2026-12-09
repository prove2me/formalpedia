-- Prove2me | Definitions.hex_c2.hex_e3.Def_AdvFTQC_AlphabetReduction_Codes
-- name    : AdvFTQC_AlphabetReduction_Codes
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-09T08:59:42.376145+00:00
-- url     : https://prove2.me/theorems/c2e3d485-6e90-51d3-a490-36bd75fb4c79
-- title:
--   CSS subsystem codes, CSS and product encoding maps, decorated codes, bad sets and $\mathcal E$-deviations
-- statement:
--   * **Dual and tensor product** (Definition 3.1): $C^\perp=\{x:x\cdot c=0\ \forall c\in C\}$; $\bigotimes_iC_i=\mathrm{span}\{\bigotimes_ic_i\}$.
--   * **CSS subsystem code** (Definition 3.8): a pair $C=(C_X,C_Z)$ of linear codes in $\mathbb F_q^n$; $k=\dim C_Z-\dim(C_Z\cap C_X^\perp)$, $k'=\dim C_X^\perp-\dim(C_Z\cap C_X^\perp)$; $d_X=\min_{c\in(C_X+C_Z^\perp)\setminus C_Z^\perp}|c|$, $d_Z=\min_{c\in(C_Z+C_X^\perp)\setminus C_X^\perp}|c|$, $d=\min\{d_X,d_Z\}$; non-subsystem if $C_X^\perp\subseteq C_Z$; the subsystem product $\bigotimes_iC^i=(\bigotimes_iC^i_X,\bigotimes_iC^i_Z)$.
--   * **CSS encoding map** (Definition 3.10): an $\mathbb F_q$-linear isomorphism $\mathrm{Enc}:\mathbb F_q^k\oplus\mathbb F_q^{k'}\to(C_Z+C_X^\perp)/(C_Z\cap C_X^\perp)$ with $\mathrm{Enc}(\mathbb F_q^k,0)=C_Z/(C_Z\cap C_X^\perp)$ and $\mathrm{Enc}(0,\mathbb F_q^{k'})=C_X^\perp/(C_Z\cap C_X^\perp)$; the isometry $\mathrm{Enc}|x\rangle=|\mathrm{Enc}(x)\rangle$ (uniform superposition over the coset) and the channel $\mathrm{Enc}(\rho)=\mathrm{Enc}\,\rho\,\mathrm{Enc}^\dagger$. **Product encoding map** (Definition 3.11): $\mathrm{Enc}(\bigotimes_ix_i,0)=\bigotimes_i\mathrm{Enc}_i(x_i)$.
--   * **Bad sets** (Definition 3.21): $S$ is $\mathcal E$-avoiding if no $E\in\mathcal E$ is contained in $S$; disjoint unions $\mathcal E_1\sqcup\mathcal E_2$, $\mathcal E^{\sqcup T}\subseteq2^{N\times[T]}$; $\mathcal E|_{\ge\lambda}=\{E\in\mathcal E:|E|\ge\lambda\}$ (Definition 3.25).
--   * **Decorated code** (Definition 3.23): $D=(C,\mathrm{Enc},\Gamma,\mathcal E)$ with $\Gamma$ any set of operators on the $k'$ gauge qudits and $\mathcal E\subseteq2^{[n]}$; the trivial code $\emptyset$. **Pauli $\mathcal E$-deviation** of $\mathrm{Enc}(R\otimes\Gamma)$: $\sigma\propto F(\mathrm{Enc}(\rho_0\otimes\gamma))$ for some $\rho_0\in R$, $\gamma\in\Gamma$ and a Pauli superoperator $F$ with $\mathcal E$-avoiding support; an **$\mathcal E$-deviation** is a linear combination of Pauli $\mathcal E$-deviations. With an external system $L$: $(\mathrm{Enc}\otimes I_L)(\rho\otimes\gamma)$, where $\mathrm{Enc}$ acts on the $k$-register of $\rho$ together with $\gamma$ (footnote 12, p. 29), and $\mathcal E\sqcup[\ell]$ puts no bad sets on the external system.
--   * **Disjoint union** (Definition 3.26): $\bigsqcup_iD_i$ with codes $\bigoplus_iC_{i,\alpha}$, encoding $\bigoplus_i\mathrm{Enc}_i$, $\Gamma=\{\bigotimes_i\gamma_i\}$ and bad sets $\bigsqcup_i\mathcal E_i$.
--
--   **Formalization Note** Logical and gauge registers are finite types $K$, $K'$; that they have $k$ and $k'$ elements follows from the isomorphism conditions. The encoding map is stored as a linear lift `enc` into $\mathbb F_q^V$ ($\mathrm{Enc}(x)=$ `enc x` $+(C_Z\cap C_X^\perp)$); validity, the isometry and `EncodedCode.Same` depend only on this coset. The coset state is normalised by $|S|^{-1/2}$ so that $\mathrm{Enc}$ is the isometry of p. 22 (p. 19 prints $1/|S|$); deviations are invariant under rescaling. Distances take values in $\mathbb N_\infty$ ($\top$ for an empty set). Disjoint unions are indexed by a finite type (sigma types). The product encoding condition is stated with the natural isomorphism $\bigotimes_i(a_i+C^{i\perp}_X)\mapsto\bigotimes_ia_i+(C_Z\cap C_X^\perp)$.
--
--   This definition item repeats `AdvFTQC.Gadgets.Codes` of mission I (a draft) declaration for declaration, under the same short names (as does mission III's `AdvFTQC.ErrorCorrection.Codes`), because drafts cannot import drafts; the consolidation step is expected to merge the two copies.
--
--   Mission VI copy: this definition item repeats `AdvFTQC.LargeAlphabet.Codes` of mission V (a draft) declaration for declaration, under the same short names, because drafts cannot import drafts; the consolidation step is expected to merge the copies.
-- source:
--   Breuckmann, Golowich, Vazirani, Fault-Tolerant Quantum Computation with Adversarial Errors, arXiv:2608.16857v2, Definition 3.1, p. 19; Definition 3.8, pp. 21-22; Definitions 3.10-3.11, pp. 22-23; Definition 3.21, p. 27; Definition 3.23, pp. 27-28; Definitions 3.25-3.26, p. 28

import Mathlib
import Definitions.hex_5b.hex_cf.Def_AdvFTQC_Gadgets_Qudits

open scoped BigOperators Matrix

namespace AdvFTQC.AlphabetReduction

/-!
# CSS subsystem codes, encoding maps, decorated codes, bad sets and deviations

Mission VI copy: this module repeats `AdvFTQC.LargeAlphabet` (`Definitions.Def_AdvFTQC_LargeAlphabet_Codes`,
mission V) declaration for declaration, under the same short names: mission V is a draft and
drafts cannot import drafts.

This module repeats `AdvFTQC.Gadgets` (`Definitions.Def_AdvFTQC_Gadgets_Codes`, mission I) declaration
for declaration, under the same short names: mission I is a draft and drafts cannot import drafts.

N. P. Breuckmann, L. Golowich, U. Vazirani, *Fault-Tolerant Quantum Computation with Adversarial
Errors*, arXiv:2608.16857v2: Definition 3.1 (dual, tensor product; p. 19), Definition 3.8
(p. 21-22), Definitions 3.10-3.11 (pp. 22-23), Definition 3.21 (bad sets; p. 27),
Definition 3.23 (p. 27-28), Definitions 3.25-3.26 (p. 28).

**Formalization Note.**
* Codes on the qudits `V` are subspaces of `F^V = (V → F)`. A CSS subsystem code is a pair
  `(C_X, C_Z)` (Definition 3.8; no condition). The logical and gauge registers of an encoding are
  finite types `K`, `K'` (the paper's `F^k ⊕ F^{k'}` is `F^{K ⊕ K'}`); that `card K = k`,
  `card K' = k'` follows from the encoding map being an isomorphism with the stated restrictions.
* A CSS encoding map `Enc : F^{K ⊕ K'} → (C_Z + C_X^⊥)/(C_Z ∩ C_X^⊥)` is stored as a linear lift
  `enc : F^{K ⊕ K'} → F^V` (every quotient-valued linear map has one); the encoding map itself is
  `x ↦ enc x + (C_Z ∩ C_X^⊥)`. Everything below (validity, the isometry `|Enc(x)⟩`, equality of
  encoding maps) depends on the lift only through this coset.
* The coset state is normalised as `|S⟩ = |S|^{-1/2} Σ_{x ∈ S} |x⟩`, so that `Enc` is an isometry
  as stated on p. 22 (the formula on p. 19 prints `1/|S|`; every statement below is invariant
  under rescaling `Enc`, because deviations are defined up to proportionality).
* `E ⊔ [ℓ]` (Definition 3.27) is the bad-set family `E` on the code block of the qudit set
  `V ⊕ L` (`L` the external system): the external system carries no bad sets; `[ℓ]-deviation`
  is a deviation with no bad sets at all.
* Disjoint unions (Definition 3.26) are indexed by a finite type `ι` (sigma types), the `m`-fold
  version `⊔_{i ∈ [m]}` used in Lemma 3.32.
-/

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

section ClassicalCodes

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The **dual** `C^⊥ = {x ∈ F^n : x · c = 0 ∀ c ∈ C}` of a linear code (Definition 3.1, p. 19). -/
def dual (C : Submodule F (V → F)) : Submodule F (V → F) where
  carrier := {x | ∀ c ∈ C, x ⬝ᵥ c = 0}
  add_mem' := by
    intro a b ha hb c hc
    simp [add_dotProduct, ha c hc, hb c hc]
  zero_mem' := by
    intro c _
    simp
  smul_mem' := by
    intro r x hx c hc
    simp [smul_dotProduct, hx c hc]

/-- The **tensor product** `⊗_i C_i = span{⊗_i c_i : c_i ∈ C_i} ⊆ F^{Π_i V_i}` of linear codes
(Definition 3.1, p. 19), with `(⊗_i c_i)(v) = Π_i c_i(v_i)`. -/
def tensorCode {ι : Type} [Fintype ι] {W : ι → Type} (C : ∀ i, Submodule F (W i → F)) :
    Submodule F ((∀ i, W i) → F) :=
  Submodule.span F {w | ∃ c : ∀ i, W i → F, (∀ i, c i ∈ C i) ∧ w = fun v => ∏ i, c i (v i)}

end ClassicalCodes

section CSS

variable (F)

/-- A **quantum CSS subsystem code** of length `n = |V|` over `F_q`: a pair `C = (C_X, C_Z)` of
classical linear codes `C_X, C_Z ⊆ F^V` (Definition 3.8, p. 21). -/
structure CSSCode (V : Type) where
  /-- The code `C_X`. -/
  CX : Submodule F (V → F)
  /-- The code `C_Z`. -/
  CZ : Submodule F (V → F)

variable {F}
variable {V : Type} [Fintype V] [DecidableEq V]

/-- The **dimension** `k = dim(C_Z + C_X^⊥) − dim(C_X^⊥) = dim(C_Z) − dim(C_Z ∩ C_X^⊥)`
(Definition 3.8, p. 21; the subtraction is of a subspace dimension, never truncated). -/
noncomputable def CSSCode.dim (C : CSSCode F V) : ℕ :=
  Module.finrank F C.CZ - Module.finrank F ↥(C.CZ ⊓ dual C.CX)

/-- The number of gauge qudits `k' = dim(C_X^⊥) − dim(C_Z ∩ C_X^⊥)` (Definition 3.10, p. 22). -/
noncomputable def CSSCode.gaugeDim (C : CSSCode F V) : ℕ :=
  Module.finrank F (dual C.CX) - Module.finrank F ↥(C.CZ ⊓ dual C.CX)

/-- The **X-distance** `d_X = min_{c ∈ (C_X + C_Z^⊥) \ C_Z^⊥} |c|` (Definition 3.8, p. 21), with
value `⊤` when the set is empty. -/
noncomputable def CSSCode.distX (C : CSSCode F V) : ℕ∞ :=
  ⨅ c ∈ ((C.CX ⊔ dual C.CZ : Submodule F (V → F)) : Set (V → F)) \ (dual C.CZ : Set (V → F)),
    (hammingNorm c : ℕ∞)

/-- The **Z-distance** `d_Z = min_{c ∈ (C_Z + C_X^⊥) \ C_X^⊥} |c|` (Definition 3.8, p. 21), with
value `⊤` when the set is empty. -/
noncomputable def CSSCode.distZ (C : CSSCode F V) : ℕ∞ :=
  ⨅ c ∈ ((C.CZ ⊔ dual C.CX : Submodule F (V → F)) : Set (V → F)) \ (dual C.CX : Set (V → F)),
    (hammingNorm c : ℕ∞)

/-- The **distance** `d = min{d_X, d_Z}` (Definition 3.8, p. 21). -/
noncomputable def CSSCode.dist (C : CSSCode F V) : ℕ∞ := min C.distX C.distZ

/-- A **CSS non-subsystem code**: `C_X^⊥ ⊆ C_Z` (Definition 3.8, p. 21). -/
def CSSCode.IsNonSubsystem (C : CSSCode F V) : Prop := dual C.CX ≤ C.CZ

/-- The **subsystem product** `⊗_{i ∈ [u]} C^i = (⊗_i C^i_X, ⊗_i C^i_Z)` on the qudits
`Π_i V_i` (Definition 3.8, p. 22). -/
def subsystemProduct {ι : Type} [Fintype ι] {W : ι → Type} (C : ∀ i, CSSCode F (W i)) :
    CSSCode F (∀ i, W i) :=
  ⟨tensorCode fun i => (C i).CX, tensorCode fun i => (C i).CZ⟩

end CSS

section Encoding

variable (F)

/-- A CSS subsystem code on the qudits `V` with an encoding map from the logical register `K` and
gauge register `K'` (Definition 3.10, p. 22). The encoding map is
`x ↦ enc x + (C_Z ∩ C_X^⊥)`, given by the linear lift `enc`. -/
structure EncodedCode (V K K' : Type) extends CSSCode F V where
  /-- A linear lift `F^{K ⊕ K'} → F^V` of the encoding map. -/
  enc : ((K ⊕ K') → F) →ₗ[F] (V → F)

variable {F}
variable {V K K' : Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
  [Fintype K'] [DecidableEq K']

/-- The subspace `C_Z ∩ C_X^⊥` by which the encoding map is a quotient. -/
def EncodedCode.stab (D : EncodedCode F V K K') : Submodule F (V → F) := D.CZ ⊓ dual D.CX

/-- The encoding map `Enc : F^{K ⊕ K'} → F^V/(C_Z ∩ C_X^⊥)`. -/
def EncodedCode.encQ (D : EncodedCode F V K K') : ((K ⊕ K') → F) →ₗ[F] (V → F) ⧸ D.stab :=
  D.stab.mkQ ∘ₗ D.enc

/-- `Enc` is a **CSS encoding map** (Definition 3.10, p. 22): an `F_q`-linear isomorphism
`F^K ⊕ F^{K'} → (C_Z + C_X^⊥)/(C_Z ∩ C_X^⊥)` with `Enc(F^K, 0) = C_Z/(C_Z ∩ C_X^⊥)` and
`Enc(0, F^{K'}) = C_X^⊥/(C_Z ∩ C_X^⊥)`. -/
def EncodedCode.IsCSSEncoding (D : EncodedCode F V K K') : Prop :=
  Function.Injective D.encQ ∧
  LinearMap.range D.encQ = (D.CZ ⊔ dual D.CX).map D.stab.mkQ ∧
  Set.range (fun x : K → F => D.encQ (Sum.elim x 0)) = (D.CZ.map D.stab.mkQ : Set _) ∧
  Set.range (fun y : K' → F => D.encQ (Sum.elim 0 y)) = ((dual D.CX).map D.stab.mkQ : Set _)

/-- Two encoded codes are the same code with the same encoding map: `(C, Enc) = (C', Enc')`
(the lifts may differ by `C_Z ∩ C_X^⊥`-valued maps). -/
def EncodedCode.Same (D D' : EncodedCode F V K K') : Prop :=
  D.CX = D'.CX ∧ D.CZ = D'.CZ ∧ ∀ x, D.enc x - D'.enc x ∈ D.stab

open Classical in
/-- The **encoding isometry** `Enc|x⟩ = |Enc(x)⟩ = |S|^{-1/2} Σ_{v ∈ S} |v⟩`, `S = Enc(x)` a coset
of `C_Z ∩ C_X^⊥` (Definition 3.10, p. 22; Section 3.1, p. 19). -/
noncomputable def EncodedCode.isometry (D : EncodedCode F V K K') :
    Matrix (V → F) ((K ⊕ K') → F) ℂ :=
  Matrix.of fun v x =>
    if v - D.enc x ∈ D.stab then ((Real.sqrt (Nat.card D.stab) : ℂ))⁻¹ else 0

/-- The encoding channel `Enc(ρ) = Enc ρ Enc†` (Definition 3.10, p. 22). -/
noncomputable def EncodedCode.channel (D : EncodedCode F V K K') (ρ : AdvFTQC.Gadgets.Op F (K ⊕ K')) : AdvFTQC.Gadgets.Op F V :=
  D.isometry * ρ * D.isometryᴴ

/-- The tensor product `⊗_i x_i ∈ F^{Π_i K_i}` of vectors `x_i ∈ F^{K_i}`. -/
def tensorVec {ι : Type} [Fintype ι] {W : ι → Type} (x : ∀ i, W i → F) : (∀ i, W i) → F :=
  fun v => ∏ i, x i (v i)

/-- A **product encoding map** (Definition 3.11, p. 23): for CSS non-subsystem codes `C^i` with
CSS encoding maps `Enc_i : F^{K_i} → C^i_Z/C^{i⊥}_X` (gauge register empty), a CSS encoding map
`Enc` of the subsystem product `⊗_i C^i` with logical register `Π_i K_i` such that
`Enc(⊗_i x_i, 0) = ⊗_i Enc_i(x_i)` (Equation (4)) under the natural isomorphism
`⊗_i C^i_Z/C^{i⊥}_X ≅ C_Z/(C_Z ∩ C_X^⊥)`, `⊗_i (a_i + C^{i⊥}_X) ↦ ⊗_i a_i + C_Z ∩ C_X^⊥`. -/
def IsProductEncoding {ι : Type} [Fintype ι] [DecidableEq ι] {W Kᵢ : ι → Type}
    [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)] [∀ i, Fintype (Kᵢ i)]
    [∀ i, DecidableEq (Kᵢ i)]
    (Ci : ∀ i, EncodedCode F (W i) (Kᵢ i) Empty) (D : EncodedCode F (∀ i, W i) (∀ i, Kᵢ i) K') :
    Prop :=
  (∀ i, (Ci i).toCSSCode.IsNonSubsystem ∧ (Ci i).IsCSSEncoding) ∧
  D.toCSSCode = subsystemProduct (fun i => (Ci i).toCSSCode) ∧ D.IsCSSEncoding ∧
  ∀ x : ∀ i, Kᵢ i → F,
    D.enc (Sum.elim (tensorVec x) 0) - tensorVec (fun i => (Ci i).enc (Sum.elim (x i) 0)) ∈ D.stab

end Encoding

section BadSets

/-- A set `S ⊆ N` is **`E`-avoiding** if no bad set `E ∈ E` is contained in `S`
(Definition 3.21, p. 27). -/
def IsAvoiding {Y : Type} (E : Set (Finset Y)) (S : Finset Y) : Prop :=
  ∀ e ∈ E, ¬ e ⊆ S

/-- The subfamily `E|_{≥λ} = {E ∈ E : |E| ≥ λ}` (Definition 3.25, p. 28), `λ` real. -/
def atLeast {Y : Type} (E : Set (Finset Y)) (lam : ℝ) : Set (Finset Y) :=
  {e | e ∈ E ∧ lam ≤ (e.card : ℝ)}

/-- The family `2^N` of all subsets of the finite set `N`. -/
def allSubsets (Y : Type) : Set (Finset Y) := Set.univ

/-- The disjoint union `E₁ ⊔ E₂ ⊆ 2^{N₁ ⊔ N₂}` of bad-set families on separate underlying sets
(Definition 3.21, p. 27). -/
def badSum {Y₁ Y₂ : Type} (E₁ : Set (Finset Y₁)) (E₂ : Set (Finset Y₂)) : Set (Finset (Y₁ ⊕ Y₂)) :=
  ((fun e => e.map Function.Embedding.inl) '' E₁) ∪ ((fun e => e.map Function.Embedding.inr) '' E₂)

/-- The disjoint union `⊔_i E_i ⊆ 2^{⊔_i N_i}` of bad-set families (Definition 3.21, p. 27). -/
def badSigma {ι : Type} {Y : ι → Type} (E : ∀ i, Set (Finset (Y i))) : Set (Finset (Σ i, Y i)) :=
  ⋃ i, (fun e => e.map (Function.Embedding.sigmaMk i)) '' E i

/-- `E^{⊔T} = E ⊔ ⋯ ⊔ E ⊆ 2^{N × [T]}` (`T` copies, one per time step; Definition 3.21, p. 27). -/
def badPow {Y : Type} (E : Set (Finset Y)) (T : ℕ) : Set (Finset (Y × Fin T)) :=
  ⋃ t : Fin T, (fun e => e.map ⟨fun y => (y, t), fun _ _ h => (Prod.mk.inj h).1⟩) '' E

/-- `E ⊔ [ℓ]`: the bad sets `E` of a code block `V`, together with the external system `L`, which
carries no bad sets (Definition 3.27, p. 28). -/
def extBad {Y : Type} (E : Set (Finset Y)) (L : Type) : Set (Finset (Y ⊕ L)) :=
  badSum E (∅ : Set (Finset L))

end BadSets

section Decorated

variable (F)

/-- A **decorated CSS subsystem code** `D = (C, Enc, Γ, E)` (Definition 3.23, p. 27): a CSS
subsystem code on the qudits `V` with encoding map from `F^{K ⊕ K'}`, a set `Γ` of allowed
operators on the gauge qudits `K'`, and a family `E ⊆ 2^V` of bad sets. -/
structure DecoratedCode (V K K' : Type) extends EncodedCode F V K K' where
  /-- The allowed states of the gauge qudits (any operators). -/
  Γ : Set (AdvFTQC.Gadgets.Op F K')
  /-- The bad sets for the code. -/
  E : Set (Finset V)

variable {F}
variable {V K K' : Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
  [Fintype K'] [DecidableEq K']

/-- A decorated code is **valid** when its encoding map is a CSS encoding map (Definition 3.23
assumes `Enc` is one). -/
def DecoratedCode.IsValid (D : DecoratedCode F V K K') : Prop :=
  D.toEncodedCode.IsCSSEncoding

/-- The trivial decorated code `∅` with `n = k = 0` (Definition 3.23, p. 27). -/
def trivialCode : DecoratedCode F Empty Empty Empty where
  CX := ⊤
  CZ := ⊤
  enc := 0
  Γ := {1}
  E := ∅

/-- `(Enc ⊗ I_L)(ρ ⊗ γ)` for an operator `ρ` on the logical register `K` together with the
external system `L`, and `γ` on the gauge register `K'` (Definition 3.27 and footnote 12, p. 29:
`Enc` acts on the `K`-register of `ρ` together with `γ`, `I_L` on the external system). -/
noncomputable def DecoratedCode.encodeExt (D : DecoratedCode F V K K') (L : Type) [Fintype L]
    [DecidableEq L] (ρ : AdvFTQC.Gadgets.Op F (K ⊕ L)) (γ : AdvFTQC.Gadgets.Op F K') : AdvFTQC.Gadgets.Op F (V ⊕ L) :=
  let W : Matrix ((V ⊕ L) → F) (((K ⊕ K') ⊕ L) → F) ℂ := Matrix.of fun y x =>
    D.isometry (y ∘ Sum.inl) (x ∘ Sum.inl) * (if y ∘ Sum.inr = x ∘ Sum.inr then 1 else 0)
  let reg : (((K ⊕ K') ⊕ L) → F) → (K ⊕ L) → F := fun x =>
    Sum.elim (fun k => x (Sum.inl (Sum.inl k))) (fun l => x (Sum.inr l))
  let G : AdvFTQC.Gadgets.Op F ((K ⊕ K') ⊕ L) := Matrix.of fun x x' =>
    ρ (reg x) (reg x') * γ (fun k => x (Sum.inl (Sum.inr k))) (fun k => x' (Sum.inl (Sum.inr k)))
  W * G * Wᴴ

/-- The set `(Enc ⊗ I_L)(R ⊗ Γ) = {(Enc ⊗ I_L)(ρ₀ ⊗ γ) : ρ₀ ∈ R, γ ∈ Γ}` (Definition 3.23). -/
def DecoratedCode.encSet (D : DecoratedCode F V K K') (L : Type) [Fintype L] [DecidableEq L]
    (R : Set (AdvFTQC.Gadgets.Op F (K ⊕ L))) : Set (AdvFTQC.Gadgets.Op F (V ⊕ L)) :=
  {τ | ∃ ρ₀ ∈ R, ∃ γ ∈ D.Γ, τ = D.encodeExt L ρ₀ γ}

/-- `σ` is a **Pauli `E`-deviation** of an encoded set `S` (Definition 3.23, p. 27):
`σ ∝ P(τ)` for some `τ ∈ S` and a Pauli superoperator `P` whose support is `E`-avoiding. -/
def IsPauliDev {Y : Type} [Fintype Y] [DecidableEq Y] (E : Set (Finset Y)) (S : Set (AdvFTQC.Gadgets.Op F Y))
    (σ : AdvFTQC.Gadgets.Op F Y) : Prop :=
  ∃ τ ∈ S, ∃ P : AdvFTQC.Gadgets.SupOp F Y Y, AdvFTQC.Gadgets.IsPauliSup P ∧ IsAvoiding E (AdvFTQC.Gadgets.supSupp P) ∧ ∃ c : ℂ, σ = c • P τ

/-- `σ` is an **`E`-deviation** of an encoded set `S` (Definition 3.23, p. 28): a linear
combination of Pauli `E`-deviations of `S`. -/
def IsDev {Y : Type} [Fintype Y] [DecidableEq Y] (E : Set (Finset Y)) (S : Set (AdvFTQC.Gadgets.Op F Y))
    (σ : AdvFTQC.Gadgets.Op F Y) : Prop :=
  σ ∈ Submodule.span ℂ {τ | IsPauliDev E S τ}

/-- The **disjoint union** `⊔_i D_i` of decorated codes (Definition 3.26, p. 28): codes
`(⊔_i C_i)_α = ⊕_i C_{i,α}`, encoding `⊕_i Enc_i`, gauge operators `{⊗_i γ_i : γ_i ∈ Γ_i}` and
bad sets `⊔_i E_i`, on the qudits `Σ i, V i` with logical register `Σ i, K i` and gauge register
`Σ i, K' i`. -/
def unionCode {ι : Type} [Fintype ι] [DecidableEq ι] {W Kᵢ K'ᵢ : ι → Type}
    [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)] [∀ i, Fintype (Kᵢ i)]
    [∀ i, DecidableEq (Kᵢ i)] [∀ i, Fintype (K'ᵢ i)] [∀ i, DecidableEq (K'ᵢ i)]
    (D : ∀ i, DecoratedCode F (W i) (Kᵢ i) (K'ᵢ i)) :
    DecoratedCode F (Σ i, W i) (Σ i, Kᵢ i) (Σ i, K'ᵢ i) where
  CX := (Submodule.pi Set.univ fun i => (D i).CX).comap
    (LinearMap.pi fun i => LinearMap.funLeft F F (Sigma.mk i))
  CZ := (Submodule.pi Set.univ fun i => (D i).CZ).comap
    (LinearMap.pi fun i => LinearMap.funLeft F F (Sigma.mk i))
  enc := LinearMap.pi fun p : Σ i, W i =>
    LinearMap.proj p.2 ∘ₗ (D p.1).enc ∘ₗ
      LinearMap.funLeft F F (Sum.map (Sigma.mk p.1) (Sigma.mk p.1))
  Γ := {γ | ∃ γs : ∀ i, AdvFTQC.Gadgets.Op F (K'ᵢ i), (∀ i, γs i ∈ (D i).Γ) ∧ γ = AdvFTQC.Gadgets.opPi γs}
  E := badSigma fun i => (D i).E

end Decorated

end AdvFTQC.AlphabetReduction


