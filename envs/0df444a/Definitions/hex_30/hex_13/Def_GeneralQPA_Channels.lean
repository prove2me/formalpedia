-- Prove2me | Definitions.hex_30.hex_13.Def_GeneralQPA_Channels
-- name    : GeneralQPA_Channels
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:31:15.434689+00:00
-- url     : https://prove2.me/theorems/30137ad4-eec6-5741-8bce-c405497fd185
-- title:
--   Weyl modules, Clebsch–Gordan isometries, extremal sector channels, utilities and the overhang-removal protocol
-- statement:
--   This module defines the quantum objects of general quantum purity amplification on $H=\mathbb C^d$.
--
--   1. **Weyl modules** $W_{[\kappa]}$: the published Schur modules (images of Young symmetrizers) with their polynomial action; a mixed diagram labels the $SU(d)$ irrep of its uniform shift to an ordinary diagram.
--   2. **Intertwiners** (Eq. (9)): $SU(d)$-equivariant isometries $W:W_{[\varsigma]}\to W_{[m]}\otimes W_{[\mu]}$ with $W_{[m]}\subset H^{\otimes m}$ the totally symmetric subspace; the **extremal sector channel** $T^{[\varsigma]\to[\mu]\to[m]}(X)=\operatorname{Tr}_{[\mu]}(WXW^\dagger)$ (unique, since the multiplicity is $1$).
--   3. **Sector-wise utilities** (Eqs. (S16), (S28)): ${}^kf_{\mathrm{all}}=\langle k\cdots k|T(\rho^{[\varsigma]})|k\cdots k\rangle/\operatorname{Tr}\rho^{[\varsigma]}$ and ${}^kf_{\mathrm{one}}=\langle k|\operatorname{Tr}_{2,\dots,m}T(\rho^{[\varsigma]})|k\rangle/\operatorname{Tr}\rho^{[\varsigma]}$ with $\rho=\operatorname{diag}(p)$.
--   4. The **utility component** (Eq. (S59)) $f(\{w\})=\|(I\otimes\langle d\cdots d|)W|\{w\}\rangle\|^2$, with Gelfand–Tsetlin vectors defined by $U(j)$-isotypic (Haar-integral) projectors.
--   5. The **overhang-removal protocol**: Schur sampling (any $U(d)$-equivariant family $B_{\varsigma,e}$ with $\sum B^\dagger B=I$), the extremal channel with the overhang environment on each sector, and tracing out.
--   6. **Worst-case utilities** (Eq. (S13)) ${}^k\mathcal F_{\mathrm{all}}(\mathcal T)=\inf_{U\in SU(d)}F((U|k\rangle\langle k|U^\dagger)^{\otimes m},\mathcal T((U\operatorname{diag}(p)U^\dagger)^{\otimes n}))$ and ${}^k\mathcal F_{\mathrm{one}}$, with the squared fidelity $F$ (Eq. (6)), and the optimal utilities ${}^k\mathcal F^*$ (sup over channels; one-site over channels into $W_{[m]}$).
-- source:
--   Li, Theil, Harrow, Chuang, Quantum Purity Amplification for Arbitrary Eigenstates and Multiple Outputs, arXiv:2605.21570v2, Definition 1 and Eqs. (2)–(6) (pp. 2–3), Definition 2 and Eq. (9) (p. 4), Eqs. (22)–(24) (p. 8), Section S1 B–D, Eqs. (S13)–(S17), (S57)–(S59) (PDF 19–28)

import Mathlib
import Definitions.hex_44.hex_fc.Def_MixedCloning_Optimal_Schur
import Definitions.hex_a6.hex_93.Def_GeneralQPA_Tableaux

/-!
# Weyl modules, Clebsch–Gordan isometries, extremal sector channels, utilities and the
# overhang-removal protocol

Li, Theil, Harrow, Chuang, arXiv:2605.21570v2: Definition 1 and Eqs. (2)–(6) (pp. 2–3),
Definition 2 and Eq. (9) (p. 4), Eqs. (22)–(24) (p. 8), Section S1 B–D (PDF 19–22),
Eqs. (S13)–(S17), (S57)–(S59) (PDF 22–28).

**Weyl modules.** For an ordinary diagram `κ` with `j` rows, the Weyl module `W_{[κ]}` of `U(j)`
is the published `MixedCloning.Optimal.schurModule` (image of the Young symmetrizer in
`(ℂ^j)^{⊗ cells}`), with the polynomial action `polynomialRepresentation` (defined for every
matrix, so `ρ^{[ς]}` makes sense for singular `ρ`); `repMat κ A` is its matrix in the published
orthonormal basis `schurBasis`. A mixed diagram `[µ]` (negative rows, Section S1 B a) labels the
`SU(d)` irrep of the uniformly shifted ordinary diagram `[µ] + [c, …, c]` (`c = shiftAmount µ`,
`0` for an ordinary diagram); all `SU(d)` statements below are invariant under that shift.

**Intertwiners (Eq. (9), Section S1 D).** `W^{[ς] → [µ] [m]} : W_{[ς]} → W_{[µ]} ⊗ W_{[m]}` is the
`SU(d)`-equivariant isometry; `W_{[m]}` is the totally symmetric subspace of `(ℂ^d)^{⊗m}`. Since the
Littlewood–Richardson coefficient is `1` for a valid environment, such an isometry is unique up to
a phase, so the channel `Tr_{[µ]}(W · W†)` does not depend on the choice; `sectorChannel` takes
any one (and is `0` when none exists, i.e. for an invalid environment).

**The protocol (Definition 2, Fig. 2).** Schur sampling followed by tracing out the Specht factor
is any family of `U(d)`-equivariant maps `B_{ς,e} : (ℂ^d)^{⊗n} → W_{[ς]}` (`e` running over
`g_{[ς]}` indices) with `Σ_{ς,e} B_{ς,e}† B_{ς,e} = I`; by Schur–Weyl duality the map
`X ↦ Σ_e B_{ς,e} X B_{ς,e}†` is `Tr_{V_{[ς]}}` of the `[ς]`-block, independently of the family.
The overhang-removal protocol applies, on each sector `[ς]`, the extremal channel with the
environment `[µ]` of Definition 2.
-/

noncomputable section

namespace GeneralQPA

open Matrix MeasureTheory
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise

attribute [local instance] Classical.propDecidable

/-- The shift `c ≥ 0` making a mixed diagram ordinary (`0` for an ordinary diagram). -/
def shiftAmount {d : ℕ} (ς : YD d) : ℤ := ∑ i, max 0 (-ς i)

/-- `[ς] + [c, …, c]` with `c = shiftAmount ς`: equals `[ς]` for an ordinary diagram; for a mixed
diagram it is the ordinary diagram carrying the same `SU(d)` irrep (Section S1 B a). -/
def polyShift {d : ℕ} (ς : YD d) : YD d := fun i => ς i + shiftAmount ς

/-- Index type of the orthonormal basis of the Weyl module `W_{[ς]}`. -/
abbrev WeylIdx {d : ℕ} (ς : YD d) : Type :=
  MixedCloning.Optimal.SchurIndex (toYoungDiagram (polyShift ς)) d

/-- The matrix of the action of `A ∈ ℂ^{d×d}` on `W_{[ς]}` (for an ordinary `[ς]` this is the
polynomial `GL(d)` representation; `ρ^{[ς]} = repMat ς ρ`). -/
def repMat {d : ℕ} (ς : YD d) (A : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (WeylIdx ς) (WeylIdx ς) ℂ :=
  MixedCloning.Optimal.q (toYoungDiagram (polyShift ς))
    (MixedCloning.Optimal.schurBasis (toYoungDiagram (polyShift ς)) d) A

/-- Words `(ℂ^d)^{⊗m}` basis labels. -/
abbrev Wd (d m : ℕ) : Type := MixedCloning.Optimal.Word (Fin d) m

/-- Eq. (9), Eq. (S12): `W` is an intertwining Stinespring isometry
`W^{[ς] → [µ] [m]} : W_{[ς]} → (ℂ^d)^{⊗m} ⊗ W_{[µ]}` with range in `W_{[m]} ⊗ W_{[µ]}`
(`W_{[m]}` the totally symmetric subspace), `SU(d)`-equivariant. -/
def IsCGIsometry {d : ℕ} (ς μ : YD d) (m : ℕ)
    (W : Matrix (Wd d m × WeylIdx μ) (WeylIdx ς) ℂ) : Prop :=
  Wᴴ * W = 1 ∧
  Matrix.kronecker (MixedCloning.Optimal.symProjector (Fin d) m)
      (1 : Matrix (WeylIdx μ) (WeylIdx μ) ℂ) * W = W ∧
  ∀ U ∈ Matrix.specialUnitaryGroup (Fin d) ℂ,
    W * repMat ς U = Matrix.kronecker (MixedCloning.Optimal.tensorPower m U) (repMat μ U) * W

/-- Partial trace over the second (environment) factor. -/
def envTrace {a b : Type} [Fintype b] (Y : Matrix (a × b) (a × b) ℂ) : Matrix a a ℂ :=
  fun i j => ∑ e, Y (i, e) (j, e)

/-- Eq. (9), Theorem S1.3: the extremal sector channel `T^{[ς] → [µ] → [m]}(X) =
Tr_{[µ]}(W X W†)` on operators of `W_{[ς]}` (output on `(ℂ^d)^{⊗m}`, supported on `W_{[m]}`). -/
def sectorChannel {d : ℕ} (ς μ : YD d) (m : ℕ) (X : Matrix (WeylIdx ς) (WeylIdx ς) ℂ) :
    Matrix (Wd d m) (Wd d m) ℂ :=
  if h : ∃ W, IsCGIsometry ς μ m W then envTrace (h.choose * X * h.chooseᴴ) else 0

/-- `diag(p)`. -/
def specMat {d : ℕ} (p : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.diagonal fun i => (p i : ℂ)

/-- The basis word `|k ⋯ k⟩` of `(ℂ^d)^{⊗m}`. -/
def constWord {d : ℕ} (m : ℕ) (k : Fin d) : Wd d m := fun _ => k

/-- The one-site marginal `Tr_{2,…,m}` (keeps the first output site; for `m ≥ 1`). -/
def oneSiteMarginal {d m : ℕ} (X : Matrix (Wd d m) (Wd d m) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  fun a b => ∑ x : Wd d m, ∑ y : Wd d m,
    if (∀ t : Fin m, t.val ≠ 0 → x t = y t) ∧ (∀ t : Fin m, t.val = 0 → x t = a ∧ y t = b)
    then X x y else 0

/-- Eq. (S16) (sector-wise all-site utility `kf^{[ς] [m]}_{[µ], all}`): the fidelity of the
normalized sector output `T^{[ς]→[µ]→[m]}(ρ^{[ς]}/s_{[ς]})`, `ρ = diag(p)`, with the pure target
`|k⋯k⟩` (`ψ_k^{⊗m}`), i.e. `⟨k⋯k| T(ρ^{[ς]}) |k⋯k⟩ / Tr ρ^{[ς]}`. -/
def sectorUtilityAll {d : ℕ} (ς μ : YD d) (m : ℕ) (k : Fin d) (p : Fin d → ℝ) : ℝ :=
  (sectorChannel ς μ m (repMat ς (specMat p)) (constWord m k) (constWord m k)).re /
    (repMat ς (specMat p)).trace.re

/-- Eqs. (S17), (S28) (sector-wise one-site utility `kf^{[ς] [m]}_{[µ], one}`):
`⟨k| Tr_{2,…,m} T(ρ^{[ς]}) |k⟩ / Tr ρ^{[ς]}`. -/
def sectorUtilityOne {d : ℕ} (ς μ : YD d) (m : ℕ) (k : Fin d) (p : Fin d → ℝ) : ℝ :=
  (oneSiteMarginal (sectorChannel ς μ m (repMat ς (specMat p))) k k).re /
    (repMat ς (specMat p)).trace.re

/-! ### Gelfand–Tsetlin basis vectors and the utility component (Eq. (S59)) -/

/-- `U(j) ⊂ U(d)` acting on the first `j` coordinates (the GT chain `U(1) ⊂ ⋯ ⊂ U(d)`). -/
def embedBlock {d : ℕ} (j : ℕ) (V : Matrix (Fin j) (Fin j) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  fun a b => if ha : a.val < j then (if hb : b.val < j then V ⟨a.val, ha⟩ ⟨b.val, hb⟩ else 0)
    else if a = b then 1 else 0

/-- Level `b` (0-based; the paper's level `b + 1`, with `b + 1` entries) of a GT pattern. -/
def levelRow {d : ℕ} (w : Fin d → Fin d → ℤ) (b : Fin d) : YD (b.val + 1) :=
  fun i => w ⟨i.val, by have := i.isLt; have := b.isLt; omega⟩ b

/-- The isotypic projector of the `U(j)` type `[κ]` on `W_{[ς]}`:
`dim W_{[κ]} ∫_{U(j)} conj χ_{[κ]}(V) ρ^{[ς]}(V ⊕ I) dV` (normalized Haar measure). -/
def isotypicProjector {d : ℕ} (ς : YD d) (j : ℕ) (κ : YD j) :
    Matrix (WeylIdx ς) (WeylIdx ς) ℂ :=
  ((Module.finrank ℂ (MixedCloning.Optimal.schurModule (toYoungDiagram (polyShift κ)) j) : ℂ)) •
    ∫ V : Matrix.unitaryGroup (Fin j) ℂ,
      (starRingEnd ℂ) ((repMat κ (V : Matrix (Fin j) (Fin j) ℂ)).trace) •
        repMat ς (embedBlock j (V : Matrix (Fin j) (Fin j) ℂ)) ∂(MixedCloning.Optimal.haar j)

/-- `v` is a (unit) Gelfand–Tsetlin basis vector `|{w}⟩ ∈ W_{[ς]}` of the pattern `w`: for every
level `b`, it lies in the `U(b+1)`-isotypic component of type `w_{·,b}`. (Unique up to a phase.) -/
def IsGTVector {d : ℕ} (ς : YD d) (w : Fin d → Fin d → ℤ) (v : WeylIdx ς → ℂ) : Prop :=
  star v ⬝ᵥ v = 1 ∧
    ∀ b : Fin d, (isotypicProjector ς (b.val + 1) (levelRow w b)).mulVec v = v

/-- Eq. (S59): the utility component
`f^{[µ] [m]}_{[ς], all}({w}) = Σ_{{v} ⊢ [µ]} |CGC({v}, {t ⋯ t} | {w})|² = ‖(I_{[µ]} ⊗ ⟨t⋯t|) W |{w}⟩‖²`
for the target symbol `t` (the paper's reindexed target `d`, Eq. (S56)). Phase-independent;
`0` if no GT vector or no intertwiner exists. -/
def utilityComponent {d : ℕ} (ς μ : YD d) (m : ℕ) (t : Fin d) (w : Fin d → Fin d → ℤ) : ℝ :=
  if h : ∃ v, IsGTVector ς w v then
    if hW : ∃ W, IsCGIsometry ς μ m W then
      ∑ e : WeylIdx μ, ‖(hW.choose.mulVec h.choose) (constWord m t, e)‖ ^ 2
    else 0
  else 0

/-! ### The overhang-removal protocol and its utilities -/

/-- The input sectors `[ς] ⊢_d n`. -/
abbrev Sector (d n : ℕ) : Type := {ς : YD d // ς ∈ partitionsOf d n}

/-- Schur sampling followed by tracing out the Specht modules (Eqs. (22)–(23)): `U(d)`-equivariant
maps `B_{ς,e} : (ℂ^d)^{⊗n} → W_{[ς]}`, `e < g_{[ς]}`, with `Σ_{ς,e} B_{ς,e}† B_{ς,e} = I`. -/
def IsSchurSampling {d n : ℕ}
    (B : (ς : Sector d n) → Fin (spechtDimOf ς.1) → Matrix (WeylIdx ς.1) (Wd d n) ℂ) : Prop :=
  (∀ ς e, ∀ U ∈ Matrix.unitaryGroup (Fin d) ℂ,
    B ς e * MixedCloning.Optimal.tensorPower n U = repMat ς.1 U * B ς e) ∧
  ∑ ς, ∑ e, (B ς e)ᴴ * B ς e = 1

/-- The QPA channel `H^{⊗n} → H^{⊗m}` that applies, on each sector `[ς]`, the extremal channel
with environment `envRule ς` (Fig. 2: Schur sampling, isometric embedding, tracing out). -/
def sectorProtocol (d n m : ℕ) (envRule : YD d → YD d) :
    QAlgorithms.Superop (Wd d n) (Wd d m) :=
  if h : ∃ B, IsSchurSampling (d := d) (n := n) B then
    fun X => ∑ ς : Sector d n, ∑ e,
      sectorChannel ς.1 (envRule ς.1) m (h.choose ς e * X * (h.choose ς e)ᴴ)
  else fun _ => 0

/-- The overhang-removal protocol (Definition 2): environment `[µ]` = overhang removal of
`[ς]` for target `k` and `m` outputs. It depends on `k` and `m` only. -/
def overhangProtocol (d : ℕ) (k : Fin d) (n m : ℕ) : QAlgorithms.Superop (Wd d n) (Wd d m) :=
  sectorProtocol d n m fun ς => overhangRemoval ς k m

/-- The input `ρ = U diag(p) U†` of the orbit `X` (Eq. (2)). -/
def orbitState {d : ℕ} (p : Fin d → ℝ) (U : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ := U * specMat p * Uᴴ

/-- The target `ψ_k = U |k⟩⟨k| U†`, the projector onto the `p_k`-eigenspace of `U diag(p) U†`
when `p_k` is nondegenerate (Eq. (3)). -/
def targetProj {d : ℕ} (k : Fin d) (U : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  U * (Matrix.of fun a b => if a = k ∧ b = k then (1 : ℂ) else 0) * Uᴴ

/-- Eq. (S13a): the worst-case all-site utility
`kF_all(T) = inf_{ρ ∈ X} F(ψ_k^{⊗m}, T(ρ^{⊗n}))`, `F` the squared fidelity (Eq. (6)). -/
def worstAllSite {d : ℕ} (k : Fin d) (n m : ℕ) (p : Fin d → ℝ)
    (T : QAlgorithms.Superop (Wd d n) (Wd d m)) : ℝ :=
  ⨅ U : Matrix.specialUnitaryGroup (Fin d) ℂ,
    MixedCloning.Optimal.fidelity (MixedCloning.Optimal.tensorPower m (targetProj k U))
      (T (MixedCloning.Optimal.tensorPower n (orbitState p U)))

/-- Eq. (S13b): the worst-case one-site utility
`kF_one(T) = inf_{ρ ∈ X} F(ψ_k, Tr_{2,…,m} T(ρ^{⊗n}))`. -/
def worstOneSite {d : ℕ} (k : Fin d) (n m : ℕ) (p : Fin d → ℝ)
    (T : QAlgorithms.Superop (Wd d n) (Wd d m)) : ℝ :=
  ⨅ U : Matrix.specialUnitaryGroup (Fin d) ℂ,
    MixedCloning.Optimal.fidelity (targetProj k U)
      (oneSiteMarginal (T (MixedCloning.Optimal.tensorPower n (orbitState p U))))

/-- Channels whose outputs lie in the totally symmetric subspace `W_{[m]}` (Eq. (5)). -/
def IsSymmetricOutput {d n m : ℕ} (T : QAlgorithms.Superop (Wd d n) (Wd d m)) : Prop :=
  ∀ X, MixedCloning.Optimal.symProjector (Fin d) m * T X *
    MixedCloning.Optimal.symProjector (Fin d) m = T X

/-- Section S2 A: the optimal (minimax) all-site utility `kF*_all = sup_T kF_all(T)` over all
channels `T : H^{⊗n} → H^{⊗m}`. -/
def optimalAllSite {d : ℕ} (k : Fin d) (n m : ℕ) (p : Fin d → ℝ) : ℝ :=
  ⨆ T : {T : QAlgorithms.Superop (Wd d n) (Wd d m) // QAlgorithms.IsChannel T},
    worstAllSite k n m p T.1

/-- Section S2 A and Eq. (5): the optimal one-site utility `kF*_one = sup_T kF_one(T)` over
channels into `W_{[m]}`. -/
def optimalOneSite {d : ℕ} (k : Fin d) (n m : ℕ) (p : Fin d → ℝ) : ℝ :=
  ⨆ T : {T : QAlgorithms.Superop (Wd d n) (Wd d m) //
      QAlgorithms.IsChannel T ∧ IsSymmetricOutput T},
    worstOneSite k n m p T.1

end GeneralQPA


