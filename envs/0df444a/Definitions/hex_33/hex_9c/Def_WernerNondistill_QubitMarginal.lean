-- Prove2me | Definitions.hex_33.hex_9c.Def_WernerNondistill_QubitMarginal
-- name    : WernerNondistill_QubitMarginal
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:43:04.784807+00:00
-- url     : https://prove2.me/theorems/339c1e39-2851-5383-a7e8-e629b890618d
-- title:
--   Admissible $\psi$ (maximally mixed qubit marginal), $\rho_{JQ}\otimes I_{J^c}$, $H_k(\psi)$, the data $C,\psi,\delta$ of (25), and $H_\psi$ of (54)
-- statement:
--   Let $Q=\mathbb C^2$ with standard basis $q_1,q_2$.
--
--   - $\psi\in X\otimes Q$ is **admissible** if it is a unit vector with $\rho_Q=\mathrm{Tr}_X|\psi\rangle\langle\psi|=\frac12I_Q$ (Eqs. (22), (53)).
--   - For $\psi\in U_1\otimes\cdots\otimes U_k\otimes Q$, $\rho=|\psi\rangle\langle\psi|$ and $J\subseteq[k]$: $\rho_{JQ}=\mathrm{Tr}_{J^c}\rho$, and $\rho_{JQ}\otimes I_{J^c}$ is its canonical subsystem-labelled embedding into $U_1\otimes\cdots\otimes U_k\otimes Q$.
--   - $H_k(\psi)=I+\sum_{\emptyset\ne J\subseteq[k]}2(-\tfrac12)^{|J|}\rho_{JQ}\otimes I_{J^c}$ (23).
--   - For $e_1,e_2\in U_1\otimes\cdots\otimes U_k$ and arbitrary $d_1,d_2$: $C=\sum_{r=1}^2|e_r\rangle\langle d_r|$, $\psi=\frac1{\sqrt2}\sum_re_r\otimes q_r$, $\delta=\sum_rd_r\otimes q_r$ (25); `IsOrthonormalPair e` means $\langle e_r,e_s\rangle=\delta_{rs}$.
--   - For $\psi\in U\otimes V\otimes Q$: $H_\psi=I_{UVQ}+\frac12\rho-\rho_{UQ}\otimes I_V-I_U\otimes\rho_{VQ}$ with $\rho_{UQ}=\mathrm{Tr}_V\rho$, $\rho_{VQ}=\mathrm{Tr}_U\rho$ and identity factors in their natural positions (54).
--
--   **Formalization Note.** Vectors on $X\otimes Q$ are functions on $X\times\mathrm{Fin}\,2$. The entry of $\rho_{JQ}\otimes I_{J^c}$ at $((x,s),(y,t))$ is $[x|_{J^c}=y|_{J^c}]\sum_z\psi((x|_J,z),s)\overline{\psi((y|_J,z),t)}$. The unit-norm condition is kept as printed, although it follows from $\rho_Q=\frac12I_Q$ by taking traces.
-- source:
--   Bharti, Gajjala, Haug, Two-copy nondistillability of Werner states: sharp partial-trace inequalities and finite-copy extensions, arXiv:2607.24479v1, Sec. 3.2, pp. 5–6; Sec. 5, p. 10

import Mathlib
import Definitions.hex_fc.hex_a0.Def_WernerNondistill_MatrixBasics
import Definitions.hex_f4.hex_89.Def_WernerNondistill_QForm

/-!
# Admissible pure states, the marginal operators `ρ_JQ ⊗ I_{J^c}`, `H_k(ψ)`, the data (25), `H_ψ`

Bharti, Gajjala, Haug, arXiv:2607.24479v1, Sec. 3.2, pp. 5–6; Sec. 5, p. 10:

* "Fix `k ≥ 1`. Let `U1, …, Uk` be finite-dimensional Hilbert spaces, let `Q = ℂ²`, and let
  `ψ ∈ U1 ⊗ ⋯ ⊗ Uk ⊗ Q` be a unit vector with `ρ_Q = Tr_{U1⋯Uk} |ψ⟩⟨ψ| = ½ I_Q` (22)."
* "Write `ρ = |ψ⟩⟨ψ|` and `ρ_JQ = Tr_{J^c} ρ`. … Every expression `ρ_JQ ⊗ I_{J^c}` below denotes the
  canonical subsystem-labelled embedding into `U1 ⊗ ⋯ ⊗ Uk ⊗ Q`. Define
  `H_k(ψ) := I + ∑_{∅≠J⊆[k]} 2(−½)^{|J|} ρ_JQ ⊗ I_{J^c}` (23)."
* "Let `e1, e2` be orthonormal in `U1 ⊗ ⋯ ⊗ Uk`, let `d1, d2` be arbitrary, and set
  `C = ∑_{r=1}^2 |e_r⟩⟨d_r|`, `ψ = (1/√2) ∑_r e_r ⊗ q_r`, `δ = ∑_r d_r ⊗ q_r` (25)."
* Proposition 5.1: "`ρ_UQ = Tr_V ρ`, `ρ_VQ = Tr_U ρ`. … `H_ψ := I_UVQ + ½ρ − ρ_UQ ⊗ I_V − I_U ⊗ ρ_VQ`
  (54), where identity factors are placed in their natural tensor positions."

**Encoding.** `Q = ℂ²` has basis `Fin 2` (`q_1, q_2` are the standard basis vectors `0, 1`); a vector
on `X ⊗ Q` is a function `X × Fin 2 → ℂ`. The copies are indexed by a finite type `κ` as in
`Def_WernerNondistill_QForm`. Vectors `|e⟩⟨d|` have entries `e_x conj(d_y)`.
-/

open Matrix

namespace WernerNondistill

/-- The qubit marginal `ρ_Q = Tr_X |ψ⟩⟨ψ|` of `ψ ∈ X ⊗ ℂ²`: `(ρ_Q)_{st} = ∑_x ψ(x,s) conj ψ(x,t)`. -/
def qubitMarginal {X : Type*} [Fintype X] (ψ : X × Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun s t => ∑ x, ψ (x, s) * star (ψ (x, t))

/-- `ψ` is a unit vector with maximally mixed qubit marginal, `ρ_Q = ½ I_Q` (Eq. (22) / (53)). -/
def IsAdmissible {X : Type*} [Fintype X] (ψ : X × Fin 2 → ℂ) : Prop :=
  vecNormSq ψ = 1 ∧ qubitMarginal ψ = (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)

/-- The rank-one projector `ρ = |ψ⟩⟨ψ|`, entries `ψ_a conj(ψ_b)`. -/
def pureProj {X : Type*} (ψ : X → ℂ) : Matrix X X ℂ :=
  Matrix.of fun a b => ψ a * star (ψ b)

section multi

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {ι : κ → Type*} [∀ i, Fintype (ι i)]
  [∀ i, DecidableEq (ι i)]

/-- `ρ_JQ ⊗ I_{J^c}` (canonical subsystem-labelled embedding), with `ρ_JQ = Tr_{J^c} |ψ⟩⟨ψ|`:
the entry at `((x,s),(y,t))` is `[x|_{J^c} = y|_{J^c}] ∑_z ψ((x|_J, z), s) conj ψ((y|_J, z), t)`,
`z` ranging over the configurations of the copies outside `J`. -/
def margEmbed (J : Finset κ) (ψ : (∀ i, ι i) × Fin 2 → ℂ) :
    Matrix ((∀ i, ι i) × Fin 2) ((∀ i, ι i) × Fin 2) ℂ :=
  Matrix.of fun p q =>
    if (fun i : {i // i ∉ J} => p.1 i) = (fun i : {i // i ∉ J} => q.1 i) then
      ∑ z : (∀ i : {i // i ∉ J}, ι i),
        ψ (merge J (fun i => p.1 i) z, p.2) * star (ψ (merge J (fun i => q.1 i) z, q.2))
    else 0

/-- `H_k(ψ) := I + ∑_{∅ ≠ J ⊆ [k]} 2(−½)^{|J|} ρ_JQ ⊗ I_{J^c}` (Eq. (23)). -/
noncomputable def Hk (ψ : (∀ i, ι i) × Fin 2 → ℂ) :
    Matrix ((∀ i, ι i) × Fin 2) ((∀ i, ι i) × Fin 2) ℂ :=
  1 + ∑ J ∈ (Finset.univ : Finset (Finset κ)).filter (fun J => J.Nonempty),
    ((2 * (-1 / 2 : ℝ) ^ J.card : ℝ) : ℂ) • margEmbed J ψ

/-- `e1, e2` are orthonormal: `⟨e_r, e_s⟩ = δ_{rs}` (inner product conjugate-linear in the first
slot). -/
def IsOrthonormalPair {X : Type*} [Fintype X] (e : Fin 2 → X → ℂ) : Prop :=
  ∀ r s : Fin 2, star (e r) ⬝ᵥ e s = if r = s then 1 else 0

/-- `C = ∑_{r=1}^2 |e_r⟩⟨d_r|` of Eq. (25): entries `∑_r e_r(x) conj(d_r(y))`. -/
def contrC {X : Type*} (e d : Fin 2 → X → ℂ) : Matrix X X ℂ :=
  Matrix.of fun x y => ∑ r : Fin 2, e r x * star (d r y)

/-- `ψ = (1/√2) ∑_r e_r ⊗ q_r` of Eq. (25): `ψ(x, s) = e_s(x)/√2`. -/
noncomputable def contrPsi {X : Type*} (e : Fin 2 → X → ℂ) : X × Fin 2 → ℂ :=
  fun p => ((Real.sqrt 2)⁻¹ : ℂ) * e p.2 p.1

/-- `δ = ∑_r d_r ⊗ q_r` of Eq. (25): `δ(x, s) = d_s(x)`. -/
def contrDelta {X : Type*} (d : Fin 2 → X → ℂ) : X × Fin 2 → ℂ :=
  fun p => d p.2 p.1

end multi

section bipartite

variable {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]

/-- `ρ_UQ ⊗ I_V` with `ρ_UQ = Tr_V |ψ⟩⟨ψ|`, identity on `V` in its natural position: the entry at
`(((u,v),s),((u',v'),t))` is `[v = v'] ∑_w ψ((u,w),s) conj ψ((u',w),t)`. -/
def embUQ (ψ : (U × V) × Fin 2 → ℂ) : Matrix ((U × V) × Fin 2) ((U × V) × Fin 2) ℂ :=
  Matrix.of fun p q =>
    if p.1.2 = q.1.2 then ∑ w : V, ψ ((p.1.1, w), p.2) * star (ψ ((q.1.1, w), q.2)) else 0

/-- `I_U ⊗ ρ_VQ` with `ρ_VQ = Tr_U |ψ⟩⟨ψ|`: the entry at `(((u,v),s),((u',v'),t))` is
`[u = u'] ∑_w ψ((w,v),s) conj ψ((w,v'),t)`. -/
def embVQ (ψ : (U × V) × Fin 2 → ℂ) : Matrix ((U × V) × Fin 2) ((U × V) × Fin 2) ℂ :=
  Matrix.of fun p q =>
    if p.1.1 = q.1.1 then ∑ w : U, ψ ((w, p.1.2), p.2) * star (ψ ((w, q.1.2), q.2)) else 0

/-- `H_ψ := I_UVQ + ½ρ − ρ_UQ ⊗ I_V − I_U ⊗ ρ_VQ` (Eq. (54)). -/
noncomputable def Hpsi (ψ : (U × V) × Fin 2 → ℂ) :
    Matrix ((U × V) × Fin 2) ((U × V) × Fin 2) ℂ :=
  1 + (1 / 2 : ℂ) • pureProj ψ - embUQ ψ - embVQ ψ

end bipartite

end WernerNondistill


