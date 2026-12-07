-- Prove2me | Definitions.hex_b0.hex_ab.Def_CoherentQLDPC_Channels
-- name    : CoherentQLDPC_Channels
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:21:02.17312+00:00
-- url     : https://prove2.me/theorems/b0abf964-f66f-5ba9-8f65-b1c46ea3e7e5
-- title:
--   Encoding, syndrome measurement $\mathcal M$, optimal recovery error $\varepsilon^\star$, complementary channel $Q_U$, $Q_{\rm syn}$ and the depolarizing channel $D_A$
-- statement:
--   Maps send operators on one finite-dimensional system to operators on another; $\mathrm{Ad}_K(X)=KXK^\dagger$. A map $R$ is **CPTP** when $R(X)=\sum_iK_iXK_i^\dagger$ with $\sum_iK_i^\dagger K_i=I$. The diamond norm is the published one, $\|\Phi\|_\diamond=\sup_{\|Z\|_1\le1}\|(\mathrm{id}\otimes\Phi)(Z)\|_1$, defined for every map.
--
--   For a stabilizer code with encoding $V$:
--
--   1. the **encoding channel** is $\mathcal E=\mathrm{Ad}_V$;
--   2. the **syndrome measurement** outputs a classical register $S$ with basis $\Sigma$ and the post-measurement state,
--   $$\mathcal M(Y)=\sum_{s\in\Sigma}|s\rangle\langle s|_S\otimes\Pi_sY\Pi_s;$$
--   3. for a physical unitary $U$, $\mathcal N_U=\mathcal M\circ\mathrm{Ad}_U\circ\mathcal E$;
--   4. the **optimal recovery error** of a channel $\mathcal N:L(A)\to L(S\otimes P)$ is
--   $$\varepsilon^\star(\mathcal N)=\inf_{R}\tfrac12\|R\circ\mathcal N-\mathrm{id}_A\|_\diamond,$$
--   the infimum over CPTP $R:L(S\otimes P)\to L(A)$;
--   5. the **complementary channel** is $Q_U(X)=\sum_s\mathrm{Tr}(K_s^\dagger K_sX)|s\rangle\langle s|$ with $K_s=\Pi_sUV$, and the **syndrome channel** is $Q_{\rm syn}(Y)=\sum_s\mathrm{Tr}(\Pi_sY)|s\rangle\langle s|$;
--   6. $\tau_A=I_A/\dim A$ and the **completely depolarizing channel** is $D_A(X)=\mathrm{Tr}(X)\tau_A$.
--
--   **Formalization Note** Operators on $S\otimes P$ are matrices indexed by $\Sigma\times\{0,1\}^n$. Logical errors and diamond norms take values in $[0,\infty]$.
-- source:
--   Han, Zhao, Xu, Wang, Liu, Coherent error threshold for quantum LDPC codes, arXiv:2609.20537v1, eqs. (1), (A22)–(A23), (B1), (B7), (B8), (B26), pp. 3, 8, 9, 11

import Mathlib
import Definitions.hex_fb.hex_fe.Def_CoherentQLDPC_Code
import Definitions.hex_d2.hex_f3.Def_RandomDimReduction_Channel_Diamond

set_option autoImplicit false

open Matrix
open scoped ENNReal Kronecker

/-!
# Channels of the code-capacity setting: encoding, syndrome measurement, optimal recovery error,
# the complementary channel and the completely depolarizing channel

Han, Zhao, Xu, Wang, Liu, *Coherent error threshold for quantum LDPC codes*, arXiv:2609.20537v1:
measurement channel `M` (eq. (A22), p. 8), `N_U = M ∘ Ad_U ∘ E` (eq. (A23), p. 8), the optimal
recovery error `ε⋆` (eq. (1), p. 3; eq. (B1), p. 8), `Q_U` (eq. (B7)), `τ_A`, `D_A` (eq. (B8)),
`Q_syn` (eq. (B26)), pp. 9–11.

**Formalization Note.** A (super)map from operators on `a` to operators on `b` is a function
`Matrix a a ℂ → Matrix b b ℂ`; the maps of the paper are linear, and the diamond norm is the
published `RandomDimReduction.Channel.diamond` (unhalved, reference system of the input dimension,
valued in `ℝ≥0∞`), which is defined for every map, not only channels. CPTP maps are those with a
Kraus representation `R(X) = Σ_i K_i X K_i†`, `Σ_i K_i†K_i = I`. The syndrome register `S` has
orthonormal basis `Σ` (the valid syndromes), so operators on `S ⊗ P` are matrices indexed by
`Σ × (Fin n → Fin 2)`, and `|s⟩⟨s| ⊗ Y` is the Kronecker product. The optimal recovery error is the
infimum, over CPTP recoveries `R : L(S ⊗ P) → L(A)`, of `½‖R ∘ N − id_A‖_⋄`, valued in `ℝ≥0∞`.
-/

namespace CoherentQLDPC

attribute [local instance] Classical.propDecidable

/-- A map from operators on `a` to operators on `b`. -/
abbrev Map (a b : Type) : Type := Matrix a a ℂ → Matrix b b ℂ

/-- The logical basis strings `Fin k → Fin 2` of `A = ℂ^{2^k}`. -/
abbrev Lq (k : ℕ) : Type := Fin k → Fin 2

/-- Conjugation `Ad_K(X) = K X K†`. -/
def Ad {a b : Type} [Fintype a] (K : Matrix b a ℂ) : Map a b := fun X => K * X * Kᴴ

/-- `R` is **completely positive and trace preserving**: it has a finite Kraus representation
`R(X) = Σ_i K_i X K_i†` with `Σ_i K_i† K_i = I`. -/
def IsCPTP {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] (R : Map a b) : Prop :=
  ∃ (r : ℕ) (K : Fin r → Matrix b a ℂ), (∑ i, (K i)ᴴ * K i) = 1 ∧
    ∀ X, R X = ∑ i, K i * X * (K i)ᴴ

/-- The diamond norm `‖Φ‖_⋄ = sup_{‖Z‖₁ ≤ 1} ‖(id ⊗ Φ)(Z)‖₁` of a map (published
`RandomDimReduction.Channel.diamond`, valued in `ℝ≥0∞`). -/
noncomputable abbrev dnorm {a b : Type} [Fintype a] [Fintype b] (Φ : Map a b) : ℝ≥0∞ :=
  RandomDimReduction.Channel.diamond Φ

namespace StabilizerCode

variable {n : ℕ} (C : StabilizerCode n)

/-- The operator `|s⟩⟨s|_S ⊗ Y` on `S ⊗ P`. -/
noncomputable def blockOp (s : C.Syn) (Y : QOp n) : Matrix (C.Syn × Qb n) (C.Syn × Qb n) ℂ :=
  Matrix.single s s (1 : ℂ) ⊗ₖ Y

/-- The syndrome **measurement channel** `M(Y) = Σ_{s ∈ Σ} |s⟩⟨s|_S ⊗ Π_s Y Π_s`
(eq. (A22)). -/
noncomputable def measure : Map (Qb n) (C.Syn × Qb n) :=
  fun Y => ∑ s, C.blockOp s (C.proj s * Y * C.proj s)

/-- The **encoding channel** `E = Ad_V`. -/
noncomputable def encode : Map (Lq C.k) (Qb n) := Ad C.V

/-- `N_U = M ∘ Ad_U ∘ E` for a physical unitary (or any operator) `U` (eq. (A23)). -/
noncomputable def channelU (U : QOp n) : Map (Lq C.k) (C.Syn × Qb n) :=
  C.measure ∘ Ad U ∘ C.encode

/-- The **optimal recovery error** of a channel `N : L(A) → L(S ⊗ P)`:
`ε⋆(N) = inf_R ½ ‖R ∘ N − id_A‖_⋄`, the infimum over CPTP maps `R : L(S ⊗ P) → L(A)`
(eq. (1), eq. (B1)). -/
noncomputable def optErr (N : Map (Lq C.k) (C.Syn × Qb n)) : ℝ≥0∞ :=
  ⨅ (R : Map (C.Syn × Qb n) (Lq C.k)) (_ : IsCPTP R), dnorm (R ∘ N - id) / 2

/-- The **syndrome channel** `Q_syn(Y) = Σ_s Tr(Π_s Y) |s⟩⟨s|` (eq. (B26)). -/
noncomputable def synChannel : Map (Qb n) C.Syn :=
  fun Y => Matrix.diagonal fun s => (C.proj s * Y).trace

/-- The **complementary channel** `Q_U(X) = Σ_s Tr(K_s† K_s X) |s⟩⟨s|_E`, `K_s = Π_s U V`
(eq. (B7)). -/
noncomputable def complementary (U : QOp n) : Map (Lq C.k) C.Syn :=
  fun X => Matrix.diagonal fun s =>
    ((C.proj s * U * C.V)ᴴ * (C.proj s * U * C.V) * X).trace

end StabilizerCode

/-- The maximally mixed state `τ_A = I_A / dim A` (eq. (B8)). -/
noncomputable def tau (a : Type) [Fintype a] [DecidableEq a] : Matrix a a ℂ :=
  ((Fintype.card a : ℂ)⁻¹) • (1 : Matrix a a ℂ)

/-- The **completely depolarizing channel** `D_A(X) = Tr(X) τ_A` (eq. (B8)). -/
noncomputable def depol (a : Type) [Fintype a] [DecidableEq a] : Map a a :=
  fun X => X.trace • tau a

end CoherentQLDPC


