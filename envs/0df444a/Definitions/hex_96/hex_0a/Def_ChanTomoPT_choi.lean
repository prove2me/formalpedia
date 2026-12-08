-- Prove2me | Definitions.hex_96.hex_0a.Def_ChanTomoPT_choi
-- name    : ChanTomoPT_choi
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T10:40:33.440147+00:00
-- url     : https://prove2.me/theorems/960ab133-da88-5af9-a05f-505205209685
-- title:
--   Choi operator, Choi trace norm distance and diamond norm distance (Eq. (2), Definition 2.4)
-- statement:
--   The Choi operator of a linear map $\mathcal E:L(\mathbb C^{d_1})\to L(\mathbb C^{d_2})$ is $C_{\mathcal E}=(\mathcal E\otimes I)(|I\rangle\!\rangle\langle\!\langle I|)\in L(\mathbb C^{d_2}\otimes\mathbb C^{d_1})$ with the unnormalized $|I\rangle\!\rangle=\sum_i|i\rangle|i\rangle$. The Choi trace norm distance is $\frac1{d_1}\|C_{\mathcal E}-C_{\mathcal F}\|_1$ and the diamond norm distance is $\|\mathcal E-\mathcal F\|_\diamond=\sup_\rho\|(\mathcal E\otimes I_{d_1})(\rho)-(\mathcal F\otimes I_{d_1})(\rho)\|_1$, the supremum over states $\rho$ on $\mathbb C^{d_1}\otimes\mathbb C^{d_1}$.
--
--   **Formalization Note** Output factor first in $C_{\mathcal E}$, as printed. Both distances are defined for all linear maps (estimates need not be channels). The diamond supremum is a real `sSup` of a nonempty bounded set (for $d_1\ge1$). $\|\cdot\|_1$ is the published `WildeQIT.traceNorm`.
-- source:
--   K. Chen, F. Girardi, A. Oufkir, N. Yu, Z. Zhang, Quantum channel tomography: optimal bounds and a Heisenberg-to-classical phase transition, arXiv:2604.17369v2, Eq. (2), p. 13; Definition 2.4, p. 14

import Mathlib
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Definitions.hex_d8.hex_e9.Def_ChanTomoPT_QChan

open Matrix
open scoped ComplexOrder

namespace ChanTomoPT

/-!
# Choi operator, Choi trace norm and diamond norm (Eq. (2), Definition 2.4)

Chen, Girardi, Oufkir, Yu, Zhang, arXiv:2604.17369v2, Eq. (2), p. 13 and Definition 2.4, p. 14.
`‖·‖₁` is the published trace norm `WildeQIT.traceNorm` (`Tr √(M†M)`).
-/

/-- The Choi–Jamiołkowski operator `C_E = (E ⊗ I)(|I⟩⟩⟨⟨I|) ∈ L(ℂ^{d2} ⊗ ℂ^{d1})` with the
unnormalized `|I⟩⟩ = ∑ᵢ |i⟩|i⟩` (Eq. (2), p. 13).

**Formalization Note.** The output factor comes first, as printed: the entry at
`((b, a), (b', a'))` is `⟨b| E(|a⟩⟨a'|) |b'⟩`. Defined for every linear map `E`. -/
noncomputable def choi {A B : Type} [DecidableEq A] (E : Superop A B) :
    Matrix (B × A) (B × A) ℂ :=
  Matrix.of fun p q => E (Matrix.single p.2 q.2 1) p.1 q.1

/-- The Choi trace norm distance `(1/d1) ‖C_E − C_F‖₁` (Definition 2.4, p. 14), `d1 = |A|` the
input dimension. Defined for all linear maps (so it applies to estimates that are not channels). -/
noncomputable def choiDist {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (E F : Superop A B) : ℝ :=
  WildeQIT.traceNorm (choi E - choi F) / Fintype.card A

/-- `(Φ ⊗ I_{d1})(ρ)` for `ρ ∈ L(ℂ^{d1} ⊗ ℂ^{d1})` (reference system of the input dimension):
`Φ` is applied to every block `(⟨a, x| ρ |a', x'⟩)_{a,a'}`. The result is indexed by `B × A`,
output first. -/
def ampR {A B : Type} (Φ : Superop A B) (ρ : Matrix (A × A) (A × A) ℂ) :
    Matrix (B × A) (B × A) ℂ :=
  Matrix.of fun p q => Φ (Matrix.of fun a a' => ρ (a, p.2) (a', q.2)) p.1 q.1

/-- The diamond norm distance
`‖E − F‖_⋄ = sup_ρ ‖(E ⊗ I_{d1})(ρ) − (F ⊗ I_{d1})(ρ)‖₁`, the supremum over all quantum states
`ρ` on `ℂ^{d1} ⊗ ℂ^{d1}` (Definition 2.4, p. 14).

**Formalization Note.** The supremum is the real `sSup` of the set of values; the set is nonempty
(for a nonempty input space) and bounded (the trace norm is continuous and the states form a
compact set), so the `sSup` is the paper's supremum. Defined for all linear maps. -/
noncomputable def diamondDist {A B : Type} [Fintype A] [Fintype B] [DecidableEq A]
    [DecidableEq B] (E F : Superop A B) : ℝ :=
  sSup {t : ℝ | ∃ ρ : Matrix (A × A) (A × A) ℂ, ρ.PosSemidef ∧ ρ.trace = 1 ∧
    t = WildeQIT.traceNorm (ampR (E - F) ρ)}

end ChanTomoPT


