-- Prove2me | Definitions.hex_f5.hex_5b.Def_ApproxDegradable_Degradable
-- name    : ApproxDegradable_Degradable
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:35:02.651661+00:00
-- url     : https://prove2.me/theorems/f55b5fe8-04e8-585e-9268-26f7de467f65
-- title:
--   Degradable, anti-degradable (Def. 2.1), $\varepsilon$-degradable (Def. 3.1), $\varepsilon$-anti-degradable (Def. 3.7), $\varepsilon$-close-(anti-)degradable (Defs. A.1, A.3)
-- statement:
--   Let $\Phi:A\to B$ have the complementary channel $\Phi^c:A\to E$. The diamond norm is unhalved (p. 2): $\|\Theta\|_\diamond=\max_{\rho\in D(A\otimes A)}\|(\Theta\otimes I_A)(\rho)\|_{\mathrm{tr}}$.
--
--   - **Degradable** (Def. 2.1): $\Phi^c=\Xi\circ\Phi$ for a channel $\Xi:B\to E$. **Anti-degradable**: $\Phi=\Theta\circ\Phi^c$ for a channel $\Theta:E\to B$.
--   - **$\varepsilon$-degradable** (Def. 3.1): $\|\Phi^c-\Xi\circ\Phi\|_\diamond\le\varepsilon$ for a channel $\Xi:B\to E$.
--   - **$\varepsilon$-anti-degradable** (Def. 3.7): $\|\Phi-\Xi\circ\Phi^c\|_\diamond\le\varepsilon$ for a channel $\Xi:E\to B$.
--   - **$\varepsilon$-close-degradable** (Def. A.1): $\|\Phi-\Psi\|_\diamond\le\varepsilon$ for a degradable $\Psi:A\to B$. **$\varepsilon$-close-anti-degradable** (Def. A.3): $\|\Phi-\Xi\|_\diamond\le\varepsilon$ for an anti-degradable $\Xi:A\to B$.
--
--   **Formalization Note** Equalities of channels are equalities of the maps on all operators. $\Phi^c$ is the complement of the dilation carried by the Kraus family; degradability, anti-degradability and $\varepsilon$-(anti-)degradability do not depend on that choice (two complements differ by an isometry or a channel on the environment, which the degrading channel can absorb; the diamond norm is contractive under channels). The diamond norm is the published `WildeQIT.diamondNorm` (unhalved; a supremum over all reference dimensions, equal to the paper's $|A|$-dimensional reference for differences of channels). `WildeQIT.QErasure.IsAntidegradable` (690ed13c, public_requested) is an equivalent notion stated with Wilde's `complementaryApply`; it is not reused because the diamond-norm definitions here need the complement as a channel (`complChannel`), and mixing two complement constructions would make the definitions incoherent.
-- source:
--   D. Sutter, V. B. Scholz, A. Winter, R. Renner, Approximate Degradable Quantum Channels, arXiv:1412.0980v3, Definition 2.1 (p. 3), Definition 3.1 (p. 5), Definition 3.7 (p. 11), Definition A.1 (p. 17), Definition A.3 (p. 18)

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_93.hex_a5.Def_WildeQIT_diamondNorm
import Definitions.hex_fd.hex_e2.Def_ApproxDegradable_Channels

/-!
Sutter, Scholz, Winter, Renner, *Approximate Degradable Quantum Channels*, arXiv:1412.0980v3:
Definition 2.1 (p. 3), Definition 3.1 (p. 5), Definition 3.7 (p. 11), Definition A.1 (p. 17),
Definition A.3 (p. 18).

The diamond norm is the published `WildeQIT.diamondNorm N M` = `‖N − M‖⋄`, the supremum over all
reference dimensions of the trace norm `‖(id ⊗ N)(ρ) − (id ⊗ M)(ρ)‖₁` over density operators. It
is unhalved, as the paper's `‖Φ‖⋄ := ‖Φ ⊗ I_A‖tr = max_{ρ ∈ D(A ⊗ A)} ‖(Φ ⊗ I_A)(ρ)‖tr` (p. 2);
for a difference of channels the two agree (a reference of dimension `|A|` attains the supremum),
and distances between channels lie in `[0, 2]`.
-/

open Matrix

namespace ApproxDegradable

/-- Definition 2.1: `Φ` is degradable if there is a channel `Ξ : S(B) → S(E)` with `Φc = Ξ ∘ Φ`
(equality of maps). `Φc` is the complement of the dilation carried by `N`; degradability does not
depend on that choice. -/
def IsDegradable {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (N : WildeQIT.QChannel a b) : Prop :=
  ∃ Θ : WildeQIT.QChannel b N.ι, ∀ ρ : Matrix a a ℂ,
    (complChannel N).apply ρ = (compChannel Θ N).apply ρ

open Classical in
/-- Definition 2.1: `Φ` is anti-degradable if there is a channel `Θ : S(E) → S(B)` with
`Φ = Θ ∘ Φc`. -/
def IsAntiDegradable {a b : Type} [Fintype a] [Fintype b] [DecidableEq a]
    (N : WildeQIT.QChannel a b) : Prop :=
  ∃ Θ : WildeQIT.QChannel N.ι b, ∀ ρ : Matrix a a ℂ,
    N.apply ρ = (compChannel Θ (complChannel N)).apply ρ

open Classical in
/-- Definition 3.1: `Φ` is `ε`-degradable if there is a channel `Ξ : S(B) → S(E)` with
`‖Φc − Ξ ∘ Φ‖⋄ ≤ ε` (unhalved diamond norm). -/
def IsEpsDegradable {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (ε : ℝ) (N : WildeQIT.QChannel a b) : Prop :=
  ∃ Ξ : WildeQIT.QChannel b N.ι, WildeQIT.diamondNorm (complChannel N) (compChannel Ξ N) ≤ ε

open Classical in
/-- Definition 3.7: `Φ` is `ε`-anti-degradable if there is a channel `Ξ : S(E) → S(B)` with
`‖Φ − Ξ ∘ Φc‖⋄ ≤ ε`. -/
def IsEpsAntiDegradable {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (ε : ℝ) (N : WildeQIT.QChannel a b) : Prop :=
  ∃ Ξ : WildeQIT.QChannel N.ι b,
    WildeQIT.diamondNorm N (compChannel Ξ (complChannel N)) ≤ ε

/-- Definition A.1: `Φ` is `ε`-close-degradable if there is a degradable channel
`Ψ : S(A) → S(B)` with `‖Φ − Ψ‖⋄ ≤ ε`. -/
def IsEpsCloseDegradable {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (ε : ℝ) (N : WildeQIT.QChannel a b) : Prop :=
  ∃ Ψ : WildeQIT.QChannel a b, IsDegradable Ψ ∧ WildeQIT.diamondNorm N Ψ ≤ ε

/-- Definition A.3: `Φ` is `ε`-close-anti-degradable if there is an anti-degradable channel
`Ξ : S(A) → S(B)` with `‖Φ − Ξ‖⋄ ≤ ε`. -/
def IsEpsCloseAntiDegradable {a b : Type} [Fintype a] [Fintype b] [DecidableEq a]
    [DecidableEq b] (ε : ℝ) (N : WildeQIT.QChannel a b) : Prop :=
  ∃ Ξ : WildeQIT.QChannel a b, IsAntiDegradable Ξ ∧ WildeQIT.diamondNorm N Ξ ≤ ε

end ApproxDegradable


