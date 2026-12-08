-- Prove2me | Definitions.hex_27.hex_0c.Def_AmortizedEnt_Twirl
-- name    : AmortizedEnt_Twirl
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:10:11.759541+00:00
-- url     : https://prove2.me/theorems/270c7803-70eb-576e-aa72-5f11f1d76ec4
-- title:
--   One-designs, twirled channels $\mathcal N_G$, the teleportation POVM $E^g_{A'A}$
-- statement:
--   Let $G$ be a finite group with unitary representations $g\mapsto U^g$ on $A$ and $g\mapsto V^g$ on $B$. $\{U^g\}$ is a **one-design** if $\frac1{|G|}\sum_gU^g\rho U^{g\dagger}=\pi_A=I_A/|A|$ for all states $\rho$. The **twirled channel** is $\mathcal N_G(\cdot)=\frac1{|G|}\sum_gV^{g\dagger}\mathcal N(U^g(\cdot)U^{g\dagger})V^g$ (p. 29). The POVM elements of Eq. (B.1) are $E^g_{A'A}=\frac{|A|^2}{|G|}(U^g_{A'})^\dagger\Phi_{A'A}U^g_{A'}$, and the post-measurement operator is $\operatorname{Tr}_{AA'}\{E^g_{A'A}(\rho_{A'}\otimes\omega_{AB})\}$ (B.2). A channel is **$\varepsilon$-covariant** (Definition 27) if $\frac12\|\mathcal N-\mathcal N_G\|_\diamond\le\varepsilon$.
--
--   **Formalization Note** Representations are monoid homomorphisms $G\to U(A)$; $A'\cong A$ is the first factor of $A\times A$.
-- source:
--   E. Kaur, M. M. Wilde, Amortized entanglement of a quantum channel and approximately teleportation-simulable channels, arXiv:1707.07721v3, pp. 28–31 (Appendix B, Eq. (B.1), Definition 27)

import Mathlib
import Definitions.hex_79.hex_71.Def_AmortizedEnt_Basic

open Matrix
open scoped Kronecker

noncomputable section

namespace AmortizedEnt

/-!
# One-designs, twirled channels, the teleportation POVM of Proposition 26

Kaur–Wilde, arXiv:1707.07721v3, Appendix B (pp. 28–31), Eq. (B.1), Definition 27.
A finite group `G` acts by unitary representations `U : G →* U(A)` and `V : G →* U(B)`.
-/

/-- **Covariant channel** (p. 29, [Hol02]): `N_{A→B}` is covariant with respect to
`{(U^g, V^g)}_{g∈G}` if `V^g N(X) V^{g†} = N(U^g X U^{g†})` for all `g ∈ G` (and every operator `X`;
both sides are linear in `X`). -/
def IsCovariant {G A B : Type} [Group G] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (N : WildeQIT.QChannel A B) (U : G →* Matrix.unitaryGroup A ℂ)
    (V : G →* Matrix.unitaryGroup B ℂ) : Prop :=
  ∀ (g : G) (X : Matrix A A ℂ),
    (V g : Matrix B B ℂ) * N.apply X * (V g : Matrix B B ℂ)ᴴ =
      N.apply ((U g : Matrix A A ℂ) * X * (U g : Matrix A A ℂ)ᴴ)

/-- **Unitary one-design** (p. 29): `(1/|G|) ∑_g U^g ρ U^{g†} = π_A = I_A/|A|` for every state
`ρ_A`. -/
def IsOneDesign {G A : Type} [Group G] [Fintype G] [Fintype A] [DecidableEq A]
    (U : G →* Matrix.unitaryGroup A ℂ) : Prop :=
  ∀ ρ : Matrix A A ℂ, WildeQIT.IsDensityOperator ρ →
    ((Fintype.card G : ℂ))⁻¹ • ∑ g, (U g : Matrix A A ℂ) * ρ * (U g : Matrix A A ℂ)ᴴ =
      ((Fintype.card A : ℂ))⁻¹ • (1 : Matrix A A ℂ)

/-- **Twirled channel** (p. 29): `N_G(X) = (1/|G|) ∑_g V^{g†} N(U^g X U^{g†}) V^g`. -/
def twirlMap {G A B : Type} [Group G] [Fintype G] [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B]
    (N : WildeQIT.QChannel A B) (U : G →* Matrix.unitaryGroup A ℂ)
    (V : G →* Matrix.unitaryGroup B ℂ) (X : Matrix A A ℂ) : Matrix B B ℂ :=
  ((Fintype.card G : ℂ))⁻¹ • ∑ g, (V g : Matrix B B ℂ)ᴴ *
    N.apply ((U g : Matrix A A ℂ) * X * (U g : Matrix A A ℂ)ᴴ) * (V g : Matrix B B ℂ)

/-- The POVM element of Eq. (B.1) on `A' × A` (`A' ≅ A`, first factor):
`E^g_{A'A} = (|A|²/|G|) (U^g_{A'})† Φ_{A'A} U^g_{A'}`, `U^g_{A'} = U^g ⊗ I_A`. -/
def telePOVM {G A : Type} [Group G] [Fintype G] [Fintype A] [DecidableEq A]
    (U : G →* Matrix.unitaryGroup A ℂ) (g : G) : Matrix (A × A) (A × A) ℂ :=
  (((Fintype.card A : ℂ)) ^ 2 / (Fintype.card G : ℂ)) •
    (((U g : Matrix A A ℂ) ⊗ₖ (1 : Matrix A A ℂ))ᴴ * maxEntangled A *
      ((U g : Matrix A A ℂ) ⊗ₖ (1 : Matrix A A ℂ)))

/-- The post-measurement operator `Tr_{AA'}{E^g_{A'A}(ρ_{A'} ⊗ ω_{AB})}` of Eq. (B.2): `ρ` on
`A'`, `ω` on `A × B`, the joint operator regrouped on `(A' × A) × B`, multiplied by `E^g ⊗ I_B`,
and `A'A` traced out. -/
def telePost {G A B : Type} [Group G] [Fintype G] [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] (U : G →* Matrix.unitaryGroup A ℂ) (g : G) (ρ : Matrix A A ℂ)
    (ω : Matrix (A × B) (A × B) ℂ) : Matrix B B ℂ :=
  WildeQIT.partialTraceLeft ((telePOVM U g ⊗ₖ (1 : Matrix B B ℂ)) * assocL (ρ ⊗ₖ ω))

end AmortizedEnt


