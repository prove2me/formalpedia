-- Prove2me | Definitions.hex_e0.hex_9a.Def_SmithSmolinAddExt_Extensions
-- name    : SmithSmolinAddExt_Extensions
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:22:14.760423+00:00
-- url     : https://prove2.me/theorems/e09ad770-2a59-5b8c-a57c-6983a9b1a9eb
-- title:
--   Additive extension (Definition 1) and degradable extension
-- statement:
--   * **Definition 1.** $\mathcal T:A\to B'$ is an **additive extension** of $\mathcal N:A\to B$ if there is a channel $\mathcal R:B'\to B$ with $\mathcal N=\mathcal R\circ\mathcal T$ and $Q(\mathcal T)=Q^{(1)}(\mathcal T)$.
--   * A **degradable extension** is an additive extension that is degradable (Definition 2: some channel $\mathcal D$ with $\mathcal D\circ\mathcal T=\hat{\mathcal T}$). Both conjuncts are kept.
--   * Antidegradability ($\mathcal D\circ\hat{\mathcal N}=\mathcal N$ for some channel $\mathcal D:E\to B$, Section III.B) is the published `WildeQIT.QErasure.IsAntidegradable`.
--
--   **Formalization Note** Degradability is the published `WildeQIT.Degradable.IsDegradable` (canonical complement; the property does not depend on the isometric extension). $\mathcal N=\mathcal R\circ\mathcal T$ is equality of the maps on every operator, equivalent to equality on states by linearity.
-- source:
--   Smith, Smolin, Additive extensions of a quantum channel, arXiv:0712.2471v1, Definition 1, PDF p. 1; Definition 2 and the definition of a degradable extension, PDF p. 2; Section III.B, PDF p. 2

import Mathlib
import Definitions.hex_d0.hex_80.Def_SmithSmolinAddExt_Capacities
import Definitions.hex_56.hex_a3.Def_WildeQIT_Degradable_IsDegradable
import Definitions.hex_69.hex_0e.Def_WildeQIT_QErasure_IsAntidegradable

/-!
Smith, Smolin, *Additive extensions of a quantum channel*, arXiv:0712.2471v1, Definition 1
(PDF p. 1), Definition 2 and the definition of a degradable extension (PDF p. 2).
Antidegradability (Section III.B, PDF p. 2: "there is a channel `D` such that `D ∘ N̂ = N`") is
the published `WildeQIT.QErasure.IsAntidegradable`, imported here.

Degradability is the published `WildeQIT.Degradable.IsDegradable` (some channel `D` with
`D ∘ N = N̂` on every input state, `N̂` the complementary channel of the canonical isometric
extension); this is exactly Definition 2.
-/

open Matrix

namespace SmithSmolinAddExt

open WildeQIT

/-- **Definition 1 (additive extension)** (PDF p. 1): `T : A → B′` is an additive extension of
`N : A → B` if there is a second channel `R : B′ → B` with `N = R ∘ T` and `Q(T) = Q^(1)(T)`.
`N = R ∘ T` is equality of the maps on every operator. -/
def IsAdditiveExtension {a b b' : Type} [Fintype a] [Fintype b] [Fintype b'] [DecidableEq a]
    [DecidableEq b] [DecidableEq b'] (T : QChannel a b') (N : QChannel a b) : Prop :=
  (∃ R : QChannel b' b, ∀ X : Matrix a a ℂ, N.apply X = R.apply (T.apply X)) ∧ Qcap T = Q1 T

/-- **Degradable extension** (PDF p. 2, after Definition 2): "an additive extension of a quantum
channel that is degradable". Both conjuncts are kept, as the paper states them. -/
def IsDegradableExtension {a b b' : Type} [Fintype a] [Fintype b] [Fintype b'] [DecidableEq a]
    [DecidableEq b] [DecidableEq b'] (T : QChannel a b') (N : QChannel a b) : Prop :=
  IsAdditiveExtension T N ∧ WildeQIT.Degradable.IsDegradable T

end SmithSmolinAddExt


