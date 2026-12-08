-- Prove2me | Definitions.hex_7a.hex_4f.Def_WolfBosonicCap_Degradable
-- name    : WolfBosonicCap_Degradable
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:25:39.057116+00:00
-- url     : https://prove2.me/theorems/7a4f3a70-214f-5530-8223-7f18d0293650
-- title:
--   Degradable and anti-degradable channels
-- statement:
--   Let $T(\rho)=\operatorname{tr}_E[V\rho V^\dagger]$ for an isometry $V:\mathcal H_S\to\mathcal H_{S'}\otimes\mathcal H_E$. The **conjugate channel** is $T_c(\rho)=\operatorname{tr}_{S'}[V\rho V^\dagger]$; for a unitary coupling $U$ with an environment in a pure state $\varphi_E$, take $V=U(\cdot\otimes\varphi_E)$.
--
--   1. $T$ is **degradable** if there is a channel $T'$ with $T'\circ T=T_c$ (p. 3).
--   2. $T$ is **anti-degradable** if $T_c$ is degradable, i.e. there is a channel $T''$ with $T''\circ T_c=T$ (p. 4).
--
--   **Formalization Note** Both are stated for some complement obtained from some isometry (published `Complementary`). Complements are related by partial isometries of their environments, so neither property depends on that choice.
-- source:
--   M. M. Wolf, D. Pérez-García, G. Giedke, Quantum Capacities of Bosonic Channels, arXiv:quant-ph/0606132v1, p. 3 (conjugate channel, degradable channels), p. 4 (anti-degradability)

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_17.hex_43.Def_QAlgorithms_Papers_Independent_Frontier18_P01

/-!
# Degradable and anti-degradable channels

Wolf, Pérez-García, Giedke, *Quantum Capacities of Bosonic Channels*, arXiv:quant-ph/0606132v1,
p. 3 (conjugate channel, degradability), p. 4 (anti-degradability: degradability of `T_c`).

A channel `T(ρ) = tr_E[U(ρ ⊗ φ_E)U†]` has the conjugate channel `T_c(ρ) = tr_S[U(ρ ⊗ φ_E)U†]`.
Both are obtained from the isometry `V = U(· ⊗ φ_E)`; the published
`Frontier18.P01.Complementary` states that `T_c` is a complement of `T` from the same isometry
`V : ℓ²(I) → ℓ²(J × E)`.

* `IsDegradable T`: `T` is a channel and there are a complement `T_c` and a channel `T'` with
  `T' ∘ T = T_c` on every state (p. 3).
* `IsAntiDegradable T`: there are a complement `T_c` and a channel `T''` with `T'' ∘ T_c = T`
  (degradability of `T_c`, p. 4).

Complements of a channel are related by partial isometries of their environments
(Stinespring uniqueness), so both properties do not depend on which complement is used.
-/

noncomputable section

open QAlgorithms.Papers.Independent.Dependency50.P33 (State IsTraceClassChannel)
open QAlgorithms.Papers.Independent.Frontier18.P01 (Channel Complementary)

namespace WolfBosonicCap

/-- `T` is degradable: for a conjugate channel `T_c` there is a channel `T'` with `T' ∘ T = T_c`. -/
def IsDegradable {I J : Type} (T : Matrix I I ℂ → Matrix J J ℂ) : Prop :=
  ∃ (hT : IsTraceClassChannel T) (E : Type) (Tc : Channel I E),
    Complementary ⟨T, hT⟩ Tc ∧
      ∃ T' : Channel J E, ∀ ρ : State I, T'.val (T ρ.coefficients) = Tc.val ρ.coefficients

/-- `T` is anti-degradable: a conjugate channel `T_c` is degradable, i.e. there is a channel `T''`
with `T'' ∘ T_c = T`. -/
def IsAntiDegradable {I J : Type} (T : Matrix I I ℂ → Matrix J J ℂ) : Prop :=
  ∃ (hT : IsTraceClassChannel T) (E : Type) (Tc : Channel I E),
    Complementary ⟨T, hT⟩ Tc ∧
      ∃ T'' : Channel E J, ∀ ρ : State I, T''.val (Tc.val ρ.coefficients) = T ρ.coefficients

end WolfBosonicCap


