-- Prove2me | Definitions.hex_ea.hex_1e.Def_DistMonogamy_Simulates
-- name    : DistMonogamy_Simulates
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T04:44:53.258876+00:00
-- url     : https://prove2.me/theorems/ea1e2b19-56d2-57bf-839b-f9b4f050bfe2
-- title:
--   Channel simulation: encoders, decoders and the Choi-state simulation error (Preliminaries, Fig. 1)
-- statement:
--   A channel $\mathcal C:A\to B$ **simulates** $\mathcal C':A'\to B'$ if there are a sequence of encoders $\mathcal E_n:A'\to A^{\otimes n}$ and decoders $\mathcal D_n:B^{\otimes n}\to B'$ (arbitrary channels) with
--   $$\lim_{n\to\infty}\tfrac12\big\|J_{\mathcal C'}-J_{\mathcal D_n\circ\mathcal C^{\otimes n}\circ\mathcal E_n}\big\|_1=0,$$
--   $J$ the normalized Choi state. The quantity $\tfrac12\|J_{\mathcal C'}-J_{\mathcal D\circ\Phi\circ\mathcal E}\|_1$ is the **simulation error** of $(\mathcal E,\Phi,\mathcal D)$ for the target $\mathcal C'$. More generally, a sequence of resource channels $\Phi_n:X_n\to Y_n$ simulates $\mathcal C'$ if there are channels $\mathcal E_n:A'\to X_n$, $\mathcal D_n:Y_n\to B'$ whose simulation error tends to $0$; $\mathcal C$ simulates $\mathcal C'$ iff $\Phi_n=\mathcal C^{\otimes n}$ does.
--
--   **Formalization Note** `SimulatesSeq` is the general form, used for the "arbitrary uses" of Corollary 12 (the $n$-th resource is any tensor product of allowed channels); `Simulates C C'` is `SimulatesSeq` with $\Phi_n=\mathcal C^{\otimes n}$ on `Fin n → A`. The index starts at $n=0$ (one-dimensional $A^{\otimes0}$), which does not affect a limit. Encoders and decoders are any CPTP maps; no structure is imposed.
-- source:
--   Ahmed and Smith, arXiv:2607.08591v2, Preliminaries and Fig. 1, p. 2

import Mathlib
import Definitions.hex_60.hex_f6.Def_DistMonogamy_Quantum

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap Filter Topology

/-!
Channel simulation (Ahmed–Smith, arXiv:2607.08591v2, Preliminaries and Fig. 1, p. 2).

`C : A → B` simulates `C' : A' → B'` if there are encoders `E_n : A' → A^{⊗n}` and decoders
`D_n : B^{⊗n} → B'` (arbitrary channels) with
`lim_{n→∞} ½ ‖J_{C'} − J_{D_n ∘ C^{⊗n} ∘ E_n}‖₁ = 0`, `J` the normalized Choi state.
The general form `SimulatesSeq` allows the `n`-th resource to be any channel `Φ_n`
(used for the "arbitrary uses" of Corollary 12); `Simulates` is the case `Φ_n = C^{⊗n}`.
-/

namespace DistMonogamy

/-- The simulation error `½ ‖J_{C'} − J_{D ∘ Φ ∘ E}‖₁` of the encoder `E`, resource `Φ` and
decoder `D` for the target `C'`. -/
noncomputable def simError {A' B' X Y : Type*} [Fintype A'] [DecidableEq A'] [Fintype B']
    [DecidableEq B'] [Fintype X] [Fintype Y] (C' : MatrixMap A' B' ℂ) (E : MatrixMap A' X ℂ)
    (Φ : MatrixMap X Y ℂ) (D : MatrixMap Y B' ℂ) : ℝ :=
  traceDist (choiState C') (choiState (D ∘ₗ Φ ∘ₗ E))

/-- The sequence of resources `Φ_n : X_n → Y_n` simulates the target `C' : A' → B'`: there are
channels `E_n : A' → X_n` and `D_n : Y_n → B'` whose simulation error tends to `0`. -/
def SimulatesSeq {A' B' : Type*} [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B']
    {X Y : ℕ → Type*} [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)] [∀ n, Fintype (Y n)]
    [∀ n, DecidableEq (Y n)] (Φ : ∀ n, MatrixMap (X n) (Y n) ℂ) (C' : MatrixMap A' B' ℂ) : Prop :=
  ∃ (E : ∀ n, MatrixMap A' (X n) ℂ) (D : ∀ n, MatrixMap (Y n) B' ℂ),
    (∀ n, IsChannel (E n)) ∧ (∀ n, IsChannel (D n)) ∧
      Tendsto (fun n => simError C' (E n) (Φ n) (D n)) atTop (𝓝 0)

/-- `C : A → B` simulates `C' : A' → B'` (p. 2): encoders `E_n : A' → A^{⊗n}` and decoders
`D_n : B^{⊗n} → B'` with `½ ‖J_{C'} − J_{D_n ∘ C^{⊗n} ∘ E_n}‖₁ → 0`. -/
def Simulates {A B A' B' : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B'] (C : MatrixMap A B ℂ)
    (C' : MatrixMap A' B' ℂ) : Prop :=
  SimulatesSeq (X := fun n => Fin n → A) (Y := fun n => Fin n → B) (fun n => tensorPow C n) C'

end DistMonogamy


