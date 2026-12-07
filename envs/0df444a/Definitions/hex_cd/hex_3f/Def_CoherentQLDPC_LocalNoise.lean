-- Prove2me | Definitions.hex_cd.hex_3f.Def_CoherentQLDPC_LocalNoise
-- name    : CoherentQLDPC_LocalNoise
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:22:49.737316+00:00
-- url     : https://prove2.me/theorems/cd3fc08b-7c3d-5729-86fa-bdc324ff97a2
-- title:
--   Local CPTP noise $\Phi$ and its optimal recovery error $\varepsilon^\star_n(\Phi,p)$
-- statement:
--   A **local CPTP noise** of depth $D$ and support bound $r$ has the layer structure of a local coherent error: locations $\alpha=(t,a)$ with nonempty supports $S_\alpha$, $|S_\alpha|\le r$, pairwise disjoint within a layer. Each location carries a CPTP map $\Phi_\alpha$ on the qubits of $S_\alpha$, and
--   $$\Phi=\Phi_D\circ\cdots\circ\Phi_1,\qquad\Phi_t=\bigotimes_{a\in A_t}\Phi_{t,a},$$
--   with the identity on untouched qubits. The **strength** condition with parameter $p$ is
--   $$\tfrac12\|\Phi_\alpha-\mathrm{id}_{S_\alpha}\|_\diamond\le p\qquad\text{for every }\alpha.$$
--   With $\mathcal N_\Phi=\mathcal M\circ\Phi\circ\mathcal E$, the optimal recovery error is $\varepsilon^\star_n(\Phi,p)=\varepsilon^\star(\mathcal N_\Phi)$; the recovery acts on $S\otimes P$ and has no access to the noise environments.
--
--   **Formalization Note** $\Phi_\alpha\otimes\mathrm{id}$ is applied blockwise on the qubits outside $S_\alpha$; the maps of one layer act on disjoint qubits and are composed in gate order.
-- source:
--   Han, Zhao, Xu, Wang, Liu, Coherent error threshold for quantum LDPC codes, arXiv:2609.20537v1, Appendix B 8, eqs. (B74)–(B75), p. 14

import Mathlib
import Definitions.hex_b1.hex_5c.Def_CoherentQLDPC_Noise

set_option autoImplicit false

open Matrix
open scoped ENNReal

/-!
# Local CPTP noise and its optimal recovery error

Han, Zhao, Xu, Wang, Liu, *Coherent error threshold for quantum LDPC codes*, arXiv:2609.20537v1,
Appendix B 8, eqs. (B74)–(B75) and the definition of `ε⋆_n(Φ, p)` (p. 14).

**Formalization Note.** The noise has the layer structure of a local coherent error (designated
supports `S_α`, nonempty, `|S_α| ≤ r`, pairwise disjoint within a layer); each location carries a
CPTP map `Φ_α` on the qubits of `S_α`, acting as `Φ_α ⊗ id` on `(ℂ²)^{⊗n}`, and
`Φ = Φ_D ∘ ⋯ ∘ Φ_1`, `Φ_t = ⊗_a Φ_{t,a}` (the maps of one layer act on disjoint qubits, so they are
composed in gate order). The strength condition `½‖Φ_α − id_{S_α}‖_⋄ ≤ p` (eq. (B75)) uses the
diamond norm on the qubits of `S_α`. The recovery acts on `S ⊗ P` only: it has no access to the
noise environments.
-/

namespace CoherentQLDPC

attribute [local instance] Classical.propDecidable

/-- The basis string equal to `a` on `S` and to `x` outside `S`. -/
def merge {n : ℕ} (S : Finset (Fin n)) (a : ↥S → Fin 2) (x : Qb n) : Qb n :=
  fun i => if h : i ∈ S then a ⟨i, h⟩ else x i

/-- The map `φ ⊗ id_{S^c}` on `n` qubits of a map `φ` on the qubits of `S`. -/
noncomputable def localExtend {n : ℕ} (S : Finset (Fin n)) (φ : Map (↥S → Fin 2) (↥S → Fin 2)) :
    Map (Qb n) (Qb n) :=
  fun Y => Matrix.of fun x y =>
    φ (Matrix.of fun a b => Y (merge S a x) (merge S b y)) (restr S x) (restr S y)

/-- A **local CPTP noise** of depth `D` and support bound `r` on `n` qubits (eq. (B74)). -/
structure LocalNoise (n D r : ℕ) where
  /-- Number of noisy gates in each layer. -/
  size : Fin D → ℕ
  /-- Designated support `S_α` of each location. -/
  supp : Loc size → Finset (Fin n)
  /-- The CPTP map `Φ_α` on the qubits of `S_α`. -/
  chan : (α : Loc size) → Map (↥(supp α) → Fin 2) (↥(supp α) → Fin 2)
  supp_nonempty : ∀ α, (supp α).Nonempty
  supp_card : ∀ α, (supp α).card ≤ r
  supp_disjoint : ∀ (t : Fin D) (a b : Fin (size t)), a ≠ b → Disjoint (supp ⟨t, a⟩) (supp ⟨t, b⟩)
  chan_cptp : ∀ α, IsCPTP (chan α)

namespace LocalNoise

variable {n D r : ℕ} (Φ : LocalNoise n D r)

/-- The noise channel `Φ = Φ_D ∘ ⋯ ∘ Φ_1` on `(ℂ²)^{⊗n}` (eq. (B74)). -/
noncomputable def channel : Map (Qb n) (Qb n) :=
  (locList Φ.size).foldl (fun acc α => localExtend (Φ.supp α) (Φ.chan α) ∘ acc) id

/-- The local noise strength bound `½‖Φ_α − id_{S_α}‖_⋄ ≤ p` for every location (eq. (B75)). -/
def StrengthLE (p : ℝ) : Prop :=
  ∀ α, dnorm (Φ.chan α - id) ≤ ENNReal.ofReal (2 * p)

end LocalNoise

/-- `ε⋆_n(Φ, p)`: the optimal recovery error of `N_Φ = M ∘ Φ ∘ E` (p. 14). -/
noncomputable def optErrCPTP {n D r : ℕ} (C : StabilizerCode n) (Φ : LocalNoise n D r) : ℝ≥0∞ :=
  C.optErr (C.measure ∘ Φ.channel ∘ C.encode)

end CoherentQLDPC


