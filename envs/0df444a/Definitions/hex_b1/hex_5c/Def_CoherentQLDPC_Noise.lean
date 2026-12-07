-- Prove2me | Definitions.hex_b1.hex_5c.Def_CoherentQLDPC_Noise
-- name    : CoherentQLDPC_Noise
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:21:53.877058+00:00
-- url     : https://prove2.me/theorems/b15ce383-89c6-5a26-9983-9db356f87cbc
-- title:
--   Local coherent errors, error maps $F_\alpha$, $F_B$, interaction graph $H$, $T_{\rm small}$, $\nu_m$, $T_W(t)$, $N_W[C]$, $\Xi$ and $\chi$
-- statement:
--   A **local coherent error** of depth $D$ and support bound $r$ on $n$ qubits is a circuit
--   $$U=U_D\cdots U_1,\qquad U_t=\prod_{a\in A_t}e^{-i\eta h_{t,a}},$$
--   where each location $\alpha=(t,a)$ has a support $S_\alpha$ of at most $r$ qubits (nonempty, pairwise disjoint within a layer) and a Hermitian generator $h_\alpha$ supported on $S_\alpha$ with $\|h_\alpha\|\le1$; $\eta\in\mathbb R$ is the common angle and $u_\alpha=e^{-i\eta h_\alpha}$. Let $\Lambda$ be the set of locations.
--
--   1. $F_\alpha=\mathrm{Ad}_{u_\alpha}-\mathrm{id}$, and $F_B$ is the composition of the $F_\alpha$, $\alpha\in B$, in circuit order ($F_\varnothing=\mathrm{id}$), so that $\mathrm{Ad}_U=\sum_{B\subseteq\Lambda}F_B$.
--   2. Given a graph $\Gamma$ on the qubits, the **interaction graph** $H$ on $\Lambda$ joins $\alpha\neq\beta$ when some $x\in S_\alpha$, $y\in S_\beta$ have $x=y$ or $x\sim_\Gamma y$; $S_B=\bigcup_{\alpha\in B}S_\alpha$.
--   3. $T_{\rm small}=\sum F_B$ over the $B$ all of whose $H[B]$-components have fewer than $m$ locations.
--   4. $\nu_m(B)$ is the number of components of $H[B]$ with at least $m$ locations, and for $W\subseteq\Lambda$, $0\le t\le1$,
--   $$T_W(t)=\sum_{B\subseteq W}t^{\nu_m(B)}F_B\qquad(0^0=1).$$
--   5. $N_W[C]$ is the closed neighbourhood of $C$ in $H[W]$, and $\Xi=\sum_{C\subseteq\Lambda,\ H[C]\text{ connected},\ |C|\ge m}a^{|C|}$.
--   6. $\varepsilon^\star_n(U,\eta)=\varepsilon^\star(\mathcal M\circ\mathrm{Ad}_U\circ\mathcal E)$ and $\chi=\max\{1,e(D[\ell(w-1)+1]r-1)\}$.
--
--   **Formalization Note** Each location has a designated support $S_\alpha$; the paper's class is the case $S_\alpha=\mathrm{supp}\,h_\alpha$, and the designated support also allows $h_\alpha=0$. Layers may be empty, so depth $D$ means at most $D$ nonempty layers.
-- source:
--   Han, Zhao, Xu, Wang, Liu, Coherent error threshold for quantum LDPC codes, arXiv:2609.20537v1, Sec. II A, p. 2; eqs. (A2), (A20), (B18), (B25), (B41), (9), (B67), pp. 5, 7, 8, 10–12, 14

import Mathlib
import Definitions.hex_b0.hex_ab.Def_CoherentQLDPC_Channels

set_option autoImplicit false

open Matrix
open scoped ENNReal

/-!
# Local coherent errors, their error expansion, interaction graph and cluster interpolation

Han, Zhao, Xu, Wang, Liu, *Coherent error threshold for quantum LDPC codes*, arXiv:2609.20537v1:
local coherent error (Sec. II A, p. 2; eq. (A2), p. 7), locations and supports (eq. (B18), p. 10),
`F_α`, `F_B` (eq. (A20), p. 8), interaction graph `H` and `S_B` (p. 10), `T_small` (eq. (B25),
p. 11), `ν_m`, `T_W(t)`, `N_W[C]` (eqs. (B41)–(B44), p. 12), `Ξ` (eq. (9), p. 5) and the constant
`χ` of Theorem 14 (eq. (B67), p. 14).

**Formalization Note.** A local coherent error of depth `D` and support bound `r` on `n` qubits has
`D` layers; layer `t` has `size t` gates. Each location `α = (t, a)` carries a **designated support**
`S_α`, nonempty with `|S_α| ≤ r`, pairwise disjoint within a layer, and a Hermitian generator `h_α`
with `‖h_α‖ ≤ 1` supported on `S_α`. The paper's class (`1 ≤ |supp h| ≤ r`, `S_α = supp h_α`) is the
special case `S_α = supp h_α`; the designated support also admits `h_α = 0` (needed by
Proposition 4's (A8)). The angle `η` is a separate real parameter: `u_α = e^{−iηh_α}`,
`U_t = ∏_{a} u_{t,a}`, `U = U_D ⋯ U_1`. The interaction graph is built from an arbitrary graph `Γ`
on the qubits (the paper's `Γ` is the check connectivity graph of the code). Maps compose in circuit
order: `F_B` applies the `F_α`, `α ∈ B`, layer by layer, earliest layer first (within a layer the
maps commute). The convention `0^0 = 1` in `T_W(t)` is Lean's.
-/

namespace CoherentQLDPC

attribute [local instance] Classical.propDecidable

/-- The locations `(t, a)` of a layered circuit with `size t` gates in layer `t`. -/
abbrev Loc {D : ℕ} (size : Fin D → ℕ) : Type := Σ t : Fin D, Fin (size t)

/-- The locations in circuit order: layer `0` first, and within a layer by gate index. -/
def locList {D : ℕ} (size : Fin D → ℕ) : List (Loc size) :=
  (List.finRange D).flatMap fun t => (List.finRange (size t)).map fun a => ⟨t, a⟩

/-- The circuit product `G_D ⋯ G_1`, `G_t = ∏_a g_{t,a}`, of gates `g` placed at the locations
(the first layer acts first). -/
def layeredProd {n D : ℕ} {size : Fin D → ℕ} (g : Loc size → QOp n) : QOp n :=
  ((locList size).map g).reverse.prod

/-- A **local coherent error** of depth `D` and support bound `r` on `n` qubits (eq. (A2)), with
designated supports. -/
structure Circuit (n D r : ℕ) where
  /-- Number of gates in each layer. -/
  size : Fin D → ℕ
  /-- Designated support `S_α` of each location. -/
  supp : Loc size → Finset (Fin n)
  /-- Hermitian generator `h_α` of each location. -/
  gen : Loc size → QOp n
  supp_nonempty : ∀ α, (supp α).Nonempty
  supp_card : ∀ α, (supp α).card ≤ r
  supp_disjoint : ∀ (t : Fin D) (a b : Fin (size t)), a ≠ b → Disjoint (supp ⟨t, a⟩) (supp ⟨t, b⟩)
  gen_hermitian : ∀ α, (gen α).IsHermitian
  gen_norm : ∀ α, opNorm (gen α) ≤ 1
  gen_supported : ∀ α, SupportedOn (gen α) (supp α)

namespace Circuit

variable {n D r : ℕ} (c : Circuit n D r)

/-- The gate `u_α = e^{−iηh_α}`. -/
noncomputable def gate (η : ℝ) (α : Loc c.size) : QOp n :=
  NormedSpace.exp ((-(Complex.I * (η : ℂ))) • c.gen α)

/-- The circuit unitary `U = U_D ⋯ U_1`, `U_t = ∏_{a} e^{−iηh_{t,a}}`. -/
noncomputable def unitary (η : ℝ) : QOp n := layeredProd (c.gate η)

/-- The local error map `F_α = Ad_{u_α} − id` (eq. (A20)). -/
noncomputable def F (η : ℝ) (α : Loc c.size) : Map (Qb n) (Qb n) := Ad (c.gate η α) - id

/-- Ordered composition of maps `f_α`, `α ∈ B`, in circuit order (earliest layer first);
`id` for `B = ∅`. -/
def ordComp (f : Loc c.size → Map (Qb n) (Qb n)) (B : Finset (Loc c.size)) :
    Map (Qb n) (Qb n) :=
  ((locList c.size).filter fun α => α ∈ B).foldl (fun acc α => f α ∘ acc) id

/-- `F_B`: the composition of the `F_α`, `α ∈ B`, in circuit order, `F_∅ = id`. -/
noncomputable def FB (η : ℝ) (B : Finset (Loc c.size)) : Map (Qb n) (Qb n) :=
  c.ordComp (c.F η) B

/-- The **interaction graph** `H` on the locations: `α ≠ β` are adjacent when some `x ∈ S_α`,
`y ∈ S_β` satisfy `x = y` or `x ~_Γ y` (p. 10). -/
def interactionGraph (Γ : SimpleGraph (Fin n)) : SimpleGraph (Loc c.size) :=
  SimpleGraph.fromRel fun α β => ∃ x ∈ c.supp α, ∃ y ∈ c.supp β, x = y ∨ Γ.Adj x y

/-- The physical support `S_B = ⋃_{α ∈ B} S_α`. -/
def suppSet (B : Finset (Loc c.size)) : Finset (Fin n) := B.biUnion c.supp

/-- `T_small = Σ F_B` over the `B ⊆ Λ` all of whose `H[B]`-components have fewer than `m`
locations (eq. (B25)). -/
noncomputable def Tsmall (Γ : SimpleGraph (Fin n)) (η : ℝ) (m : ℕ) : Map (Qb n) (Qb n) :=
  ∑ B ∈ (Finset.univ : Finset (Finset (Loc c.size))).filter
      (fun B => AllComponentsSmall (c.interactionGraph Γ) B m), c.FB η B

/-- `ν_m(B)`: the number of connected components of `H[B]` with at least `m` locations (p. 12). -/
noncomputable def nu (Γ : SimpleGraph (Fin n)) (m : ℕ) (B : Finset (Loc c.size)) : ℕ :=
  ((Finset.univ : Finset (Finset (Loc c.size))).filter
    fun K => IsComponentOf (c.interactionGraph Γ) B K ∧ m ≤ K.card).card

/-- The interpolation `T_W(t) = Σ_{B ⊆ W} t^{ν_m(B)} F_B` (eq. (B41)), with `0^0 = 1`. -/
noncomputable def TW (Γ : SimpleGraph (Fin n)) (η : ℝ) (m : ℕ) (W : Finset (Loc c.size)) (t : ℝ) :
    Map (Qb n) (Qb n) :=
  ∑ B ∈ W.powerset, ((t : ℂ) ^ c.nu Γ m B) • c.FB η B

/-- The closed neighbourhood `N_W[C]` of `C` in the induced graph `H[W]`. -/
noncomputable def closedNbhd (Γ : SimpleGraph (Fin n)) (W C : Finset (Loc c.size)) :
    Finset (Loc c.size) :=
  C ∪ W.filter fun β => ∃ α ∈ C, (c.interactionGraph Γ).Adj α β

/-- `Ξ = Σ_{C ⊆ Λ, H[C] connected, |C| ≥ m} a^{|C|}` (eq. (9)). -/
noncomputable def Xi (Γ : SimpleGraph (Fin n)) (m : ℕ) (a : ℝ) : ℝ :=
  ∑ C ∈ (Finset.univ : Finset (Finset (Loc c.size))).filter
      (fun C => IsConnectedSet (c.interactionGraph Γ) C ∧ m ≤ C.card), a ^ C.card

end Circuit

/-- The optimal recovery error `ε⋆_n(U, η) = inf_R ½‖R ∘ M ∘ Ad_U ∘ E − id_A‖_⋄` of the code `C`
under the local coherent error `c` at angle `η` (eq. (1), eq. (B1)). -/
noncomputable def optErrCoherent {n D r : ℕ} (C : StabilizerCode n) (c : Circuit n D r) (η : ℝ) :
    ℝ≥0∞ :=
  C.optErr (C.channelU (c.unitary η))

/-- The constant `χ = max{1, e(D[ℓ(w − 1) + 1]r − 1)}` of Theorem 14 (eq. (B67)). -/
noncomputable def chi (w ℓ D r : ℕ) : ℝ :=
  max 1 (Real.exp 1 * (((D * (ℓ * (w - 1) + 1) * r : ℕ) : ℝ) - 1))

end CoherentQLDPC


