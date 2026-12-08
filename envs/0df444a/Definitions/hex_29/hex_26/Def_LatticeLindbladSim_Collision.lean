-- Prove2me | Definitions.hex_29.hex_26.Def_LatticeLindbladSim_Collision
-- name    : LatticeLindbladSim_Collision
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:23:38.206941+00:00
-- url     : https://prove2.me/theorems/292649ee-0621-5622-8d97-dd2aaac2f258
-- title:
--   The collision model Ê (Eqs. (47)–(51)), the blocks R^(δ)_{a,b}(L) of Lemma 3.11 and excitation projectors (§3.4–3.5.1)
-- statement:
--   `tracedFin W e₀ X` $=\mathrm{tr}_E[W(X\otimes|e_0\rangle\langle e_0|)W^\dagger]$ for a finite environment. `lowerQ a` is the lowering operator $|0\rangle\langle1|$ on qubit $a$; `coupling L a` $=L\otimes\sigma_a^\dagger+L^\dagger\otimes\sigma_a$. `Stages.bins` are the time bins visited by the stages; `collU St D δ` is $\hat U=\hat U_M\cdots\hat U_1$ of Eqs. (47)–(50), with one ancilla qubit $\sigma_{\alpha,e}[j]$ per jump and visited bin, forward bins $\hat U_i[j]=[\prod_{e\text{ even}}(e^{-i\delta h_e}\prod_\alpha e^{-i\sqrt\delta(\sigma^\dagger_{\alpha,e}[j]L_{\alpha,e}+h.c.)})][\prod_{e\text{ odd}}(\cdots)]$ (Eq. (48)), backward bins with the odd edges first and all signs flipped (Eq. (49)), jump factors in increasing $\alpha$ from left to right, bins in the order of Eq. (47c); `collChannel` is $\hat{\mathcal E}$ (Eq. (51)). `hhklStages n l T₀` are the three stages of $U^{(l)}$ with $T_0$ bins (Lemma 3.10). `Rblk δ L a b` are the blocks of Lemma 3.11, Eq. (55), by continuous functional calculus ($\mathrm{sinc}\,0=1$). `numExc` counts ancillas in $|1\rangle$ and `excProj m` $=\Pi^{\le m}$.
-- source:
--   arXiv:2609.36203v1, Section 3.4, Eqs. (47)–(51), pp. 13–14; Lemma 3.11, Eq. (55), p. 16; Lemma 3.13, p. 17

import Mathlib
import Definitions.hex_6a.hex_12.Def_LatticeLindbladSim_Model
import Definitions.hex_f0.hex_9c.Def_LatticeLindbladSim_Dilation

/-!
# The collision model

Definitions for arXiv:2609.36203v1, Sections 3.4–3.5.1 (pp. 12–17).

* `tracedFin W e₀ X = tr_E[W (X ⊗ |e₀⟩⟨e₀|) W†]` for a finite environment.
* `lowerQ a` — the lowering operator `σ = |0⟩⟨1|` of qubit `a` of a register of qubits;
  `coupling L a = L ⊗ σ_a† + L† ⊗ σ_a` (`σ†L + h.c.` of Eqs. (48), (70); `V` of Lemma 3.11).
* `Stages.bins` — the time bins `j` visited by the stages; `collU St D δ` is the collision
  unitary `Û = Û_M ⋯ Û_1` of Eqs. (47)–(50), with one ancilla qubit `σ_{α,e}[j]` per jump `(e, α)`
  and bin `j` (shared by every stage that visits bin `j`), and `collChannel` is `Ê` (Eq. (51)).
  Forward bins use Eq. (48), backward bins Eq. (49); inside an edge the jump factors are
  multiplied in increasing `α` from left to right; the even (resp. odd) edges commute.
* `Rblk δ L a b` — the blocks `R^(δ)_{a,b}(L)` of Lemma 3.11 (Eq. (55)), by continuous functional
  calculus of `L†L`, `LL†` (`sinc 0 = 1`).
* `hhklStages n l T₀` — the three stages of `U^(l)` (Lemma 3.10).
* `numExc`, `excProj m` — the number of ancillas in `|1⟩` and the projector `Π^{≤m}`
  (Lemma 3.13).
-/

set_option autoImplicit false

noncomputable section

open Matrix
open scoped Matrix ComplexConjugate Kronecker

namespace LatticeLindbladSim

attribute [local instance] Classical.propDecidable

/-- `tr_E[W (X ⊗ |e₀⟩⟨e₀|) W†]` for a finite environment `E`. -/
def tracedFin {ι E : Type} [Fintype ι] [Fintype E] (W : Op (ι × E)) (e₀ : E) (X : Op ι) : Op ι :=
  fun i j => ∑ c, ∑ k, ∑ l, W (i, c) (k, e₀) * X k l * conj (W (j, c) (l, e₀))

/-- The lowering operator `|0⟩⟨1|` on qubit `a` of the register `α → Fin 2`. -/
def lowerQ {α : Type} [Fintype α] (a : α) : Op (α → Fin 2) :=
  fun c c' => if c a = 0 ∧ c' a = 1 ∧ ∀ b, b ≠ a → c b = c' b then 1 else 0

/-- `L ⊗ σ_a† + L† ⊗ σ_a`. -/
def coupling {ι α : Type} [Fintype ι] [Fintype α] (L : Op ι) (a : α) : Op (ι × (α → Fin 2)) :=
  L ⊗ₖ (lowerQ a)ᴴ + Lᴴ ⊗ₖ lowerQ a

/-- The bins visited by the stages: `⋃_i (min(n_i, m_i) : max(n_i, m_i)]`. -/
def Stages.bins {n : ℕ} (St : Stages n) : Finset ℤ :=
  Finset.univ.biUnion fun i => Finset.Ioc (min (St.nT i) (St.mT i)) (max (St.nT i) (St.mT i))

/-- Collision-model ancillas: one qubit per jump `(e, α)` and visited bin `j`. -/
abbrev CollAnc (n d : ℕ) (W : Finset ℤ) := Fin n × Fin (d ^ 4 - 1) × W

/-- The collision unitary `Û = Û_M ⋯ Û_1` of Eqs. (47)–(50) for time step `δ`. For a forward
bin `j` of stage `i` (Eq. (48)),
`Û_i[j] = [∏_{e ∈ A_i even} (e^{−iδh_e} ∏_α e^{−i√δ(σ†_{α,e}[j] L_{α,e} + h.c.)})]
          [∏_{e ∈ A_i odd} (e^{−iδh_e} ∏_α e^{−i√δ(σ†_{α,e}[j] L_{α,e} + h.c.)})]`,
for a backward bin (Eq. (49)) the odd edges come first and every exponent changes sign. -/
def collU {n d : ℕ} (St : Stages n) (D : LindbladData n d) (δ : ℝ) :
    Op (Sys (n + 1) d × (CollAnc n d St.bins → Fin 2)) :=
  let W := St.bins
  let edgeFactor (sgn : ℂ) (x : Fin n) (j : ℤ) : Op (Sys (n + 1) d × (CollAnc n d W → Fin 2)) :=
    if hj : j ∈ W then
      NormedSpace.exp ((sgn * (-Complex.I) * (δ : ℂ)) • (embedEdge x (D.h x) ⊗ₖ (1 : Op (CollAnc n d W → Fin 2)))) *
        (List.ofFn fun α : Fin (d ^ 4 - 1) =>
          NormedSpace.exp ((sgn * (-Complex.I) * (Real.sqrt δ : ℂ)) •
            coupling (embedEdge x (D.L x α)) ((x, α, ⟨j, hj⟩) : CollAnc n d W))).prod
    else 1
  let evens (i : Fin St.M) := (List.finRange n).filter fun x => x ∈ St.A i ∧ IsEvenEdge x
  let odds (i : Fin St.M) := (List.finRange n).filter fun x => x ∈ St.A i ∧ ¬ IsEvenEdge x
  let step (i : Fin St.M) (j : ℤ) :=
    if St.mT i ≤ St.nT i then
      ((evens i).map fun x => edgeFactor 1 x j).prod * ((odds i).map fun x => edgeFactor 1 x j).prod
    else
      ((odds i).map fun x => edgeFactor (-1) x j).prod * ((evens i).map fun x => edgeFactor (-1) x j).prod
  ((List.ofFn fun i : Fin St.M => ((St.binOrder i).map (step i)).prod).reverse).prod

/-- `Ê(X) = tr_E[Û (X ⊗ |0⟩_E⟨0|) Û†]` (Eq. (51)). -/
def collChannel {n d : ℕ} (St : Stages n) (D : LindbladData n d) (δ : ℝ) :
    Op (Sys (n + 1) d) → Op (Sys (n + 1) d) :=
  tracedFin (collU St D δ) (fun _ => 0)

/-- The blocks of Lemma 3.11 (Eq. (55)):
`R_{0,0} = cos(√δ √(L†L))`, `R_{1,0} = −i L sinc(√δ √(L†L))`, `R_{1,1} = cos(√δ √(LL†))`,
`R_{0,1} = −i L† sinc(√δ √(LL†))`. -/
def Rblk {ι : Type} [Fintype ι] [DecidableEq ι] (δ : ℝ) (L : Op ι) (a b : Fin 2) : Op ι :=
  if a = 0 then
    (if b = 0 then cfc (fun x : ℝ => Real.cos (Real.sqrt δ * Real.sqrt x)) (Lᴴ * L)
     else (-Complex.I) • (Lᴴ * cfc (fun x : ℝ => Real.sinc (Real.sqrt δ * Real.sqrt x)) (L * Lᴴ)))
  else
    (if b = 0 then (-Complex.I) • (L * cfc (fun x : ℝ => Real.sinc (Real.sqrt δ * Real.sqrt x)) (Lᴴ * L))
     else cfc (fun x : ℝ => Real.cos (Real.sqrt δ * Real.sqrt x)) (L * Lᴴ))

/-- Number of ancillas in `|1⟩`. -/
def numExc {α : Type} [Fintype α] (c : α → Fin 2) : ℕ :=
  (Finset.univ.filter fun a => c a = 1).card

/-- `Π^{≤m}` on `H_S ⊗ (ℂ²)^{⊗α}`: the projector onto at most `m` ancillas in `|1⟩`. -/
def excProj {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] (m : ℕ) :
    Op (ι × (α → Fin 2)) :=
  Matrix.diagonal fun p => if numExc p.2 ≤ m then 1 else 0

/-- The three stages of the HHKL unitary `U^(l)(t,s)` of Eq. (28) as collision-model stages
with `T₀` bins (Lemma 3.10): stage 1 runs the layer-1 edges forward over bins `1, …, T₀`, stage 2
the layer-2 edges backward, stage 3 the layer-3 edges forward. Each layer's edge set is the
union of the blocks of Eq. (29). -/
def hhklStages (n l T0 : ℕ) : Stages n where
  M := 3
  A := ![(Finset.range ((n + 1) / (2 * l) + 1)).biUnion fun j => edgesIn n (2 * j * l) (2 * (j + 1) * l),
         (Finset.range ((n + 1) / l + 1)).biUnion fun j => edgesIn n ((j + 1) * l) ((j + 2) * l),
         (Finset.range ((n + 1) / (2 * l) + 1)).biUnion fun j =>
           edgesIn n ((2 * j + 1) * l) ((2 * j + 3) * l)]
  nT := ![(T0 : ℤ), 0, (T0 : ℤ)]
  mT := ![0, (T0 : ℤ), 0]

end LatticeLindbladSim


