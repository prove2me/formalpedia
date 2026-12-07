-- Prove2me | Definitions.hex_30.hex_d1.Def_BBAbelianDecomp_Extension
-- name    : BBAbelianDecomp_Extension
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:32:06.124384+00:00
-- url     : https://prove2.me/theorems/30d1b3f4-a269-584a-bd11-2b8946712da3
-- title:
--   The subgroup-extension objects of Section 5: $a_j$, $h_j$, $\Phi$, $L$, $\Psi$, $P$, $P^\perp$, the congruences (45)/(46), $\Delta$, $F$, $\Theta$, $K_\Theta^\perp$ and $\tau$
-- statement:
--   An **extension setup** consists of the following data:
--   - the current decomposition $H_k=H^-\oplus H^+$, where $H^-=\bigoplus_{i\le r}\langle y_i\rangle$ with $\mathrm{ord}(y_i)=N_i$ and $H^+=\bigoplus_{i\le s}\langle y'_i\rangle$ with $\mathrm{ord}(y'_i)=M_i$;
--   - a batch $w_1,\dots,w_b$;
--   - integer coefficients $\alpha_{j,i}$ and $\beta_{j,l}$ for $1\le j\le d$.
--
--   The setup is **valid** when every order is at least $2$ and $H_k$ is the internal direct sum of these cyclic groups. From the data one builds the following objects.
--   1. $a_j=\sum_i\alpha_{j,i}y'_i$ and $h_j=a_j+\sum_l\beta_{j,l}w_l$.
--   2. $\Phi(z,u)=\sum_j z_jh_j+\sum_l u_lw_l$ on $\mathbb Z^m=\mathbb Z^d\times\mathbb Z^b$, and $L=\ker\Phi$ (Equations (36)-(37)).
--   3. $\Psi(x,t)=\sum_i x_iy_i+\Phi(t)$ on $\mathcal G=H^-\times\mathbb Z^m$, where $H^-$ is identified with $\prod\mathbb Z_{N_i}$ (Equation (39)), and $P=\ker\Psi$.
--   4. A character of $\mathcal G$ is a pair $(\eta,v)$ with $\eta\in\prod\mathbb Z_{N_i}$ and $v\in\mathbb T^m$, and its phase is $\eta(x)+\langle v,t\rangle=\sum_i\eta_ix_i/N_i+\sum_kt_kv_k \pmod 1$. The annihilator is $P^\perp=\{(\eta,v):\eta(x)+\langle v,t\rangle\equiv0\ \forall (x,t)\in P\}$.
--   5. For an exact phase $v=(p,q)\in L^*/\mathbb Z^m$:
--      - $\chi_v(\Phi(t))=\langle v,t\rangle$ is a character of $\mathrm{im}\,\Phi$;
--      - $A=\langle a_1,\dots,a_d\rangle$;
--      - the label $\xi\in\prod\mathbb Z_{M_i}$ names the character $y'_i\mapsto\xi_i/M_i$ of $H^+$;
--      - the congruences (45)/(46) are
--   $$\sum_i\alpha_{j,i}\frac{\xi_i}{M_i}\equiv p_j-\sum_l\beta_{j,l}q_l\pmod1.$$
--   6. For Section 5.4:
--      - $\Delta=\det L=[\mathbb Z^m:L]$;
--      - $F=\prod\mathbb Z_{N_i}\times\prod\mathbb Z_{M_i}\times\mathbb Z_\Delta^b$;
--      - $\Theta(x,z',u)=\sum x_iy_i+\sum z'_iy'_i+\sum u_lw_l$ and $K_\Theta=\ker\Theta$;
--      - $K_\Theta^\perp$ is the set of labels of $F$ whose phase pairing vanishes on $K_\Theta$;
--      - $\tau(\eta,p,q)=(\eta,\xi,\Delta q)$ (Equation (47)), where $\xi$ solves (46) and $\Delta q_l$ is read modulo $\Delta$.
--
--   **Formalization Note** $P^\perp$ and $K_\Theta^\perp$ are sets of labels. The solution $\xi$ and the residue of $\Delta q_l$ are selected by choice, and they are unique under the hypotheses of Lemma 5.7.
-- source:
--   Luo, Li, Le Gall, Improved Quantum Algorithms for Black-Box Abelian Group Decomposition, arXiv:2609.36480v2, Sections 5.1-5.4, pp. 37-46 (PDF 37-46): Equations (36)-(39), (45)-(47)

import Mathlib
import Definitions.hex_38.hex_ee.Def_BBAbelianDecomp_Lattice

namespace BBAbelianDecomp

noncomputable section

/-!
# The subgroup-extension objects of Section 5

arXiv:2609.36480v2, Sections 5.1–5.4, pp. 37–46 (PDF 37–46).

An extension setup fixes the current decomposition `H_k = H^− ⊕ H^+`, `H^− = ⊕_{i≤r} ⟨y_i⟩` with
`ord(y_i) = N_i`, `H^+ = ⊕_{i≤s} ⟨y′_i⟩` with `ord(y′_i) = M_i`, a batch `w_1, …, w_b` and integer
coefficients `α_{j,i}`, `β_{j,l}` (`1 ≤ j ≤ d`). Then
`a_j = Σ_i α_{j,i} y′_i`, `h_j = a_j + Σ_l β_{j,l} w_l` (p. 37),
`Φ(z, u) = Σ_j z_j h_j + Σ_l u_l w_l` on `ℤ^m = ℤ^d × ℤ^b` (Equation (36)), `L = ker Φ` (Equation (37)),
`Ψ(x, t) = Σ_i x_i y_i + Φ(t)` on `𝒢 = H^− × ℤ^m` with `H^−` identified with `∏ ℤ/N_i`
(Equation (39)), `P = ker Ψ`.

Characters of `𝒢` are pairs `(η, v)` with a cyclic label `η ∈ ∏ ℤ/N_i` and `v ∈ 𝕋^m`, written as
additive phases `η(x) + ⟨v, t⟩ = Σ_i η_i x_i / N_i + Σ_k t_k v_k (mod 1)` (p. 39);
`P^⊥ = {(η, v) : η(x) + ⟨v, t⟩ ≡ 0 for every (x, t) ∈ P}` (p. 40).

For an exact phase `v = (p, q)` (p. 43), the character `χ_v` of `im Φ` is `Φ(t) ↦ ⟨v, t⟩`;
`A = ⟨a_1, …, a_d⟩`; `ξ ∈ ∏ ℤ/M_i` labels the character `y′_i ↦ ξ_i / M_i` of `H^+`; the congruences
(45)/(46) are `Σ_i α_{j,i} ξ_i / M_i ≡ p_j − Σ_l β_{j,l} q_l (mod 1)`.

For Section 5.4 (p. 45): `Δ = det L = [ℤ^m : L]`, `F = ∏ ℤ/N_i × ∏ ℤ/M_i × (ℤ/Δ)^b`,
`Θ(x, z′, u) = Σ x_i y_i + Σ z′_i y′_i + Σ u_l w_l`, `K_Θ = ker Θ`, `K_Θ^⊥ ⊆ F̂ ≅ F` with the phase
pairing, and `τ(η, p, q) = (η, ξ, Δq)` (Equation (47)), `ξ` the solution of (46), `Δq_l` read
modulo `Δ`.

Sets of characters (`P^⊥`, `K_Θ^⊥`) are subsets of the label groups; the cyclic label groups are
`ZMod`, whose finiteness instances `NeZero (N i)` are supplied where needed.
-/

/-- The data of one subgroup extension (Section 5.1). -/
structure ExtSetup (G : Type*) [AddCommGroup G] where
  r : ℕ
  s : ℕ
  d : ℕ
  b : ℕ
  /-- orders of the small cyclic factors -/
  N : Fin r → ℕ
  /-- orders of the large cyclic factors -/
  M : Fin s → ℕ
  /-- generators of `H^−` -/
  y : Fin r → G
  /-- generators of `H^+` -/
  y' : Fin s → G
  /-- the target batch -/
  w : Fin b → G
  α : Fin d → Fin s → ℤ
  β : Fin d → Fin b → ℤ

variable {G : Type*} [AddCommGroup G]

namespace ExtSetup

variable (S : ExtSetup G)

/-- The setup is a valid decomposition: `y_i` of order `N_i ≥ 2`, `y′_i` of order `M_i ≥ 2`, and
`H_k = H^− ⊕ H^+` is the internal direct sum of the cyclic groups `⟨y_i⟩`, `⟨y′_i⟩`. -/
def Valid : Prop :=
  (∀ i, 2 ≤ S.N i ∧ addOrderOf (S.y i) = S.N i) ∧ (∀ i, 2 ≤ S.M i ∧ addOrderOf (S.y' i) = S.M i) ∧
    Function.Injective (fun p : ((i : Fin S.r) → Fin (S.N i)) × ((i : Fin S.s) → Fin (S.M i)) =>
      ∑ i, ((p.1 i : ℕ)) • S.y i + ∑ i, ((p.2 i : ℕ)) • S.y' i)

/-- The lattice index set `ℤ^m = ℤ^d × ℤ^b`. -/
abbrev Idx := Fin S.d ⊕ Fin S.b

/-- `a_j = Σ_i α_{j,i} y′_i`. -/
def a (j : Fin S.d) : G := ∑ i, S.α j i • S.y' i

/-- `h_j = a_j + Σ_l β_{j,l} w_l`. -/
def h (j : Fin S.d) : G := S.a j + ∑ l, S.β j l • S.w l

/-- The evaluation sequence `(h_1, …, h_d, w_1, …, w_b)`. -/
def evalSeq : S.Idx → G := Sum.elim S.h S.w

/-- `Φ(z, u) = Σ_j z_j h_j + Σ_l u_l w_l` (Equation (36)). -/
def Phi : (S.Idx → ℤ) →+ G := evalHom S.evalSeq

/-- `L = ker Φ` (Equation (37)). -/
def L : AddSubgroup (S.Idx → ℤ) := relLattice S.evalSeq

/-- Cyclic coordinates `∏ ℤ/N_i` of `H^−`. -/
abbrev Cyc := (i : Fin S.r) → ZMod (S.N i)

/-- Cyclic coordinates `∏ ℤ/M_i` of `H^+`. -/
abbrev CycPlus := (i : Fin S.s) → ZMod (S.M i)

/-- `Ψ(x, t) = Σ_i x_i y_i + Φ(t)` on `𝒢 = H^− × ℤ^m` (Equation (39)). -/
def Psi (x : S.Cyc) (t : S.Idx → ℤ) : G := ∑ i, (x i).val • S.y i + S.Phi t

/-- `P = ker Ψ`. -/
def P : Set (S.Cyc × (S.Idx → ℤ)) := {p | S.Psi p.1 p.2 = 0}

end ExtSetup

/-- The additive phase `η(x) = Σ_i η_i x_i / N_i (mod 1)` of cyclic labels. -/
def phaseCyc {r : ℕ} (N : Fin r → ℕ) (η x : (i : Fin r) → ZMod (N i)) : UnitAddCircle :=
  ∑ i, (((((η i).val * (x i).val : ℕ) : ℝ) / (N i : ℝ) : ℝ) : UnitAddCircle)

namespace ExtSetup

variable (S : ExtSetup G)

/-- `P^⊥ = {(η, v) ∈ Ĥ^− × 𝕋^m : η(x) + ⟨v, t⟩ ≡ 0 (mod 1) for every (x, t) ∈ P}` (p. 40). -/
def Pperp : Set (S.Cyc × (S.Idx → UnitAddCircle)) :=
  {c | ∀ p ∈ S.P, phaseCyc S.N c.1 p.1 + pairT c.2 p.2 = 0}

/-- `A = ⟨a_1, …, a_d⟩`. -/
def Asub : AddSubgroup G := AddSubgroup.closure (Set.range S.a)

/-- `H^+ = ⟨y′_1, …, y′_s⟩`. -/
def Hplus : AddSubgroup G := AddSubgroup.closure (Set.range S.y')

open Classical in
/-- The character `χ_v` of `im Φ` defined by an exact phase `v ∈ L*/ℤ^m`: `χ_v(Φ(t)) = ⟨v, t⟩`
(p. 43); `0` off `im Φ`. Well defined for `v ∈ L*/ℤ^m`. -/
def chiV (v : S.Idx → UnitAddCircle) (g : G) : UnitAddCircle :=
  if hg : ∃ t, S.Phi t = g then pairT v hg.choose else 0

open Classical in
/-- The character of `H^+` with label `ξ`: `Σ_i x_i y′_i ↦ Σ_i ξ_i x_i / M_i` (p. 44); `0` off
`H^+`. -/
def charXi (ξ : S.CycPlus) (g : G) : UnitAddCircle :=
  if hg : ∃ x : S.CycPlus, ∑ i, (x i).val • S.y' i = g then phaseCyc S.M ξ hg.choose else 0

/-- The congruence system (45)/(46) for the phase `v = (p, q)`:
`Σ_i α_{j,i} ξ_i / M_i ≡ p_j − Σ_l β_{j,l} q_l (mod 1)` for `1 ≤ j ≤ d`. -/
def Cong (v : S.Idx → UnitAddCircle) (ξ : S.CycPlus) : Prop :=
  ∀ j, ∑ i, ((((S.α j i * ((ξ i).val : ℤ) : ℤ) : ℝ) / (S.M i : ℝ) : ℝ) : UnitAddCircle) =
    v (Sum.inl j) - ∑ l, S.β j l • v (Sum.inr l)

/-- `Δ = det L = [ℤ^m : L]` (p. 45). -/
def Δ : ℕ := S.L.index

/-- The coordinate group `F = ∏ ℤ/N_i × ∏ ℤ/M_i × (ℤ/Δ)^b` (p. 45), also the label group of `F̂`. -/
abbrev Fco := S.Cyc × S.CycPlus × (Fin S.b → ZMod S.Δ)

/-- `Θ(x, z′, u) = Σ x_i y_i + Σ z′_i y′_i + Σ u_l w_l` (p. 45). -/
def Theta (f : S.Fco) : G :=
  ∑ i, (f.1 i).val • S.y i + ∑ i, (f.2.1 i).val • S.y' i + ∑ l, (f.2.2 l).val • S.w l

/-- `K_Θ = ker Θ`. -/
def KTheta : Set S.Fco := {f | S.Theta f = 0}

/-- The phase pairing of a label `a ∈ F` with `f ∈ F`. -/
def phaseF (a f : S.Fco) : UnitAddCircle :=
  phaseCyc S.N a.1 f.1 + phaseCyc S.M a.2.1 f.2.1 +
    ∑ l, (((((a.2.2 l).val * (f.2.2 l).val : ℕ) : ℝ) / (S.Δ : ℝ) : ℝ) : UnitAddCircle)

/-- `K_Θ^⊥ ⊆ F̂`: the labels whose character is trivial on `K_Θ`. -/
def KThetaPerp : Set S.Fco := {a | ∀ f ∈ S.KTheta, S.phaseF a f = 0}

open Classical in
/-- The solution `ξ` of (46) (a chosen one if several; `0` if none). -/
def xiSol (v : S.Idx → UnitAddCircle) : S.CycPlus :=
  if hx : ∃ ξ, S.Cong v ξ then hx.choose else 0

open Classical in
/-- The residue `Δq mod Δ` of a phase `q` with `Δq ≡ 0 (mod 1)`, i.e. the `u ∈ ℤ/Δ` with
`q ≡ u/Δ (mod 1)`; `0` if there is none. -/
def labelDelta (q : UnitAddCircle) : ZMod S.Δ :=
  if hx : ∃ u : ZMod S.Δ, ((((u.val : ℝ) / (S.Δ : ℝ)) : ℝ) : UnitAddCircle) = q then hx.choose else 0

/-- `τ(η, p, q) = (η, ξ, Δq)` (Equation (47)). -/
def tau (c : S.Cyc × (S.Idx → UnitAddCircle)) : S.Fco :=
  (c.1, S.xiSol c.2, fun l => S.labelDelta (c.2 (Sum.inr l)))

end ExtSetup

end

end BBAbelianDecomp


