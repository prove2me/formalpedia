-- Prove2me | Definitions.hex_b7.hex_96.Def_BBAbelianDecomp_Character
-- name    : BBAbelianDecomp_Character
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:31:52.563322+00:00
-- url     : https://prove2.me/theorems/b796d690-005a-512e-9283-88db82aed820
-- title:
--   Character sums $F_\chi$, scaled lattices $L_M$, the character set $\mathcal A$, $V(h)$, $E(h)$, $\varepsilon(h)$ and the random-subset experiment
-- statement:
--   A **character** of $G$ is a homomorphism $\chi:G\to\mathbb C^\times$. The characters form the dual group $\widehat G$, and $\mathrm{ord}(\chi)$ denotes the order of $\chi$ in $\widehat G$.
--
--   1. **Character-sum product (Definition 4.11).** For $h\ge1$, put
--   $$F_\chi(h;g;w)=\prod_{i=1}^d\Big(\sum_{v=-h}^h\chi(g_i)^v\Big)\prod_{j=1}^b\Big(\sum_{v=-h}^h\chi(w_j)^v\Big).$$
--   2. **Scaled lattice.** Write $MG=\{Mg\}$ and $K'=MG\cap K$, and let
--   $$L_M=\Big\{(z,u):\sum_i z_i(Mg_i)+\sum_j u_j(Mw_j)\in K\Big\}.$$
--   The set $\mathcal A=\iota((K')^\perp)$ consists of the characters $g\mapsto\psi(Mg)$, where $\psi$ ranges over the characters of $MG$ that are trivial on $K'$.
--   3. **Case $b=0$.** Put $S_M=\langle Mg_1,\dots,Mg_d\rangle$ and $V(h)=|K'|(2h+1)^d/|S_M+K'|$. Partition $\mathcal A$ into
--      - $\mathcal A_0$, the characters with $\chi(g_i)=1$ for all $i$;
--      - $\mathcal A_-$, the remaining characters with $\mathrm{ord}(\chi)\le e^{10d}$;
--      - $\mathcal A_+$, the remaining characters with $\mathrm{ord}(\chi)>e^{10d}$.
--
--      Then $E(h)=|\mathcal A|^{-1}\sum_{\mathcal A_+}F_\chi$ and $\varepsilon(h)=(V(h)|\mathcal A|)^{-1}\sum_{\mathcal A_-}F_\chi$ (Equations (16)-(18)).
--   4. **Random-subset experiment.** Put $X=\lceil n^{500\sqrt n}\rceil$, choose $\mathcal X$ uniformly among the subsets of $G$ of size $X$, and then draw $g_1,\dots,g_d$ independently and uniformly from $\mathcal X$. The conditional expectation is $\mathbb E_{g|\mathcal X}[Y]=X^{-d}\sum_{x\in\mathcal X^d}Y(x)$ (Equation (22)). The definition also covers the probability of an event under uniform sampling from a subgroup $S$.
--
--   **Formalization Note** Characters are `AddChar G ℂ`. Sums over $\mathcal A$ and its parts are finite sums (`finsum`) and cardinalities are `ncard`.
-- source:
--   Luo, Li, Le Gall, Improved Quantum Algorithms for Black-Box Abelian Group Decomposition, arXiv:2609.36480v2, Section 4.2, pp. 20-27: Definition 4.11 (p. 23), L_M, K', A (pp. 23-24), Equations (16)-(18) (p. 25), Equation (22) (p. 27)

import Mathlib
import Definitions.hex_38.hex_ee.Def_BBAbelianDecomp_Lattice

namespace BBAbelianDecomp

noncomputable section

/-!
# Character sums, scaled lattices and the random-subset experiment (Section 4.2)

arXiv:2609.36480v2, Section 4.2, pp. 20–27 (PDF 20–27): Definition 4.11 (p. 23), the scaled lattice
`L_M`, `K′ = MG ∩ K`, the image `𝒜 = ι((K′)^⊥)` (p. 24), `S_M`, `V(h)`, the partition
`𝒜_0, 𝒜_−, 𝒜_+`, `E(h)`, `ε(h)` (Equations (16)–(18), p. 25), and the random-subset experiment with
the conditional expectation `E_{g|𝒳}` (p. 20 and Equation (22), p. 27).

Characters of `G` are `AddChar G ℂ` (homomorphisms `G → ℂ^×` written additively on `G`), the dual
group `Ĝ`; `ord(χ)` is the order `orderOf χ` of `χ` in `Ĝ`. For a subgroup `MG = {Mg}` and a
character `ψ` of `MG`, `ι(ψ)(g) = ψ(Mg)` (p. 23); `𝒜` is the set of the characters `ι(ψ)` with `ψ`
trivial on `K′`. Sums over the finite sets of characters are `finsum`s; cardinalities are `ncard`s.
-/

/-- The character-sum product of Definition 4.11:
`F_χ(h; g; w) = ∏_i (Σ_{v=−h}^{h} χ(g_i)^v) · ∏_j (Σ_{v=−h}^{h} χ(w_j)^v)`. -/
noncomputable def Fchi {G : Type*} [AddCommGroup G] {d b : ℕ} (χ : AddChar G ℂ) (h : ℕ)
    (g : Fin d → G) (w : Fin b → G) : ℂ :=
  (∏ i, ∑ v ∈ Finset.Icc (-(h : ℤ)) h, (χ (g i)) ^ v) *
    ∏ j, ∑ v ∈ Finset.Icc (-(h : ℤ)) h, (χ (w j)) ^ v

/-- The subgroup of multiples `MG = {Mg : g ∈ G}`. -/
def multSub (G : Type*) [AddCommGroup G] (M : ℕ) : AddSubgroup G :=
  (nsmulAddMonoidHom M : G →+ G).range

/-- `K′ = MG ∩ K` (p. 24). -/
def Kprime {G : Type*} [AddCommGroup G] (M : ℕ) (K : AddSubgroup G) : AddSubgroup G :=
  multSub G M ⊓ K

/-- `L_M = {(z, u) ∈ ℤ^d × ℤ^b : Σ z_i (M g_i) + Σ u_j (M w_j) ∈ K}` (p. 23). -/
def LM {G : Type*} [AddCommGroup G] {d b : ℕ} (M : ℕ) (K : AddSubgroup G) (g : Fin d → G)
    (w : Fin b → G) : AddSubgroup (Fin d ⊕ Fin b → ℤ) :=
  preLattice K (fun k => M • Sum.elim g w k)

/-- `L_M` in dimension `d` (the case `b = 0` used from p. 25 on). -/
def LMd {G : Type*} [AddCommGroup G] {d : ℕ} (M : ℕ) (K : AddSubgroup G) (g : Fin d → G) :
    AddSubgroup (Fin d → ℤ) :=
  preLattice K (fun i => M • g i)

/-- `𝒜 = ι((K′)^⊥) ⊆ Ĝ`: the characters `χ` of `G` with `χ(g) = ψ(Mg)` for a character `ψ` of `MG`
that is trivial on `K′ = MG ∩ K` (p. 24). -/
def charA {G : Type*} [AddCommGroup G] (M : ℕ) (K : AddSubgroup G) : Set (AddChar G ℂ) :=
  {χ | ∃ ψ : AddChar (multSub G M) ℂ, (∀ x : multSub G M, (x : G) ∈ K → ψ x = 1) ∧
      ∀ g : G, χ g = ψ ⟨M • g, ⟨g, rfl⟩⟩}

/-- The box `[−h, h]^ι ∩ ℤ^ι`. -/
def box (ι : Type*) [Fintype ι] [DecidableEq ι] (h : ℕ) : Finset (ι → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(h : ℤ)) h

/-- `S_M = ⟨Mg_1, …, Mg_d⟩ ≤ MG` (p. 25). -/
def SM {G : Type*} [AddCommGroup G] {d : ℕ} (M : ℕ) (g : Fin d → G) : AddSubgroup G :=
  AddSubgroup.closure (Set.range fun i => M • g i)

/-- The density term `V(h) = |K′| (2h+1)^d / |S_M + K′|` (Equation (16)). -/
noncomputable def Vh {G : Type*} [AddCommGroup G] {d : ℕ} (M : ℕ) (K : AddSubgroup G)
    (g : Fin d → G) (h : ℕ) : ℝ :=
  (Nat.card (Kprime M K) : ℝ) * (2 * h + 1 : ℝ) ^ d / (Nat.card (SM M g ⊔ Kprime M K : AddSubgroup G))

/-- `𝒜_0 = {χ ∈ 𝒜 : χ(g_i) = 1 for every i}` (p. 25). -/
def charA0 {G : Type*} [AddCommGroup G] {d : ℕ} (M : ℕ) (K : AddSubgroup G) (g : Fin d → G) :
    Set (AddChar G ℂ) :=
  {χ | χ ∈ charA M K ∧ ∀ i, χ (g i) = 1}

/-- `𝒜_− = {χ ∈ 𝒜 ∖ 𝒜_0 : ord(χ) ≤ e^{10d}}` (p. 25). -/
noncomputable def charAminus {G : Type*} [AddCommGroup G] {d : ℕ} (M : ℕ) (K : AddSubgroup G)
    (g : Fin d → G) : Set (AddChar G ℂ) :=
  {χ | χ ∈ charA M K ∧ χ ∉ charA0 M K g ∧ (orderOf χ : ℝ) ≤ Real.exp (10 * d)}

/-- `𝒜_+ = {χ ∈ 𝒜 ∖ 𝒜_0 : ord(χ) > e^{10d}}` (p. 25). -/
noncomputable def charAplus {G : Type*} [AddCommGroup G] {d : ℕ} (M : ℕ) (K : AddSubgroup G)
    (g : Fin d → G) : Set (AddChar G ℂ) :=
  {χ | χ ∈ charA M K ∧ χ ∉ charA0 M K g ∧ Real.exp (10 * d) < (orderOf χ : ℝ)}

/-- `E(h) = |𝒜|⁻¹ Σ_{χ ∈ 𝒜_+} F_χ(h; g_1, …, g_d)` (Equation (17)). -/
noncomputable def Eh {G : Type*} [AddCommGroup G] {d : ℕ} (M : ℕ) (K : AddSubgroup G)
    (g : Fin d → G) (h : ℕ) : ℂ :=
  (1 / ((charA (G := G) M K).ncard : ℂ)) *
    ∑ᶠ χ ∈ charAplus M K g, Fchi χ h g (Fin.elim0 : Fin 0 → G)

/-- `ε(h) = (V(h)|𝒜|)⁻¹ Σ_{χ ∈ 𝒜_−} F_χ(h; g_1, …, g_d)` (Equation (18)). -/
noncomputable def epsh {G : Type*} [AddCommGroup G] {d : ℕ} (M : ℕ) (K : AddSubgroup G)
    (g : Fin d → G) (h : ℕ) : ℂ :=
  (1 / ((Vh M K g h : ℂ) * ((charA (G := G) M K).ncard : ℂ))) *
    ∑ᶠ χ ∈ charAminus M K g, Fchi χ h g (Fin.elim0 : Fin 0 → G)

/-- The subset size `X = ⌈n^{500√n}⌉` (p. 20). -/
noncomputable def Xparam (n : ℕ) : ℕ := ⌈(n : ℝ) ^ (500 * Real.sqrt n)⌉₊

/-- The subsets `𝒳 ⊆ G` of size `X`, among which `𝒳` is chosen uniformly. -/
def subsetsOfSize (G : Type*) [Fintype G] (X : ℕ) : Finset (Finset G) :=
  Finset.powersetCard X Finset.univ

/-- `Pr_𝒳[P]` for `𝒳` uniform among the subsets of `G` of size `X`. -/
noncomputable def probSubset {G : Type*} [Fintype G] (X : ℕ) (P : Finset G → Prop) : ℝ := by
  classical
  exact ((subsetsOfSize G X).filter P).card / ((subsetsOfSize G X).card : ℝ)

/-- `E_{g|𝒳}[Y(g_1, …, g_d)] = X^{−d} Σ_{x ∈ 𝒳^d} Y(x)` (Equation (22)), with `X = |𝒳|`. -/
noncomputable def condExp {G : Type*} [DecidableEq G] (d : ℕ) (𝒳 : Finset G)
    (Y : (Fin d → G) → ℂ) : ℂ :=
  (1 / ((𝒳.card : ℂ) ^ d)) * ∑ x ∈ Fintype.piFinset (fun _ : Fin d => 𝒳), Y x

/-- `Pr_{𝒳, g}[P(g)]`: `𝒳` uniform among the subsets of size `X`, then `g_1, …, g_d` independent
and uniform from `𝒳`. -/
noncomputable def probSubsetSample {G : Type*} [Fintype G] [DecidableEq G] (X d : ℕ)
    (P : (Fin d → G) → Prop) : ℝ := by
  classical
  exact (1 / ((subsetsOfSize G X).card : ℝ)) * ∑ 𝒳 ∈ subsetsOfSize G X,
    (((Fintype.piFinset fun _ : Fin d => 𝒳).filter P).card : ℝ) / ((𝒳.card : ℝ) ^ d)

/-- The law `μ_1` of the sequence `S_1` of Lemma 4.6: `𝒳` uniform among the subsets of size `X`,
then `d` independent uniform samples from `𝒳`. -/
noncomputable def subsetSampleLaw {G : Type*} [Fintype G] [DecidableEq G] (X d : ℕ) :
    (Fin d → G) → ℝ :=
  fun A => probSubsetSample X d (fun g => g = A)

/-- `Pr_g[P(g)]` for `g_1, …, g_d` independent and uniform from a finite subgroup `S ≤ G`. -/
noncomputable def probUnifSub {G : Type*} [AddCommGroup G] (S : AddSubgroup G) (d : ℕ)
    (P : (Fin d → G) → Prop) : ℝ :=
  ({g : Fin d → G | (∀ i, g i ∈ S) ∧ P g}.ncard : ℝ) / ((Nat.card S : ℝ) ^ d)

end

end BBAbelianDecomp


