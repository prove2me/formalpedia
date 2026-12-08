-- Prove2me | Definitions.hex_21.hex_25.Def_ZSZLPCodes_GroupAlgebra
-- name    : ZSZLPCodes_GroupAlgebra
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:32:29.66308+00:00
-- url     : https://prove2.me/theorems/2125e0bb-52dc-5cab-ada2-eaaca1887645
-- title:
--   Binary group algebra $\mathbb F_2[G]$, weight, antipode and regular representations $L[p]$, $R[p]$
-- statement:
--   Let $G$ be a group and $R=\mathbb F_2[G]$ its binary group algebra (eq. (50)); every $p\in R$ is $p=\sum_g p_g\,g$ with $p_g\in\mathbb F_2$, and $p_g$ is written `p.coeff g`.
--
--   * **Weight** (eq. (52)): $\mathrm{wt}(p)=|\{g\in G: p_g=1\}|$.
--   * **Antipode** (eq. (53)): $\bar p=\sum_g p_g\,g^{-1}$.
--   * **Regular representations** (eq. (49), extended linearly): $L[p]$ and $R[p]$ are the $G\times G$ binary matrices with
--   $$L[p]_{g,h}=p_{gh^{-1}},\qquad R[p]_{g,h}=p_{h^{-1}g},$$
--   so that $L[g]\,|h\rangle=|gh\rangle$ and $R[g]\,|h\rangle=|hg\rangle$ (no inverse inside $R$, so $R[a]R[b]=R[ba]$). Under the identification of a binary vector $v\in\mathbb F_2^{G}$ with $\sum_g v_g g$, $L[p]v=p\,v$ and $R[p]v=v\,p$.
--   * A **trinomial with distinct monomial terms** is an element of weight $3$.
--   * A vector $(u_1,\dots,u_k)\in R^k$ is read as the binary vector on $k$ blocks of $|G|$ coordinates whose block $i$, coordinate $g$ is the coefficient of $g$ in $u_i$ (`blockVec`).
-- source:
--   Yifan Hong, Quantum LDPC codes with design rate 1/5 and good performance below 1000 physical qubits, arXiv:2607.27644v1, Appendix B, eqs. (49)–(53), pp. 48–49

import Mathlib

namespace ZSZLPCodes

/-!
# Binary group algebra, weight, antipode and regular representations

arXiv:2607.27644v1, Appendix B, eqs. (49)–(53) (pp. 48–49).

`GA G = F₂[G]` is Mathlib's `MonoidAlgebra (ZMod 2) G`; the coefficient of `g` in `p` is
`p.coeff g`. A length-`|G|` binary vector `v : G → ZMod 2` is identified with `Σ_g v_g g`
(`toVec`). The left- and right-regular representations follow eq. (49) with no inverse inside
`R`: `L[g]|h⟩ = |gh⟩`, `R[g]|h⟩ = |hg⟩`, extended linearly, so `L[p] v = p·v` and `R[p] v = v·p`.
-/

/-- The binary group algebra `R = F₂[G]` (eq. (50)). -/
abbrev GA (G : Type*) [Group G] := MonoidAlgebra (ZMod 2) G

variable {G : Type*} [Group G]

/-- Coefficient Hamming weight `wt(p) = |{g ∈ G : p_g = 1}|` (eq. (52)). -/
noncomputable def wt (p : GA G) : ℕ := p.coeff.support.card

/-- The antipode `p̄ = Σ_g p_g g⁻¹` (eq. (53)). -/
noncomputable def antipode (p : GA G) : GA G := MonoidAlgebra.mapDomain (fun g => g⁻¹) p

/-- The binary vector of coefficients of `p`, i.e. the identification `v ↔ Σ_g v_g g`. -/
def toVec (p : GA G) : G → ZMod 2 := fun g => p.coeff g

/-- Left-regular representation `L[p]` (eq. (49), extended linearly): the `G × G` binary matrix with
`L[p]_{g,h} = p_{g h⁻¹}`, so that `L[g]|h⟩ = |gh⟩` and `L[p] *ᵥ toVec v = toVec (p * v)`. -/
def leftReg (p : GA G) : Matrix G G (ZMod 2) := fun g h => p.coeff (g * h⁻¹)

/-- Right-regular representation `R[p]` (eq. (49), extended linearly, no inverse): the `G × G`
binary matrix with `R[p]_{g,h} = p_{h⁻¹ g}`, so that `R[g]|h⟩ = |hg⟩` and
`R[p] *ᵥ toVec v = toVec (v * p)`. -/
def rightReg (p : GA G) : Matrix G G (ZMod 2) := fun g h => p.coeff (h⁻¹ * g)

/-- A trinomial with distinct monomial terms: an element of `F₂[G]` whose support has exactly three
group elements (`a = a₁ + a₂ + a₃` with `a₁, a₂, a₃` distinct; App. C.3, p. 53). -/
def IsTrinomial (p : GA G) : Prop := wt p = 3

/-- A vector of `k` group-algebra elements read as a binary vector on `k` blocks of `|G|` coordinates:
block `i`, coordinate `g` carries the coefficient of `g` in `u i` (the column identification
`v ↔ Σ_g v_g g` applied blockwise). -/
def blockVec {k : ℕ} (u : Fin k → GA G) : Fin k × G → ZMod 2 := fun c => (u c.1).coeff c.2

end ZSZLPCodes


