-- Prove2me | Definitions.hex_b3.hex_93.Def_ModiDiscord_Tripartite
-- name    : ModiDiscord_Tripartite
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:21:33.078975+00:00
-- url     : https://prove2.me/theorems/b3935d06-d0b5-5ade-8b0d-5e2e39421367
-- title:
--   Reductions $\rho_{AB},\rho_{BC},\rho_{AC}$ of a tripartite vector, exchange of parties, merging cost $\Gamma(X|Y)=E_F(X:Y)+S(X|Y)$ (88), partial traces and pure ancillas for Sec. III.D.6
-- statement:
--   * For a vector $\psi$ of $A\otimes B\otimes C$ (indexed $((a,b),c)$): $\rho_{AB}=\mathrm{tr}_C|\psi\rangle\langle\psi|$, $\rho_{BC}=\mathrm{tr}_A|\psi\rangle\langle\psi|$, $\rho_{AC}=\mathrm{tr}_B|\psi\rangle\langle\psi|$.
--   * **Exchange of parties** $\rho_{XY}\mapsto\rho_{YX}$, used to put the measured party first.
--   * **Entanglement consumption in extended state merging** (Eq. (88)) $\Gamma(X|Y)=E_F(X:Y)+S(X|Y)$, $S(X|Y)=S(XY)-S(Y)$, with $E_F$ the published entanglement of formation.
--   * For $\rho$ on $X\otimes(Y\otimes Z)$: $\rho_{X:Y}=\mathrm{tr}_Z\rho$ and $\rho_{X:Z}=\mathrm{tr}_Y\rho$.
--   * **Introducing an ancilla** on the second party: $\rho_{X:Y}\mapsto\rho_{X:ZY}=|z_0\rangle\langle z_0|_Z\otimes\rho_{XY}$, indexed $(x,(z,y))$.
--
--   **Formalization Note** Plain formulas; no optimisation and no default value.
-- source:
--   Modi, Brodutch, Cable, Paterek, Vedral, The classical-quantum boundary for correlations: discord and related measures, arXiv:1112.6238v3, Eqs. (60)-(61), p. 19; Eq. (65), p. 20; Sec. III.D.6, p. 21; Eq. (88), p. 30

import Definitions.hex_95.hex_f3.Def_ModiDiscord_Discord
import Definitions.hex_77.hex_eb.Def_MadhokDiscord_Entanglement

open scoped ComplexConjugate Kronecker Matrix

namespace ModiDiscord

/-!
# Reductions of tripartite states, the merging cost `Γ`, ancillas

Modi et al., arXiv:1112.6238v3: Koashi-Winter, Eqs. (60)-(61), p. 19; Eq. (65), p. 20;
Streltsov et al.'s no-go, Sec. III.D.6, p. 21; extended state merging, Eqs. (88)-(90), p. 30.
-/

variable {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C]

/-- `ρ_AB = tr_C |ψ⟩⟨ψ|` for a vector `ψ` of `A ⊗ B ⊗ C` (indexed `((a, b), c)`). -/
noncomputable def rhoAB (ψ : EuclideanSpace ℂ ((A × B) × C)) : Matrix (A × B) (A × B) ℂ :=
  QAlgorithms.traceRight (QAlgorithms.pureDensity ψ)

/-- `ρ_BC = tr_A |ψ⟩⟨ψ|`, indexed `(b, c)`. -/
def rhoBC (ψ : EuclideanSpace ℂ ((A × B) × C)) : Matrix (B × C) (B × C) ℂ :=
  Matrix.of fun p q => ∑ a, ψ ((a, p.1), p.2) * conj (ψ ((a, q.1), q.2))

/-- `ρ_AC = tr_B |ψ⟩⟨ψ|`, indexed `(a, c)`. -/
def rhoAC (ψ : EuclideanSpace ℂ ((A × B) × C)) : Matrix (A × C) (A × C) ℂ :=
  Matrix.of fun p q => ∑ b, ψ ((p.1, b), p.2) * conj (ψ ((q.1, b), q.2))

/-- Exchange of the two parties of a bipartite operator: `ρ_XY ↦ ρ_YX` (indexed `(y, x)`). -/
def swapParties {X Y : Type} (M : Matrix (X × Y) (X × Y) ℂ) : Matrix (Y × X) (Y × X) ℂ :=
  Matrix.reindex (Equiv.prodComm X Y) (Equiv.prodComm X Y) M

/-- **Entanglement consumption in extended state merging** `Γ(X|Y) = E_F(X:Y) + S(X|Y)`, Eq. (88),
p. 30, for a state `σ_XY`, with `S(X|Y) = S(XY) − S(Y)` and `E_F` the published
`MadhokDiscord.EoF` (finite pure-state decompositions, entropy of the first factor). -/
noncomputable def gammaMerge {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (σ : Matrix (X × Y) (X × Y) ℂ) : ℝ :=
  MadhokDiscord.EoF σ + (QAlgorithms.vnEntropy σ - QAlgorithms.vnEntropy (QAlgorithms.traceLeft σ))

/-- `ρ_{X:Y} = tr_Z ρ_{X:YZ}` for an operator on `X ⊗ (Y ⊗ Z)` (Sec. III.D.6). -/
def traceThird {X Y Z : Type} [Fintype Z] (ρ : Matrix (X × (Y × Z)) (X × (Y × Z)) ℂ) :
    Matrix (X × Y) (X × Y) ℂ :=
  Matrix.of fun p q => ∑ z, ρ (p.1, (p.2, z)) (q.1, (q.2, z))

/-- `ρ_{X:Z} = tr_Y ρ_{X:YZ}` for an operator on `X ⊗ (Y ⊗ Z)` (Sec. III.D.6). -/
def traceMiddle {X Y Z : Type} [Fintype Y] (ρ : Matrix (X × (Y × Z)) (X × (Y × Z)) ℂ) :
    Matrix (X × Z) (X × Z) ℂ :=
  Matrix.of fun p q => ∑ y, ρ (p.1, (y, p.2)) (q.1, (y, q.2))

/-- **Introducing an ancilla** (Sec. III.D.6, condition (c)): `ρ_{X:Y} ↦ ρ_{X:ZY}`, the ancilla
`Z` in the pure basis state `|z₀⟩` joined to the second party, `|z₀⟩⟨z₀|_Z ⊗ ρ_XY` indexed
`(x, (z, y))`. -/
def prependAncilla {X Y Z : Type} [DecidableEq Z] (ρ : Matrix (X × Y) (X × Y) ℂ) (z₀ : Z) :
    Matrix (X × (Z × Y)) (X × (Z × Y)) ℂ :=
  Matrix.of fun p q => if p.2.1 = z₀ ∧ q.2.1 = z₀ then ρ (p.1, p.2.2) (q.1, q.2.2) else 0

end ModiDiscord


