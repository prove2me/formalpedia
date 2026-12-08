-- Prove2me | Definitions.hex_01.hex_be.Def_SmithSmolinAddExt_NoCloning
-- name    : SmithSmolinAddExt_NoCloning
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:54:09.996397+00:00
-- url     : https://prove2.me/theorems/01bec89d-af69-516c-999e-d7461a6ba42f
-- title:
--   The no-cloning isometry $V:A\to F_1F_2C_1C_2$ and the channel $\mathcal T(\rho)=\mathrm{Tr}_{F_2C_2}V\rho V^\dagger$
-- statement:
--   Let $U:A\to BE$ be the (canonical) isometric extension of $\mathcal N$, $d=\max(d_B,d_E)$, and $F_1=F_2=\mathbb C^d$ with $B\subset F_1$, $E\subset F_2$ embedded by injections of the standard bases. The isometry
--   $$V|\varphi\rangle=\tfrac1{\sqrt2}U|\varphi\rangle|01\rangle_{C_1C_2}+\tfrac1{\sqrt2}\big(\mathrm{SWAP}_{F_1F_2}U|\varphi\rangle\big)|10\rangle_{C_1C_2},$$
--   $C_1,C_2$ qubits, and the map $\mathcal T(\rho)=\mathrm{Tr}_{F_2C_2}V\rho V^\dagger$ from $A$ to $F_1C_1$.
--
--   **Formalization Note** The output factors of $V$ are ordered $(F_1,C_1)\times(F_2,C_2)$ so that $\mathrm{Tr}_{F_2C_2}$ is the partial trace over the second factor; the embeddings are `Fin.castLE ∘ Fintype.equivFin`.
-- source:
--   Smith, Smolin, Additive extensions of a quantum channel, arXiv:0712.2471v1, Section III.B, PDF p. 2

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_74.hex_1d.Def_WildeQIT_Degradable_isometricExtension

/-!
Smith, Smolin, *Additive extensions of a quantum channel*, arXiv:0712.2471v1, Section III.B
(no-cloning bounds), PDF p. 2: the isometry `V : A → F₁F₂C₁C₂` and the channel
`T(ρ) = Tr_{F₂C₂} V ρ V†` built from an isometric extension `U : A → BE` of `N`.
-/

open Matrix

namespace SmithSmolinAddExt

open WildeQIT

variable {a b : Type} [Fintype a] [Fintype b] [DecidableEq a]

/-- `d = max(d_B, d_E)` (PDF p. 2), `E = N.ι` the environment of the canonical isometric
extension. -/
def noCloneDim (N : QChannel a b) : ℕ := max (Fintype.card b) (Fintype.card N.ι)

open Classical in
/-- The embedding `B ⊂ F₁ = ℂ^d` (basis vector `|y⟩ ↦ |e_B(y)⟩`, an injective map of bases). -/
noncomputable def embB (N : QChannel a b) (y : b) : Fin (noCloneDim N) :=
  Fin.castLE (le_max_left _ _) (Fintype.equivFin b y)

open Classical in
/-- The embedding `E ⊂ F₂ = ℂ^d` (basis vector `|e⟩ ↦ |e_E(e)⟩`, an injective map of bases). -/
noncomputable def embE (N : QChannel a b) (e : N.ι) : Fin (noCloneDim N) :=
  Fin.castLE (le_max_right _ _) (Fintype.equivFin N.ι e)

open Classical in
/-- The isometric extension `U : A → BE` of `N` (the canonical one,
`WildeQIT.Degradable.isometricExtension`) followed by the embeddings `B ⊂ F₁`, `E ⊂ F₂`:
an operator `A → F₁F₂`. -/
noncomputable def liftedIso (N : QChannel a b) :
    Matrix (Fin (noCloneDim N) × Fin (noCloneDim N)) a ℂ :=
  Matrix.of fun f x => ∑ y : b, ∑ e : N.ι,
    if embB N y = f.1 ∧ embE N e = f.2 then WildeQIT.Degradable.isometricExtension N (y, e) x
    else 0

/-- **The isometry `V`** of Section III.B (PDF p. 2):
`V|φ⟩ = (1/√2) U|φ⟩|01⟩_{C₁C₂} + (1/√2) (SWAP_{F₁F₂} U|φ⟩)|10⟩_{C₁C₂}`, `C₁, C₂` qubits. The
output factors are ordered `(F₁, C₁) × (F₂, C₂)`, so that `Tr_{F₂C₂}` is the partial trace over the
second factor. -/
noncomputable def noCloneIso (N : QChannel a b) :
    Matrix ((Fin (noCloneDim N) × Fin 2) × (Fin (noCloneDim N) × Fin 2)) a ℂ :=
  Matrix.of fun f x =>
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
      ((if f.1.2 = 0 ∧ f.2.2 = 1 then liftedIso N (f.1.1, f.2.1) x else 0) +
       (if f.1.2 = 1 ∧ f.2.2 = 0 then liftedIso N (f.2.1, f.1.1) x else 0))

/-- **The channel `T(ρ) = Tr_{F₂C₂} V ρ V†`** of Section III.B (PDF p. 2), from `A` to `F₁C₁`, as a map
on operators. -/
noncomputable def noCloneMap (N : QChannel a b) (ρ : Matrix a a ℂ) :
    Matrix (Fin (noCloneDim N) × Fin 2) (Fin (noCloneDim N) × Fin 2) ℂ :=
  WildeQIT.partialTraceRight (noCloneIso N * ρ * (noCloneIso N)ᴴ)

end SmithSmolinAddExt


