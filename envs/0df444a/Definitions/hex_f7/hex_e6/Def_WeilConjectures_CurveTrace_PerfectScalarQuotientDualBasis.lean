-- Prove2me | Definitions.hex_f7.hex_e6.Def_WeilConjectures_CurveTrace_PerfectScalarQuotientDualBasis
-- name    : WeilConjectures_CurveTrace_PerfectScalarQuotientDualBasis
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:08:09.16368+00:00
-- url     : https://prove2.me/theorems/f7e64439-78b6-58c2-95af-3208f7d724a3
-- title:
--   Reduction of a dual basis of a module along a surjective semilinear map whose kernel consists of multiples of an integer vanishing in the target ring
-- statement:
--   Let $\delta\colon R\to S$ be a surjective ring homomorphism, $M$ an $R$-module, $N$ an $S$-module and $u\colon M\to N$ a surjective $\delta$-semilinear map. Let $m$ be a natural number with $m=0$ in $S$, and assume that every element of the kernel of $u$ is of the form $m\cdot y$ with $y\in M$.
--
--   - `ScalarQuotientTrace.coordinate_kernel`: for every $R$-linear form $\varphi\colon M\to R$, $\delta\circ\varphi$ vanishes on the kernel of $u$.
--   - `ScalarQuotientTrace.reducedDualBasis`: for a dual basis $(b_i,\varphi_i)$ of $M$ over $R$ indexed by a finite set, the dual basis of $N$ over $S$ with elements $u(b_i)$ and linear forms $\bar\varphi_i$ determined by $\bar\varphi_i(u(x))=\delta(\varphi_i(x))$.
--
--   **Formalization Note.** The rings need not be commutative. `DualBasis` is the structure of this project used to compute traces. In the compiled signatures, some hypotheses declared as variables in the file are absent: `(hδ : Function.Surjective δ)` is not a hypothesis of `coordinate_kernel`; `(hu : Function.Surjective u)` is not a hypothesis of `coordinate_kernel`.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.Finiteness.Projective
import Definitions.hex_52.hex_a3.Def_WeilConjectures_CurveTrace_PerfectScalarQuotientCoordinate
import Definitions.hex_46.hex_81.Def_WeilConjectures_CurveTrace_PerfectTrace
set_option autoImplicit false

noncomputable section

namespace WeilConjectures.CurveTrace.ScalarQuotientTrace

variable {R S M N : Type*} [Ring R] [Ring S]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
  (δ : R →+* S) (hδ : Function.Surjective δ)
  (u : M →ₛₗ[δ] N) (hu : Function.Surjective u)
  (m : ℕ) (hm : (m : S) = 0)
  (hker : ∀ x, u x = 0 → ∃ y : M, m • y = x)

include m hm hker in
theorem _root_.WeilConjectures.CurveTrace.ScalarQuotientTrace.coordinate_kernel (φ : M →ₗ[R] R) :
    u.toAddMonoidHom.ker ≤ (δ.toAddMonoidHom.comp φ.toAddMonoidHom).ker := by
  intro x hx
  obtain ⟨y, hy⟩ := hker x hx
  change δ (φ x) = 0
  rw [← hy, map_nsmul, map_nsmul, nsmul_eq_mul, hm, zero_mul]

def _root_.WeilConjectures.CurveTrace.ScalarQuotientTrace.reducedDualBasis {ι : Type*} [Fintype ι] (b : WeilConjectures.CurveTrace.DualBasis ι (R := R) (M := M)) :
    WeilConjectures.CurveTrace.DualBasis ι (R := S) (M := N) where
  base i := u (b.base i)
  coord i := WeilConjectures.CurveTrace.ScalarQuotientTrace.coordinate δ hδ u hu (b.coord i) (WeilConjectures.CurveTrace.ScalarQuotientTrace.coordinate_kernel δ u m hm hker (b.coord i))
  sum_coord y := by
    obtain ⟨x, rfl⟩ := hu y
    conv_lhs => rw [b.sum_coord x]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [u.map_smulₛₗ, WeilConjectures.CurveTrace.ScalarQuotientTrace.coordinate_apply]

end WeilConjectures.CurveTrace.ScalarQuotientTrace

end


