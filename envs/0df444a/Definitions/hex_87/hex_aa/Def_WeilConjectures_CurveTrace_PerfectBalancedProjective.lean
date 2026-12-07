-- Prove2me | Definitions.hex_87.hex_aa.Def_WeilConjectures_CurveTrace_PerfectBalancedProjective
-- name    : WeilConjectures_CurveTrace_PerfectBalancedProjective
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:05:31.16273+00:00
-- url     : https://prove2.me/theorems/87aa6c8d-e92f-5882-a7ed-7a87c0591960
-- title:
--   A balanced tensor product of finite projective modules is finite projective, by an explicit dual basis
-- statement:
--   A *dual basis* of a module $P$ over a ring $R$, indexed by a finite set $I$ (`DualBasis`), is a family of elements $b_i\in P$ and linear forms $\varphi_i\colon P\to R$ with $x=\sum_i\varphi_i(x)\,b_i$ for all $x$. Let $k$ be a commutative ring, $A$ a $k$-algebra, $M$ a right $A$-module (a module over $A^{\mathrm{op}}$) and $N$ a left $A$-module, both compatible with $k$. The balanced tensor product $M\otimes_A N$ (`Balanced.Tensor`) is a $k$-module.
--
--   - `DualBasis.reconstruct`: for a dual basis of a $k$-module $P$, the $k$-linear map $k^I\to P$, $(c_i)\mapsto\sum_i c_i b_i$.
--   - `DualBasis.reconstruct_coord`: it is a retraction of $x\mapsto(\varphi_i(x))_i$.
--   - `DualBasis.finite`, `DualBasis.projective`: a $k$-module with a dual basis is finite and projective.
--   - `Balanced.coordBilinear`, `Balanced.coord`: for dual bases $(b_i,\varphi_i)$ of $M$ over $A^{\mathrm{op}}$ and $(c_j,\psi_j)$ of $N$ over $k$, the $k$-linear form on $M\otimes_AN$ with $m\otimes n\mapsto\psi_j(\varphi_i(m)\cdot n)$; `coordBilinear_apply`, `coordBilinear_balance`, `coord_mk` give its values and its $A$-balance.
--   - `Balanced.expand_mk`: $m\otimes n=\sum_{i,j}\mathrm{coord}_{ij}(m\otimes n)\,(b_i\otimes c_j)$.
--   - `Balanced.dualBasis`: the dual basis of $M\otimes_AN$ over $k$ indexed by $I\times J$, with elements $b_i\otimes c_j$.
--   - `Balanced.finite_tensor`, `Balanced.projective_tensor`: if $M$ is finite projective over $A^{\mathrm{op}}$ and $N$ is finite projective over $k$, then $M\otimes_AN$ is finite and projective over $k$.
--
--   **Formalization Note.** In the dual bases of $N$ the coefficient ring is $k$, not $A$: $N$ is only assumed finite projective over $k$. The element $\varphi_i(m)\in A^{\mathrm{op}}$ acts on $n$ through `MulOpposite.unop`.
-- source:
--   Auxiliary statement of this formalization (standard homological algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Module.Equiv.Opposite
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.Finiteness.Projective
import Definitions.hex_b6.hex_d6.Def_WeilConjectures_CurveTrace_PerfectBalanced
import Definitions.hex_46.hex_81.Def_WeilConjectures_CurveTrace_PerfectTrace
set_option autoImplicit false

noncomputable section

namespace WeilConjectures.CurveTrace

section Split

variable {k P ι : Type*} [CommRing k] [AddCommGroup P] [Module k P] [Fintype ι]

def _root_.WeilConjectures.CurveTrace.DualBasis.reconstruct (b : WeilConjectures.CurveTrace.DualBasis ι (R := k) (M := P)) : (ι → k) →ₗ[k] P :=
  ∑ i, (LinearMap.proj i).smulRight (b.base i)

lemma _root_.WeilConjectures.CurveTrace.DualBasis.reconstruct_coord (b : WeilConjectures.CurveTrace.DualBasis ι (R := k) (M := P)) :
    b.reconstruct.comp (LinearMap.pi b.coord) = LinearMap.id := by
  ext x
  simpa [WeilConjectures.CurveTrace.DualBasis.reconstruct] using (b.sum_coord x).symm

theorem _root_.WeilConjectures.CurveTrace.DualBasis.finite (b : WeilConjectures.CurveTrace.DualBasis ι (R := k) (M := P)) : Module.Finite k P := by
  apply Module.Finite.of_surjective b.reconstruct
  intro x
  exact ⟨(LinearMap.pi b.coord) x, LinearMap.congr_fun b.reconstruct_coord x⟩

theorem _root_.WeilConjectures.CurveTrace.DualBasis.projective (b : WeilConjectures.CurveTrace.DualBasis ι (R := k) (M := P)) :
    Module.Projective k P :=
  Module.Projective.of_split (LinearMap.pi b.coord) b.reconstruct b.reconstruct_coord

end Split

namespace Balanced

variable {k A M N ι κ : Type*} [CommRing k] [Ring A] [Algebra k A]
  [AddCommGroup M] [Module k M] [Module Aᵐᵒᵖ M] [IsScalarTower k Aᵐᵒᵖ M]
  [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]
  [Fintype ι] [Fintype κ]


def _root_.WeilConjectures.CurveTrace.Balanced.coordBilinear (b : WeilConjectures.CurveTrace.DualBasis ι (R := Aᵐᵒᵖ) (M := M))
    (c : WeilConjectures.CurveTrace.DualBasis κ (R := k) (M := N)) (i : ι) (j : κ) : M →ₗ[k] N →ₗ[k] k :=
  ((Algebra.lsmul k k N).toLinearMap.comp
    ((MulOpposite.opLinearEquiv k (M := A)).symm.toLinearMap.comp
      ((b.coord i).restrictScalars k))).compr₂ (c.coord j)

@[simp] lemma _root_.WeilConjectures.CurveTrace.Balanced.coordBilinear_apply (b : WeilConjectures.CurveTrace.DualBasis ι (R := Aᵐᵒᵖ) (M := M))
    (c : WeilConjectures.CurveTrace.DualBasis κ (R := k) (M := N)) (i : ι) (j : κ) (m : M) (n : N) :
    WeilConjectures.CurveTrace.Balanced.coordBilinear b c i j m n = c.coord j (MulOpposite.unop (b.coord i m) • n) := rfl

lemma _root_.WeilConjectures.CurveTrace.Balanced.coordBilinear_balance (b : WeilConjectures.CurveTrace.DualBasis ι (R := Aᵐᵒᵖ) (M := M))
    (c : WeilConjectures.CurveTrace.DualBasis κ (R := k) (M := N)) (i : ι) (j : κ) (a : A) (m : M) (n : N) :
    WeilConjectures.CurveTrace.Balanced.coordBilinear b c i j (MulOpposite.op a • m) n =
      WeilConjectures.CurveTrace.Balanced.coordBilinear b c i j m (a • n) := by
  simp only [WeilConjectures.CurveTrace.Balanced.coordBilinear_apply, map_smul, smul_eq_mul,
    MulOpposite.unop_mul, MulOpposite.unop_op, mul_smul]

def _root_.WeilConjectures.CurveTrace.Balanced.coord (b : WeilConjectures.CurveTrace.DualBasis ι (R := Aᵐᵒᵖ) (M := M))
    (c : WeilConjectures.CurveTrace.DualBasis κ (R := k) (M := N)) (i : ι) (j : κ) : WeilConjectures.CurveTrace.Balanced.Tensor k A M N →ₗ[k] k :=
  WeilConjectures.CurveTrace.Balanced.lift (WeilConjectures.CurveTrace.Balanced.coordBilinear b c i j) (WeilConjectures.CurveTrace.Balanced.coordBilinear_balance b c i j)

@[simp] lemma _root_.WeilConjectures.CurveTrace.Balanced.coord_mk (b : WeilConjectures.CurveTrace.DualBasis ι (R := Aᵐᵒᵖ) (M := M))
    (c : WeilConjectures.CurveTrace.DualBasis κ (R := k) (M := N)) (i : ι) (j : κ) (m : M) (n : N) :
    WeilConjectures.CurveTrace.Balanced.coord b c i j (WeilConjectures.CurveTrace.Balanced.mk k A M N m n) = c.coord j (MulOpposite.unop (b.coord i m) • n) := rfl

lemma _root_.WeilConjectures.CurveTrace.Balanced.expand_mk (b : WeilConjectures.CurveTrace.DualBasis ι (R := Aᵐᵒᵖ) (M := M))
    (c : WeilConjectures.CurveTrace.DualBasis κ (R := k) (M := N)) (m : M) (n : N) :
    WeilConjectures.CurveTrace.Balanced.mk k A M N m n =
      ∑ i, ∑ j, WeilConjectures.CurveTrace.Balanced.coord b c i j (WeilConjectures.CurveTrace.Balanced.mk k A M N m n) • WeilConjectures.CurveTrace.Balanced.mk k A M N (b.base i) (c.base j) := by
  calc
    WeilConjectures.CurveTrace.Balanced.mk k A M N m n = ∑ i, WeilConjectures.CurveTrace.Balanced.mk k A M N (b.coord i m • b.base i) n := by
      conv_lhs => rw [b.sum_coord m]
      simp only [map_sum, LinearMap.sum_apply]
    _ = ∑ i, WeilConjectures.CurveTrace.Balanced.mk k A M N (b.base i) (MulOpposite.unop (b.coord i m) • n) := by
      apply Finset.sum_congr rfl
      intro i _
      exact WeilConjectures.CurveTrace.Balanced.mk_balance (MulOpposite.unop (b.coord i m)) (b.base i) n
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      conv_lhs => rw [c.sum_coord (MulOpposite.unop (b.coord i m) • n)]
      simp only [map_sum, map_smul, WeilConjectures.CurveTrace.Balanced.coord_mk]


def _root_.WeilConjectures.CurveTrace.Balanced.dualBasis (b : WeilConjectures.CurveTrace.DualBasis ι (R := Aᵐᵒᵖ) (M := M))
    (c : WeilConjectures.CurveTrace.DualBasis κ (R := k) (M := N)) : WeilConjectures.CurveTrace.DualBasis (ι × κ) (R := k) (M := WeilConjectures.CurveTrace.Balanced.Tensor k A M N) where
  base ij := WeilConjectures.CurveTrace.Balanced.mk k A M N (b.base ij.1) (c.base ij.2)
  coord ij := WeilConjectures.CurveTrace.Balanced.coord b c ij.1 ij.2
  sum_coord z := by
    obtain ⟨x, rfl⟩ := (WeilConjectures.CurveTrace.Balanced.relations k A M N).mkQ_surjective z
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul m n =>
      change WeilConjectures.CurveTrace.Balanced.mk k A M N m n = _
      rw [Fintype.sum_prod_type]
      exact WeilConjectures.CurveTrace.Balanced.expand_mk b c m n
    | add x y hx hy =>
      simp only [map_add, add_smul, Finset.sum_add_distrib]
      exact congrArg₂ (· + ·) hx hy

theorem _root_.WeilConjectures.CurveTrace.Balanced.finite_tensor [Module.Finite Aᵐᵒᵖ M] [Module.Projective Aᵐᵒᵖ M]
    [Module.Finite k N] [Module.Projective k N] : Module.Finite k (WeilConjectures.CurveTrace.Balanced.Tensor k A M N) := by
  let b := WeilConjectures.CurveTrace.SomeDualBasis.ofFiniteProjective (R := Aᵐᵒᵖ) (M := M)
  let c := WeilConjectures.CurveTrace.SomeDualBasis.ofFiniteProjective (R := k) (M := N)
  exact (WeilConjectures.CurveTrace.Balanced.dualBasis b.toDualBasis c.toDualBasis).finite

theorem _root_.WeilConjectures.CurveTrace.Balanced.projective_tensor [Module.Finite Aᵐᵒᵖ M] [Module.Projective Aᵐᵒᵖ M]
    [Module.Finite k N] [Module.Projective k N] : Module.Projective k (WeilConjectures.CurveTrace.Balanced.Tensor k A M N) := by
  let b := WeilConjectures.CurveTrace.SomeDualBasis.ofFiniteProjective (R := Aᵐᵒᵖ) (M := M)
  let c := WeilConjectures.CurveTrace.SomeDualBasis.ofFiniteProjective (R := k) (M := N)
  exact (WeilConjectures.CurveTrace.Balanced.dualBasis b.toDualBasis c.toDualBasis).projective

end Balanced

end WeilConjectures.CurveTrace

end


