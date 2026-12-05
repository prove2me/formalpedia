-- Prove2me | Definitions.hex_46.hex_81.Def_WeilConjectures_CurveTrace_PerfectTrace
-- name    : WeilConjectures_CurveTrace_PerfectTrace
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:03:43.667223+00:00
-- url     : https://prove2.me/theorems/46818a1d-0c32-563f-a660-9e1b73997f2c
-- title:
--   Hattori–Stallings trace of finitely generated projective modules
-- statement:
--   Let $R$ be a ring and $M$ a finitely generated projective left $R$-module. For a dual basis $(x_i,\varphi_i)$ of $M$ and $f\in\operatorname{End}_R(M)$, the class of $\sum_i\varphi_i(f(x_i))$ in $R/[R,R]$ does not depend on the dual basis; this is `hsTrace f`. It is additive, and $\operatorname{tr}(gf)=\operatorname{tr}(fg)$ for $f:M\to N$, $g:N\to M$ (`hsTrace_comp_comm`); hence it is invariant under conjugation.
-- source:
--   A. Hattori, Rank element of a projective module, Nagoya Math. J. 25 (1965); J. Stallings, Centerless groups — an algebraic formulation of Gottlieb's theorem, Topology 4 (1965); not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.Finiteness.Projective
import Definitions.hex_b4.hex_c8.Def_WeilConjectures_CurveTrace_PerfectCommutator

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Hattori–Stallings trace of finitely generated projective modules -/

noncomputable section

open LinearMap

namespace WeilConjectures.CurveTrace

variable {R M N A B C : Type*} [Ring R]

section Dual

variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

structure DualBasis (ι : Type*) [Fintype ι] where
  base : ι → M
  coord : ι → M →ₗ[R] R
  sum_coord : ∀ m, m = ∑ i, coord i m • base i

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def DualBasis.rawTrace (b : DualBasis ι (R := R) (M := M)) (f : M →ₗ[R] M) : R :=
  ∑ i, b.coord i (f (b.base i))

def DualBasis.trace (b : DualBasis ι (R := R) (M := M)) (f : M →ₗ[R] M) : TraceQuot (R := R) :=
  traceQuotMk (b.rawTrace f)

lemma DualBasis.rawTrace_add (b : DualBasis ι (R := R) (M := M)) (f g : M →ₗ[R] M) :
    b.rawTrace (f + g) = b.rawTrace f + b.rawTrace g := by
  unfold rawTrace
  simp [add_apply, map_add, Finset.sum_add_distrib]

lemma DualBasis.rawTrace_zero (b : DualBasis ι (R := R) (M := M)) :
    b.rawTrace (0 : M →ₗ[R] M) = 0 := by
  unfold rawTrace
  simp

lemma DualBasis.rawTrace_neg (b : DualBasis ι (R := R) (M := M)) (f : M →ₗ[R] M) :
    b.rawTrace (-f) = -b.rawTrace f := by
  unfold rawTrace
  simp [neg_apply, map_neg, Finset.sum_neg_distrib]

theorem DualBasis.rawTrace_sub_mem (b : DualBasis ι (R := R) (M := M))
    (c : DualBasis κ (R := R) (M := M)) (f : M →ₗ[R] M) :
    b.rawTrace f - c.rawTrace f ∈ commutatorAddSubgroup (R := R) := by
  have hb : ∀ i, b.coord i (f (b.base i)) =
      ∑ j, c.coord j (b.base i) * b.coord i (f (c.base j)) := by
    intro i
    calc
      b.coord i (f (b.base i))
          = b.coord i (f (∑ j, c.coord j (b.base i) • c.base j)) := by
            conv_lhs => rw [c.sum_coord (b.base i)]
      _ = b.coord i (∑ j, c.coord j (b.base i) • f (c.base j)) := by
            congr 1
            rw [map_sum]
            refine Finset.sum_congr rfl fun j _ => map_smul f _ _
      _ = ∑ j, b.coord i (c.coord j (b.base i) • f (c.base j)) := map_sum (b.coord i) _ _
      _ = ∑ j, c.coord j (b.base i) * b.coord i (f (c.base j)) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [map_smul, smul_eq_mul]
  have hc : ∀ j, c.coord j (f (c.base j)) =
      ∑ i, b.coord i (f (c.base j)) * c.coord j (b.base i) := by
    intro j
    calc
      c.coord j (f (c.base j))
          = c.coord j (∑ i, b.coord i (f (c.base j)) • b.base i) := by
            conv_lhs => rw [b.sum_coord (f (c.base j))]
      _ = ∑ i, c.coord j (b.coord i (f (c.base j)) • b.base i) := map_sum (c.coord j) _ _
      _ = ∑ i, b.coord i (f (c.base j)) * c.coord j (b.base i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_smul, smul_eq_mul]
  have hb' : b.rawTrace f =
      ∑ i, ∑ j, c.coord j (b.base i) * b.coord i (f (c.base j)) := by
    unfold rawTrace
    simp_rw [hb]
  have hc' : c.rawTrace f =
      ∑ i, ∑ j, b.coord i (f (c.base j)) * c.coord j (b.base i) := by
    unfold rawTrace
    simp_rw [hc]
    exact Finset.sum_comm
  rw [hb', hc', ← Finset.sum_sub_distrib]
  refine AddSubgroup.sum_mem _ fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine AddSubgroup.sum_mem _ fun j _ => ?_
  exact ringCommutator_mem (c.coord j (b.base i)) (b.coord i (f (c.base j)))

theorem DualBasis.trace_eq_trace (b : DualBasis ι (R := R) (M := M))
    (c : DualBasis κ (R := R) (M := M)) (f : M →ₗ[R] M) :
    b.trace f = c.trace f := by
  rw [trace, trace, ← sub_eq_zero, ← map_sub, traceQuotMk, QuotientAddGroup.mk'_apply,
    QuotientAddGroup.eq_zero_iff]
  exact rawTrace_sub_mem b c f

theorem DualBasis.rawTrace_comp_sub_mem (b : DualBasis ι (R := R) (M := M))
    (c : DualBasis κ (R := R) (M := N)) (f : M →ₗ[R] N) (g : N →ₗ[R] M) :
    b.rawTrace (g.comp f) - c.rawTrace (f.comp g) ∈ commutatorAddSubgroup (R := R) := by
  have hb : ∀ i, b.coord i (g (f (b.base i))) =
      ∑ j, c.coord j (f (b.base i)) * b.coord i (g (c.base j)) := by
    intro i
    calc
      b.coord i (g (f (b.base i)))
          = b.coord i (g (∑ j, c.coord j (f (b.base i)) • c.base j)) := by
            conv_lhs => rw [c.sum_coord (f (b.base i))]
      _ = b.coord i (∑ j, c.coord j (f (b.base i)) • g (c.base j)) := by
            congr 1
            rw [map_sum]
            refine Finset.sum_congr rfl fun j _ => map_smul g _ _
      _ = ∑ j, b.coord i (c.coord j (f (b.base i)) • g (c.base j)) := map_sum (b.coord i) _ _
      _ = ∑ j, c.coord j (f (b.base i)) * b.coord i (g (c.base j)) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [map_smul, smul_eq_mul]
  have hc : ∀ j, c.coord j (f (g (c.base j))) =
      ∑ i, b.coord i (g (c.base j)) * c.coord j (f (b.base i)) := by
    intro j
    calc
      c.coord j (f (g (c.base j)))
          = c.coord j (f (∑ i, b.coord i (g (c.base j)) • b.base i)) := by
            conv_lhs => rw [b.sum_coord (g (c.base j))]
      _ = c.coord j (∑ i, b.coord i (g (c.base j)) • f (b.base i)) := by
            congr 1
            rw [map_sum]
            refine Finset.sum_congr rfl fun i _ => map_smul f _ _
      _ = ∑ i, c.coord j (b.coord i (g (c.base j)) • f (b.base i)) := map_sum (c.coord j) _ _
      _ = ∑ i, b.coord i (g (c.base j)) * c.coord j (f (b.base i)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_smul, smul_eq_mul]
  have hb' : b.rawTrace (g.comp f) =
      ∑ i, ∑ j, c.coord j (f (b.base i)) * b.coord i (g (c.base j)) := by
    unfold rawTrace
    simp only [comp_apply]
    simp_rw [hb]
  have hc' : c.rawTrace (f.comp g) =
      ∑ i, ∑ j, b.coord i (g (c.base j)) * c.coord j (f (b.base i)) := by
    unfold rawTrace
    simp only [comp_apply]
    simp_rw [hc]
    exact Finset.sum_comm
  rw [hb', hc', ← Finset.sum_sub_distrib]
  refine AddSubgroup.sum_mem _ fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine AddSubgroup.sum_mem _ fun j _ => ?_
  exact ringCommutator_mem (c.coord j (f (b.base i))) (b.coord i (g (c.base j)))

theorem DualBasis.trace_comp_comm (b : DualBasis ι (R := R) (M := M))
    (c : DualBasis κ (R := R) (M := N)) (f : M →ₗ[R] N) (g : N →ₗ[R] M) :
    b.trace (g.comp f) = c.trace (f.comp g) := by
  rw [trace, trace, ← sub_eq_zero, ← map_sub, traceQuotMk, QuotientAddGroup.mk'_apply,
    QuotientAddGroup.eq_zero_iff]
  exact rawTrace_comp_sub_mem b c f g

end Dual

section Chosen

variable [AddCommGroup M] [Module R M]

structure SomeDualBasis where
  {ι : Type*}
  [fintype : Fintype ι]
  toDualBasis : DualBasis ι (R := R) (M := M)

attribute [instance] SomeDualBasis.fintype

def SomeDualBasis.trace (b : SomeDualBasis (R := R) (M := M)) (f : M →ₗ[R] M) :
    TraceQuot (R := R) :=
  b.toDualBasis.trace f

theorem SomeDualBasis.trace_eq_trace (b c : SomeDualBasis (R := R) (M := M)) (f : M →ₗ[R] M) :
    b.trace f = c.trace f :=
  DualBasis.trace_eq_trace b.toDualBasis c.toDualBasis f

def SomeDualBasis.ofFiniteProjective [Module.Finite R M] [Module.Projective R M] :
    SomeDualBasis (R := R) (M := M) :=
  let e := Module.Finite.exists_comp_eq_id_of_projective (R := R) (M := M)
  let n : ℕ := e.choose
  let f : (Fin n → R) →ₗ[R] M := e.choose_spec.choose
  let g : M →ₗ[R] Fin n → R := e.choose_spec.choose_spec.choose
  have hfg : f.comp g = LinearMap.id := e.choose_spec.choose_spec.choose_spec.2.2
  { ι := Fin n
    toDualBasis :=
      { base := fun i => f (Pi.single i 1)
        coord := fun i => (LinearMap.proj i).comp g
        sum_coord := by
          intro m
          have hvec : g m = ∑ i : Fin n, (g m) i • Pi.single i (1 : R) := by
            ext j
            simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
            rw [Finset.sum_eq_single j]
            · simp [smul_eq_mul]
            · intro i _ hij
              rw [if_neg (Ne.symm hij), smul_zero]
            · intro hj
              exact absurd (Finset.mem_univ j) hj
          calc
            m = f (g m) := (LinearMap.congr_fun hfg m).symm
            _ = f (∑ i, (g m) i • Pi.single i (1 : R)) := by
                conv_lhs => rw [hvec]
            _ = ∑ i, (g m) i • f (Pi.single i (1 : R)) := by
                rw [map_sum]
                refine Finset.sum_congr rfl fun i _ => map_smul f _ _
            _ = ∑ i, ((LinearMap.proj i).comp g) m • f (Pi.single i 1) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                simp [comp_apply, proj_apply] } }

end Chosen

section Trace

variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C]

def hsTrace [Module.Finite R M] [Module.Projective R M] (f : M →ₗ[R] M) : TraceQuot (R := R) :=
  (SomeDualBasis.ofFiniteProjective (R := R) (M := M)).trace f

theorem hsTrace_eq_of_dualBasis [Module.Finite R M] [Module.Projective R M]
    {ι : Type*} [Fintype ι] (b : DualBasis ι (R := R) (M := M)) (f : M →ₗ[R] M) :
    hsTrace f = b.trace f :=
  SomeDualBasis.trace_eq_trace _ ⟨b⟩ f

theorem hsTrace_add [Module.Finite R M] [Module.Projective R M] (f g : M →ₗ[R] M) :
    hsTrace (f + g) = hsTrace f + hsTrace g := by
  unfold hsTrace SomeDualBasis.trace DualBasis.trace
  rw [DualBasis.rawTrace_add, map_add]

theorem hsTrace_zero [Module.Finite R M] [Module.Projective R M] :
    hsTrace (0 : M →ₗ[R] M) = 0 := by
  rw [hsTrace, SomeDualBasis.trace, DualBasis.trace, DualBasis.rawTrace_zero, map_zero]

theorem hsTrace_neg [Module.Finite R M] [Module.Projective R M] (f : M →ₗ[R] M) :
    hsTrace (-f) = -hsTrace f := by
  rw [hsTrace, SomeDualBasis.trace, DualBasis.trace, DualBasis.rawTrace_neg, map_neg]
  rfl

theorem hsTrace_comp_comm [Module.Finite R M] [Module.Projective R M]
    [Module.Finite R N] [Module.Projective R N] (f : M →ₗ[R] N) (g : N →ₗ[R] M) :
    hsTrace (g.comp f) = hsTrace (f.comp g) :=
  DualBasis.trace_comp_comm
    (SomeDualBasis.ofFiniteProjective (R := R) (M := M)).toDualBasis
    (SomeDualBasis.ofFiniteProjective (R := R) (M := N)).toDualBasis f g

theorem hsTrace_conj [Module.Finite R M] [Module.Projective R M]
    [Module.Finite R N] [Module.Projective R N] (e : M ≃ₗ[R] N) (f : M →ₗ[R] M) :
    hsTrace ((e.toLinearMap.comp f).comp e.symm.toLinearMap) = hsTrace f := by
  rw [hsTrace_comp_comm (e.symm.toLinearMap) (e.toLinearMap.comp f)]
  congr 1
  ext x
  simp

end Trace

end WeilConjectures.CurveTrace


