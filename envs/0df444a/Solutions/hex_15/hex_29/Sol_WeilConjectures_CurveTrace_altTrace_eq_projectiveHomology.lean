-- Prove2me | solution 1 for WeilConjectures.CurveTrace.altTrace_eq_projectiveHomology
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T15:33:49.946081+00:00
-- url     : https://prove2.me/submissions/d7bade4d-5cc7-411f-8a06-767845ab261f

import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Data.Finset.Max
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.Finiteness.Projective
import Definitions.hex_70.hex_5e.Def_WeilConjectures_CurveTrace_PerfectAlt
import Definitions.hex_b4.hex_c8.Def_WeilConjectures_CurveTrace_PerfectCommutator
import Definitions.hex_8f.hex_0f.Def_WeilConjectures_CurveTrace_PerfectProjectiveHomology
import Definitions.hex_46.hex_81.Def_WeilConjectures_CurveTrace_PerfectTrace
import Theorems.hex_61.hex_86.Thm_WeilConjectures_CurveTrace_altTrace_eq_of_homotopy
import Theorems.hex_16.hex_79.Thm_WeilConjectures_CurveTrace_exists_isStrictlyLE_of_isBounded
import Theorems.hex_c5.hex_1c.Thm_WeilConjectures_CurveTrace_projectiveHomologyInverse_cycles
set_option autoImplicit false

section

noncomputable section

open CategoryTheory HomologicalComplex

namespace WeilConjectures.CurveTrace

variable {R : Type*} [Ring R]

variable {C D : CochainComplex (ModuleCat R) ℤ}

variable [∀ n, Module.Finite R (C.X n)] [∀ n, Module.Projective R (C.X n)]

variable [∀ n, Module.Finite R (D.X n)] [∀ n, Module.Projective R (D.X n)]

theorem _root_.WeilConjectures.CurveTrace.altTrace_comp_comm (f : C ⟶ D) (g : D ⟶ C) : WeilConjectures.CurveTrace.altTrace (f ≫ g) = WeilConjectures.CurveTrace.altTrace (g ≫ f) :=
  finsum_congr fun n ↦ by
    rw [WeilConjectures.CurveTrace.degTrace, WeilConjectures.CurveTrace.degTrace, comp_f, comp_f, ModuleCat.hom_comp, ModuleCat.hom_comp]
    congr 1
    exact WeilConjectures.CurveTrace.hsTrace_comp_comm (f.f n).hom (g.f n).hom

section Additivity

end Additivity

end WeilConjectures.CurveTrace

end

end

section

noncomputable section

open CategoryTheory

namespace WeilConjectures.CurveTrace

variable {R : Type*} [Ring R]

variable {C D : CochainComplex (ModuleCat R) ℤ}
  [∀ n, Module.Projective R (C.X n)] [∀ n, Module.Projective R (D.X n)]


lemma _root_.WeilConjectures.CurveTrace.isKProjective_of_isBounded (hC : WeilConjectures.CurveTrace.IsBounded C) : C.IsKProjective := by
  obtain ⟨d, hd⟩ := WeilConjectures.CurveTrace.exists_isStrictlyLE_of_isBounded hC
  have : C.IsStrictlyLE d := hd
  exact CochainComplex.isKProjective_of_projective C d

end WeilConjectures.CurveTrace

end

end

section

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false

variable {R : Type*} [Ring R] (C : CochainComplex (ModuleCat R) ℤ)

variable [∀ q, Module.Projective R (C.homology q)]

omit [∀ q, Module.Projective R (C.homology q)] in

theorem _root_.WeilConjectures.CurveTrace.projectiveHomologyComplex_bounded (hC : WeilConjectures.CurveTrace.IsBounded C) :
    WeilConjectures.CurveTrace.IsBounded (WeilConjectures.CurveTrace.projectiveHomologyComplex C) := by
  obtain ⟨S, hS⟩ := hC
  refine ⟨S, fun q hq => ?_⟩
  have hqC := (ModuleCat.isZero_iff_subsingleton).2 (hS q hq)
  exact (ModuleCat.isZero_iff_subsingleton).1
    (ShortComplex.isZero_homology_of_isZero_X₂ (C.sc q) hqC)

end WeilConjectures.CurveTrace

end

end

section

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {R : Type*} [Ring R] (C : CochainComplex (ModuleCat R) ℤ)
  [∀ q, Module.Projective R (C.X q)] [∀ q, Module.Projective R (C.homology q)]

local instance _root_.WeilConjectures.CurveTrace.homologyComplexProjective (q : ℤ) :
    Module.Projective R ((WeilConjectures.CurveTrace.projectiveHomologyComplex C).X q) :=
  inferInstanceAs (Module.Projective R (C.homology q))


theorem _root_.WeilConjectures.CurveTrace.exists_projectiveHomologyEquiv (hC : WeilConjectures.CurveTrace.IsBounded C) :
    ∃ e : HomotopyEquiv (WeilConjectures.CurveTrace.projectiveHomologyComplex C) C,
      e.hom = WeilConjectures.CurveTrace.projectiveHomologyInclusion C := by
  have := WeilConjectures.CurveTrace.isKProjective_of_isBounded (C := C) hC
  have := WeilConjectures.CurveTrace.isKProjective_of_isBounded (C := WeilConjectures.CurveTrace.projectiveHomologyComplex C)
    (WeilConjectures.CurveTrace.projectiveHomologyComplex_bounded C hC)
  exact (CochainComplex.IsKProjective.quasiIso_iff (WeilConjectures.CurveTrace.projectiveHomologyInclusion C)).1
    (inferInstance : QuasiIso (WeilConjectures.CurveTrace.projectiveHomologyInclusion C))

variable (e : HomotopyEquiv (WeilConjectures.CurveTrace.projectiveHomologyComplex C) C)
  (he : e.hom = WeilConjectures.CurveTrace.projectiveHomologyInclusion C)

include he in

theorem _root_.WeilConjectures.CurveTrace.projectiveHomologyTransport_f (φ : C ⟶ C) (q : ℤ) :
    (e.hom ≫ φ ≫ e.inv).f q = homologyMap φ q := by
  rw [he]
  change WeilConjectures.CurveTrace.projectiveHomologyLift C q ≫ C.iCycles q ≫ φ.f q ≫ e.inv.f q = _
  rw [← cyclesMap_i_assoc,
    WeilConjectures.CurveTrace.projectiveHomologyInverse_cycles C e he,
    ← homologyπ_naturality, ← Category.assoc,
    WeilConjectures.CurveTrace.projectiveHomologyLift_comp, Category.id_comp]

variable [∀ q, Module.Finite R (C.X q)] [∀ q, Module.Finite R (C.homology q)]

local instance _root_.WeilConjectures.CurveTrace.homologyComplexFinite (q : ℤ) :
    Module.Finite R ((WeilConjectures.CurveTrace.projectiveHomologyComplex C).X q) :=
  inferInstanceAs (Module.Finite R (C.homology q))

theorem _root_.solution (hC : WeilConjectures.CurveTrace.IsBounded C) (φ : C ⟶ C) :
    WeilConjectures.CurveTrace.altTrace φ = ∑ᶠ q : ℤ, (q.negOnePow : ℤ) • WeilConjectures.CurveTrace.hsTrace (homologyMap φ q).hom := by
  obtain ⟨e, he⟩ := WeilConjectures.CurveTrace.exists_projectiveHomologyEquiv C hC
  have ht : WeilConjectures.CurveTrace.altTrace φ = WeilConjectures.CurveTrace.altTrace (e.hom ≫ φ ≫ e.inv) := by
    calc
      WeilConjectures.CurveTrace.altTrace φ = WeilConjectures.CurveTrace.altTrace (φ ≫ e.inv ≫ e.hom) :=
        (WeilConjectures.CurveTrace.altTrace_eq_of_homotopy hC
          ((e.homotopyInvHomId.compLeft φ).trans (Homotopy.ofEq (by simp)))).symm
      _ = WeilConjectures.CurveTrace.altTrace (e.hom ≫ φ ≫ e.inv) := (WeilConjectures.CurveTrace.altTrace_comp_comm e.hom (φ ≫ e.inv)).symm
  rw [ht, WeilConjectures.CurveTrace.altTrace]
  apply finsum_congr
  intro q
  rw [WeilConjectures.CurveTrace.degTrace, WeilConjectures.CurveTrace.projectiveHomologyTransport_f C e he]

end WeilConjectures.CurveTrace

end

end
