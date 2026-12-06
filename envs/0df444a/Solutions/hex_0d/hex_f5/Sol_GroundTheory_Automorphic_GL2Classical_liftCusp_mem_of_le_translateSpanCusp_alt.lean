-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.liftCusp_mem_of_le_translateSpanCusp_alt
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T04:19:23.173501+00:00
-- url     : https://prove2.me/submissions/8cee7129-e9ca-4b34-9aba-658f1e838663

import Mathlib
import Definitions.hex_e5.hex_61.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslates
import Definitions.hex_b4.hex_34.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslatesIrreducible
import Definitions.hex_5b.hex_4c.Def_GroundTheory_AutomorphicForms_UnitaryRepresentations_IsInvariantIffCommuteStarProjection
import Theorems.hex_74.hex_d5.Thm_GroundTheory_Automorphic_GL2Classical_coe_mem_translateSpan
import Theorems.hex_94.hex_33.Thm_GroundTheory_Automorphic_GL2Classical_coe_sum_heckeFin
import Theorems.hex_de.hex_e4.Thm_GroundTheory_Automorphic_GL2Classical_cuspToL2_finRepCusp
import Theorems.hex_49.hex_d2.Thm_GroundTheory_Automorphic_GL2Classical_eq_smul_of_eigen
import Theorems.hex_08.hex_09.Thm_GroundTheory_Automorphic_GL2Classical_eq_zero_of_cuspFormLp_eq_zero
import Theorems.hex_7b.hex_94.Thm_GroundTheory_Automorphic_GL2Classical_exists_cuspForm_of_mem_translateSpan
import Theorems.hex_08.hex_8c.Thm_GroundTheory_Automorphic_GL2Classical_finiteDimensional_translateSpanCusp_fixed
import Theorems.hex_4d.hex_1a.Thm_GroundTheory_Automorphic_GL2Classical_finite_range_of_isOpen_stabilizer
import Theorems.hex_dc.hex_5c.Thm_GroundTheory_Automorphic_GL2Classical_heckeCusp_toSlashInvariantForm
import Theorems.hex_60.hex_00.Thm_GroundTheory_Automorphic_GL2Classical_heckeSum_liftEquiv
import Theorems.hex_44.hex_f9.Thm_GroundTheory_Automorphic_GL2Classical_isCompact_Gamma0Level
import Theorems.hex_f3.hex_c5.Thm_GroundTheory_Automorphic_GL2Classical_mem_of_stable_of_eigen
import Theorems.hex_cb.hex_bf.Thm_GroundTheory_Automorphic_GL2Classical_translateSpanCusp_le_smoothVectors
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option linter.unusedSectionVars false

section
open NumberField IsDedekindDomain Matrix MeasureTheory CongruenceSubgroup
open UpperHalfPlane hiding I I_re I_im
open scoped Pointwise MatrixGroups ModularForm
namespace GroundTheory.Automorphic
noncomputable section
namespace GL2Classical
open AdelicGLn AutomorphicForm
set_option linter.unusedSectionVars false
variable {k : ℤ}
variable (N : ℕ) [NeZero N] (p : ℕ) [NeZero p]
end GL2Classical
end
end GroundTheory.Automorphic
end
section
noncomputable section
namespace GroundTheory.Automorphic
open Set Filter Topology
section General
variable {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ G V)
variable [TopologicalSpace G]
variable [IsTopologicalGroup G]
variable {ρ}
end General
end GroundTheory.Automorphic
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix CongruenceSubgroup ModularForm Complex Filter MeasureTheory
open UpperHalfPlane hiding I I_re I_im
open scoped MatrixGroups ModularForm Real InnerProductSpace
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm CuspidalSpectrum
set_option linter.unusedSectionVars false
variable {N : ℕ} [NeZero N] {k : ℤ}
variable (μ : Measure (Reduction.normOneGL ℚ 2)) [μ.IsHaarMeasure]
theorem solution (μ : Measure (Reduction.normOneGL ℚ 2)) [μ.IsHaarMeasure]
    (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k)
    (ev : ℕ → ℂ) (hf : ∀ (p : ℕ) [Fact p.Prime], heckeCusp N p k f = ev p • f)
    (hf1 : (qExpansion 1 f).coeff 1 = 1) (Y : Submodule ℂ (cuspForms ℚ 2)) (hYT : Y ≤ translateSpanCusp f)
    (hY : ∀ g, ∀ y ∈ Y, finRepCusp ℚ 2 g y ∈ Y) (hY0 : Y ≠ ⊥) : liftCusp f ∈ Y := by
  have hex : ∀ g : FiniteAdelicGL ℚ 2, ∃ y : Reduction.normOneGL ℚ 2, ∀ ψ ∈ translateSpanCusp f,
      cuspToL2 μ (finRepCusp ℚ 2 g ψ) = cuspRep μ y (cuspToL2 μ ψ) := fun g => cuspToL2_finRepCusp μ f g
  have hφS : ∀ j : {p : ℕ // p.Prime}, ∑ g ∈ @heckeFin N j.1 ⟨j.2.ne_zero⟩, finRepCusp ℚ 2 g (liftCusp f) =
      (heckeConst j.1 k * ev j.1) • liftCusp f := by
    rintro ⟨p, hp⟩
    have : Fact p.Prime := ⟨hp⟩
    have : NeZero p := ⟨hp.ne_zero⟩
    apply Subtype.ext
    rw [coe_sum_heckeFin]
    change heckeSum N p (liftEquiv N k f.toSlashInvariantForm : AdelicGL ℚ 2 → ℂ) = _
    rw [heckeSum_liftEquiv, ← heckeCusp_toSlashInvariantForm, hf p]
    have e : (ev p • f).toSlashInvariantForm = ev p • f.toSlashInvariantForm := rfl
    rw [e, map_smul, Submodule.coe_smul, Submodule.coe_smul, mul_smul]
    rfl
  have hP : ∀ z ∈ translateSpanCusp f, (∀ u : Gamma0Level N, finRepCusp ℚ 2 u z = z) →
      (∀ j : {p : ℕ // p.Prime}, ∑ g ∈ @heckeFin N j.1 ⟨j.2.ne_zero⟩, finRepCusp ℚ 2 g z =
        (heckeConst j.1 k * ev j.1) • z) → ∃ c : ℂ, z = c • liftCusp f := by
    intro z hzT hzK hzE
    obtain ⟨F, hF⟩ := exists_cuspForm_of_mem_translateSpan f (coe_mem_translateSpan f hzT)
      (fun u hu => congrArg Subtype.val (hzK ⟨u, hu⟩))
    have hFe : ∀ (p : ℕ) [Fact p.Prime], heckeCusp N p k F = ev p • F := by
      intro p hp
      have : NeZero p := ⟨hp.out.ne_zero⟩
      have h1 : heckeSum N p (z : AdelicGL ℚ 2 → ℂ) = (heckeConst p k * ev p) • (z : AdelicGL ℚ 2 → ℂ) := by
        rw [← coe_sum_heckeFin]
        have := congrArg Subtype.val (hzE ⟨p, hp.out⟩)
        exact this
      rw [← hF, heckeSum_liftEquiv, mul_smul] at h1
      have h2 := smul_right_injective _ (heckeConst_ne_zero (k := k) p) h1
      have h3 : liftEquiv N k (heckeSlash N p k F.toSlashInvariantForm) =
          liftEquiv N k (ev p • F.toSlashInvariantForm) := by
        apply Subtype.ext
        rw [map_smul, Submodule.coe_smul]
        exact h2
      have h4 := (liftEquiv N k).injective h3
      ext w
      exact congrArg (fun G : SlashInvariantForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k => G w) h4
    obtain ⟨c, hc⟩ : ∃ c : ℂ, F = c • f := ⟨_, eq_smul_of_eigen f F ev hf hFe hf1⟩
    subst hc
    refine ⟨c, Subtype.ext ?_⟩
    rw [← hF]
    have e : (c • f).toSlashInvariantForm = c • f.toSlashInvariantForm := rfl
    rw [e, map_smul, Submodule.coe_smul, Submodule.coe_smul]
    rfl
  have key := mem_of_stable_of_eigen (ρ := finRepCusp ℚ 2) (ι := cuspToL2 μ) (T := translateSpanCusp f)
    (φ := liftCusp f) (K := Gamma0Level N) (J := {p : ℕ // p.Prime})
    (S := fun j => @heckeFin N j.1 ⟨j.2.ne_zero⟩) (ev := fun j => heckeConst j.1 k * ev j.1)
  have k2 := key rfl (fun v hv h0 => eq_zero_of_cuspFormLp_eq_zero μ f hv h0)
  have hunit : ∀ g : FiniteAdelicGL ℚ 2, ∀ v ∈ translateSpanCusp f, ∀ w ∈ translateSpanCusp f,
      @inner ℂ (cuspidalL2 μ) InnerProductSpace.toInner (cuspToL2 μ (finRepCusp ℚ 2 g v))
        (cuspToL2 μ (finRepCusp ℚ 2 g w)) =
      @inner ℂ (cuspidalL2 μ) InnerProductSpace.toInner (cuspToL2 μ v) (cuspToL2 μ w) := by
    intro g v hv w hw
    have hy := (hex g).choose_spec
    exact (congrArg₂ (fun a b : cuspidalL2 μ => @inner ℂ (cuspidalL2 μ) InnerProductSpace.toInner a b)
      (hy v hv) (hy w hw)).trans (UnitaryRep.inner_map_map _ _ _ _)
  exact k2 hunit (fun u => Subtype.ext (funext fun x => (liftEquiv N k f.toSlashInvariantForm).2.right_level x u u.2))
    (fun v hv => finite_range_of_isOpen_stabilizer _ (mem_smoothVectors.1 (translateSpanCusp_le_smoothVectors f hv)) _
      (isCompact_Gamma0Level N))
    (finiteDimensional_translateSpanCusp_fixed f) hφS hP Y hYT hY hY0
