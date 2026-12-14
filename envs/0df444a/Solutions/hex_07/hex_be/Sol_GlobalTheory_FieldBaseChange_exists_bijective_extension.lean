-- Prove2me | solution 1 for GlobalTheory.FieldBaseChange.exists_bijective_extension
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:42:16.925915+00:00
-- url     : https://prove2.me/submissions/7c711821-cef1-4d3f-a475-05975655d643

import Definitions.hex_d6.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsExtensionSecPull
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LinearIndependentOfIsExtension
import Definitions.hex_1c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearEquivExtensionFieldBaseChange
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum GlobalTheory.Mum.UpExt GlobalTheory.FieldBaseChange ReciprocityTheory.ChartRestriction.G.DVR
noncomputable section
open GlobalTheory GlobalTheory.FieldBaseChange

namespace P2M_07be32cd

theorem li_of_ext {K F V W : Type} [Field K] [Field F] [Algebra K F] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module F W] (a : V →ₛₗ[algebraMap K F] W)
    (ha : GlobalTheory.FieldBaseChange.IsExtension a)
    {J0 : Type} (b : Module.Basis J0 K V) : LinearIndependent F (fun i => a (b i)) := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  by_contra hne
  obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_ne_zero K hne
  obtain ⟨Λ, hΛ⟩ := ha.coord ℓ
  have h0 : ∑ j ∈ s, ℓ (g j) • b j = 0 := by
    have h1 := congrArg Λ hg
    rw [map_sum, map_zero] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact (hΛ (g j) (b j)).symm
  exact hℓ ((linearIndependent_iff'.1 b.linearIndependent) s (fun j => ℓ (g j)) h0 i hi)

theorem span_of_ext {K F V W : Type} [Field K] [Field F] [Algebra K F] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module F W] (a : V →ₛₗ[algebraMap K F] W)
    (ha : GlobalTheory.FieldBaseChange.IsExtension a)
    {J0 : Type} (b : Module.Basis J0 K V) : ⊤ ≤ Submodule.span F (Set.range (fun i => a (b i))) := by
  have hb : Set.range b ⊆ (Submodule.span F (Set.range fun i => a (b i))).comap a := by
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨i, rfl⟩
  have htop := Submodule.span_le.2 hb
  rw [b.span_eq] at htop
  rw [← ha.span]
  apply Submodule.span_le.2
  rintro _ ⟨v, rfl⟩
  exact Submodule.mem_comap.1 (htop Submodule.mem_top)

end P2M_07be32cd

theorem solution : ∀ (K F V V' W W' : Type) [Field K] [Field F] [Algebra K F] [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V'] [AddCommGroup W] [Module F W] [AddCommGroup W'] [Module F W'] (a : V →ₛₗ[algebraMap K F] W) (d : V' →ₛₗ[algebraMap K F] W'), GlobalTheory.FieldBaseChange.IsExtension a → GlobalTheory.FieldBaseChange.IsExtension d → ∀ e : V →ₗ[K] V', Function.Bijective e → ∃ e' : W →ₗ[F] W', Function.Bijective e' ∧ ∀ v, e' (a v) = d (e v) := by
  intro K F V V' W W' _ _ _ _ _ _ _ _ _ _ _ a d ha hd e he
  let b := Module.Basis.ofVectorSpace K V
  let eqv : V ≃ₗ[K] V' := LinearEquiv.ofBijective e he
  let b' := b.map eqv
  let bW : Module.Basis _ F W :=
    Module.Basis.mk (P2M_07be32cd.li_of_ext a ha b) (P2M_07be32cd.span_of_ext a ha b)
  let bW' : Module.Basis _ F W' :=
    Module.Basis.mk (P2M_07be32cd.li_of_ext d hd b') (P2M_07be32cd.span_of_ext d hd b')
  refine ⟨(bW.equiv bW' (Equiv.refl _)).toLinearMap, (bW.equiv bW' (Equiv.refl _)).bijective, ?_⟩
  have hext : ((bW.equiv bW' (Equiv.refl _)).toLinearMap).comp a = d.comp e := by
    refine b.ext fun i => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
    have h1 : a (b i) = bW i :=
      (Module.Basis.mk_apply (P2M_07be32cd.li_of_ext a ha b) (P2M_07be32cd.span_of_ext a ha b) i).symm
    have h2 : d (e (b i)) = bW' i := by
      rw [(Module.Basis.mk_apply (P2M_07be32cd.li_of_ext d hd b') (P2M_07be32cd.span_of_ext d hd b') i),
        Module.Basis.map_apply]
      rfl
    rw [h1, h2, Module.Basis.equiv_apply, Equiv.refl_apply]
  intro v
  exact LinearMap.congr_fun hext v
