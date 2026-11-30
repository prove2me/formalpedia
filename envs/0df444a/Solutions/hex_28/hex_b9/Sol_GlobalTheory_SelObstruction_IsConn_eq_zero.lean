-- Prove2me | solution 1 for GlobalTheory.SelObstruction.IsConn.eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:13:10.19716+00:00
-- url     : https://prove2.me/submissions/e0f7734c-eb05-4ba3-84aa-21bb0316d0d0

import Mathlib
import Definitions.hex_27.hex_52.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_H1MapSubgroup
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_ab.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalConditionAboveLCoeffMapFunctorial
import Definitions.hex_5f.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalConditionAboveLSaturatedOfSelmerSetup
import Definitions.hex_79.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelmerFunctorLeftExactTorsionCoefficients
import Definitions.hex_48.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RepOnEqOfEqOne
import Definitions.hex_ff.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GlobalEulerChar
import Definitions.hex_82.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptySubquotEquiv
import Definitions.hex_37.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H0TwDualEqZero
import Definitions.hex_03.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelAllLeInf
import Definitions.hex_bd.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfComm
import Definitions.hex_52.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalDegreeSum
import Definitions.hex_79.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelmerObstructionLeResidualSelmerSimpleExtension
import Theorems.hex_9a.hex_bd.Thm_GlobalTheory_SelObstruction_IsConn_sub
import Theorems.hex_0d.hex_df.Thm_GlobalTheory_SelLeftExact_mk_eq_zero_iff
import Theorems.hex_f3.hex_4d.Thm_ReciprocityTheory_Gal_coboundaries_le_cocycles
import Theorems.hex_c4.hex_e9.Thm_Reformulated_AutPerF_Bst_mk_eq_zero_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published
open GlobalTheory GlobalTheory.SelObstruction
open GlobalTheory.SelLeftExact
variable {R Γ M' M M'' : Type} [CommRing R] [Group Γ] [TopologicalSpace Γ]
  [AddCommGroup M'] [Module R M'] [TopologicalSpace M'] [DiscreteTopology M']
  [AddCommGroup M] [Module R M] [TopologicalSpace M] [DiscreteTopology M]
  [AddCommGroup M''] [Module R M''] [TopologicalSpace M''] [DiscreteTopology M'']
  (ρ' : Representation R Γ M') (ρ : Representation R Γ M) (ρ'' : Representation R Γ M'')
  (u : M' →ₗ[R] M) (w : M →ₗ[R] M'')
variable {ρ' ρ ρ'' u w}
variable (hu : ∀ g m, u (ρ' g m) = ρ g (u m)) (hw : ∀ g m, w (ρ g m) = ρ'' g (w m))
  (hinj : Function.Injective u) (hex : Function.Exact u w) (hsurj : Function.Surjective w) (hc : ContAction ρ)
include hu hinj hex hsurj hc
namespace GlobalTheory.SelObstruction
namespace IsConn
theorem _root_.solution {a : H1 ρ} {k : H2 ρ'}
    (h : IsConn ρ' ρ ρ'' u w (mapH1 ρ ρ'' w continuous_of_discreteTopology hw a) k) : k = 0 := by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨z, c, t, hcc, h0, h1, h2, rfl⟩ := h
  obtain ⟨m, hm⟩ := (mk_eq_zero_iff ρ'' (z - cocycles1MapOfEquivariant ρ ρ'' w continuous_of_discreteTopology hw a)).1
    (by rw [Submodule.Quotient.mk_sub, h0, sub_eq_zero]; rfl)
  obtain ⟨m, rfl⟩ := hsurj m
  have hb : d0 ρ m ∈ Z1 ρ := coboundaries_le_cocycles ρ hc ⟨m, rfl⟩
  have h3 : ∀ g, u (Function.invFun u (c g - a.1 g - d0 ρ m g)) = c g - a.1 g - d0 ρ m g := fun g => by
    refine Function.invFun_eq ((hex _).1 ?_)
    rw [map_sub, map_sub, amitsur_d0_apply, map_sub, hw, h1, sub_eq_zero]
    exact hm g
  refine (Submodule.Quotient.mk_eq_zero _).2 ((separated_dvr_second_cohomology_mem ρ' _).2 ⟨fun g => Function.invFun u (c g - a.1 g - d0 ρ m g),
    (continuous_of_discreteTopology (f := Function.invFun u)).comp ((hcc.sub a.2.1).sub hb.1), ?_⟩)
  funext ⟨g, h⟩
  refine hinj ?_
  change _ = u (t.1 (g, h))
  rw [h2, d1_apply, d1_apply, map_add, map_sub, hu, h3, h3, h3, a.2.2, hb.2, map_sub, map_sub]
  abel
end IsConn
end GlobalTheory.SelObstruction
