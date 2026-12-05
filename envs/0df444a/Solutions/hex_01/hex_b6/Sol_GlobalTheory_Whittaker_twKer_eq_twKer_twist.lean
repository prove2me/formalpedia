-- Prove2me | solution 1 for GlobalTheory.Whittaker.twKer_eq_twKer_twist
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:13:54.611118+00:00
-- url     : https://prove2.me/submissions/e30ab0d0-06c5-40bb-959f-d1284e023425

import Mathlib
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_7c.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsGenericOfIsLocComp
import Definitions.hex_32.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NontrivialTwJacquetOfSurjective
import Definitions.hex_51.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacquetModuleMapInjectiveOfInjective
import Definitions.hex_99.hex_b9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsGenericIffIsGenericFor_8a4406ca3ef79c9c

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.Whittaker
variable {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
theorem solution (π : Representation ℂ G V) (U : Subgroup G) (θ : U →* ℂˣ) :
    twKer π U θ = twKer (twist (π.comp U.subtype) θ⁻¹) ⊤ 1 := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨u, v, rfl⟩
    refine Submodule.subset_span ⟨⟨u, trivial⟩, (θ u : ℂ) • v, ?_⟩
    simp [smul_smul]
  · rintro _ ⟨u, v, rfl⟩
    refine Submodule.subset_span ⟨u.1, (((θ u.1)⁻¹ : ℂˣ) : ℂ) • v, ?_⟩
    simp [smul_smul]
