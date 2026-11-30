-- Prove2me | solution 1 for GlobalTheory.SelLeftExact.mem_H1ur_of_h1Loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:13:47.047413+00:00
-- url     : https://prove2.me/submissions/126934e9-8170-4170-ae45-648018d6f6d4

import Mathlib
import Definitions.hex_27.hex_52.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_H1MapSubgroup
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_79.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelmerFunctorLeftExactTorsionCoefficients
import Theorems.hex_61.hex_13.Thm_GlobalTheory_SelLeftExact_mem_H1ur_of_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published
open GlobalTheory GlobalTheory.SelLeftExact
variable {Γ O Λ B' B : Type} [Group Γ] [TopologicalSpace Γ] [CommRing O] [CommRing Λ] [Algebra O Λ]
  [AddCommGroup B'] [Module Λ B'] [TopologicalSpace B'] [DiscreteTopology B']
  [AddCommGroup B] [Module Λ B] [TopologicalSpace B] [DiscreteTopology B] {r : ℕ}
namespace GlobalTheory.SelLeftExact
theorem _root_.solution (ρ : Γ →* GL (Fin r) O) (κ : Γ →* Λˣ) (U J : Subgroup Γ) (f : B' →ₗ[Λ] B)
    (hf : Function.Injective f) (hJ : ∀ g ∈ J, ∀ m, repOn ρ κ B g m = m)
    (x : H1 ((repOn ρ κ B').comp U.subtype))
    (hx : h1MapSubgroup ρ κ U f x ∈ H1ur ((repOn ρ κ B).comp U.subtype) (J.subgroupOf U)) :
    x ∈ H1ur ((repOn ρ κ B').comp U.subtype) (J.subgroupOf U) :=
  mem_H1ur_of_map _ _ _ _ _ (fun _ _ h => funext fun a => hf (congrFun h a)) (fun g hg m => hJ g.1 hg m) x hx
end GlobalTheory.SelLeftExact
