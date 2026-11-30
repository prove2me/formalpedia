-- Prove2me | solution 1 for GlobalTheory.EtC.cone_resMap_homotopyEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T22:43:39.801377+00:00
-- url     : https://prove2.me/submissions/5941f7ad-9fed-4e51-b5d9-3bdaab374a1e

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_ad.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HypercohomologyPullbackBijectiveOfQuasiIso
import Definitions.hex_b6.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShortExactMappingConeResolutionHomotopyEquiv
import Theorems.hex_a7.hex_01.Thm_GlobalTheory_EtC_ConeRes_quasiIso_mappingCone_map
import Theorems.hex_74.hex_b2.Thm_GlobalTheory_EtC_ConeRes_homotopy_of_mk_eq
import Theorems.hex_8c.hex_df.Thm_GlobalTheory_EtC_ConeRes_quasiIso_of_homotopy
import Theorems.hex_74.hex_b5.Thm_GlobalTheory_EtC_ConeRes_mk_ofHom_comp
import Theorems.hex_a0.hex_12.Thm_GlobalTheory_EtC_ConeRes_resAug_comm
import Theorems.hex_30.hex_a9.Thm_GlobalTheory_EtC_ConeRes_cone_isKInjective
import Theorems.hex_a5.hex_b7.Thm_GlobalTheory_EtC_cpull_bijective_of_quasiIso


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory.EtC.ConeRes
namespace GlobalTheory.EtC
theorem _root_.solution : ∀ (R : Type) [CommRing R] (S : ShortComplex (Shv R)), S.ShortExact →
    ∃ e : HomotopyEquiv (mappingCone (resMap R S.f)) (res R S.X₃),
      Nonempty (Homotopy (mappingCone.inr (resMap R S.f) ≫ e.hom) (resMap R S.g)) := by
  intro R _ S hS
  have hS' : (S.map (CochainComplex.singleFunctor (Shv R) 0)).ShortExact :=
    hS.map_of_exact (HomologicalComplex.single _ _ _)
  haveI := mappingCone.quasiIso_descShortComplex hS'
  haveI := cone_isKInjective S.f
  let q := mappingCone.descShortComplex (S.map (CochainComplex.singleFunctor (Shv R) 0))
  let m := mappingCone.map _ (resMap R S.f) (resAug S.X₁) (resAug S.X₂) (resAug_comm S.f)
  haveI : QuasiIso m := quasiIso_mappingCone_map _ _ _ _ _
  obtain ⟨c, hc⟩ := (GlobalTheory.EtC.cpull_bijective_of_quasiIso R m (res R S.X₃) 0).2
    (CohomologyClass.mk (Cocycle.ofHom (q ≫ resAug S.X₃)))
  obtain ⟨z, rfl⟩ := c.mk_surjective
  let u : mappingCone (resMap R S.f) ⟶ res R S.X₃ := Cocycle.homOf z
  have hz : z = Cocycle.ofHom u := (Cocycle.ofHom_homOf_eq_self z).symm
  rw [hz, ← mk_ofHom_comp] at hc
  obtain ⟨H1⟩ := homotopy_of_mk_eq hc
  haveI : QuasiIso (m ≫ u) := quasiIso_of_homotopy H1 ((quasiIso_iff_comp_left q (resAug S.X₃)).2 (resAug_quasiIso S.X₃))
  haveI : QuasiIso u := (quasiIso_iff_comp_left m u).1 inferInstance
  obtain ⟨e, he⟩ := (CochainComplex.IsKInjective.quasiIso_iff u).1 inferInstance
  refine ⟨e, homotopy_of_mk_eq ?_⟩
  apply (GlobalTheory.EtC.cpull_bijective_of_quasiIso R (resAug S.X₂) (res R S.X₃) 0).1
  rw [← mk_ofHom_comp, ← mk_ofHom_comp, he]
  have hinr : mappingCone.inr (S.map (CochainComplex.singleFunctor (Shv R) 0)).f ≫ m =
      resAug S.X₂ ≫ mappingCone.inr (resMap R S.f) :=
    mappingCone.inr_desc ((CochainComplex.singleFunctor (Shv R) 0).map S.f) _ _ _
  have hq : mappingCone.inr (S.map (CochainComplex.singleFunctor (Shv R) 0)).f ≫ q =
      (CochainComplex.singleFunctor (Shv R) 0).map S.g := mappingCone.inr_descShortComplex _
  have h1 : resAug S.X₂ ≫ mappingCone.inr (resMap R S.f) ≫ u =
      mappingCone.inr (S.map (CochainComplex.singleFunctor (Shv R) 0)).f ≫ m ≫ u :=
    ((reassoc_of% hinr) u).symm
  have h2 : mappingCone.inr (S.map (CochainComplex.singleFunctor (Shv R) 0)).f ≫ q ≫ resAug S.X₃ =
      (CochainComplex.singleFunctor (Shv R) 0).map S.g ≫ resAug S.X₃ :=
    (reassoc_of% hq) (resAug S.X₃)
  exact ((congrArg (fun x => CohomologyClass.mk (Cocycle.ofHom x)) h1).trans (mk_ofHom_comp _ _)).trans
    ((congrArg (cpull _ _ 0) hc).trans ((mk_ofHom_comp _ _).symm.trans
      ((congrArg (fun x => CohomologyClass.mk (Cocycle.ofHom x)) h2).trans
        (congrArg (fun x => CohomologyClass.mk (Cocycle.ofHom x)) (resAug_comm S.g)))))
end GlobalTheory.EtC
