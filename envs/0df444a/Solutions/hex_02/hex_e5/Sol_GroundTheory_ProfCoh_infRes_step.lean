-- Prove2me | solution 1 for GroundTheory.ProfCoh.infRes_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:27:45.125134+00:00
-- url     : https://prove2.me/submissions/19d8904e-b577-48b9-8202-37e8a0d2ec68

import Mathlib
import Definitions.hex_a3.hex_c4.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_Coinduced
import Definitions.hex_8b.hex_20.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_DegreeOne
import Definitions.hex_e7.hex_8b.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality_QuotientToInvariantsFunctorPreservesZeroMorphism
import Definitions.hex_7f.hex_41.Def_GroundTheory_ProfiniteCohomology_CoinducedModules_CohomologyCoindCokernelIsoHom
import Definitions.hex_52.hex_94.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_Higher
import Theorems.hex_fb.hex_e3.Thm_P2M_GroundTheory_ProfCoh_isIso___of_isZero_5ab139153291
import Theorems.hex_a7.hex_cb.Thm_GroundTheory_ProfCoh_shortExact_map_quotientToInvariants_coindShortComplex
import Theorems.hex_b5.hex_39.Thm_GroundTheory_ProfCoh_coindShortComplex_shortExact
import Theorems.hex_a1.hex_1d.Thm_GroundTheory_ProfCoh_isZero_cohomology_discreteCoind
import Theorems.hex_bd.hex_13.Thm_GroundTheory_ProfCoh_isZero_cohomology_quotientToInvariants_discreteCoind
import Theorems.hex_92.hex_8e.Thm_GroundTheory_ProfCoh_isZero_cohomology_res_discreteCoind
import Theorems.hex_0a.hex_83.Thm_P2M_GroundTheory_ProfCoh___comp_cohomologyInfl_f5ff1cbae902


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Limits
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [CompactSpace G] (A : Rep.{u} k G) [IsDiscreteRep A] (N : Subgroup G) [N.Normal]
variable [TotallyDisconnectedSpace G]
namespace GroundTheory.ProfCoh
theorem _root_.solution (hN : IsClosed (N : Set G)) (n : ℕ)
    (ih : ∀ (B : Rep.{u} k G) [IsDiscreteRep B],
      (∀ i, 0 < i → i < n + 1 → IsZero (cohomology (Rep.res N.subtype B) i)) →
        Mono (infResShortComplex B N n).f ∧ (infResShortComplex B N n).Exact)
    (hA : ∀ i, 0 < i → i < n + 2 → IsZero (cohomology (Rep.res N.subtype A) i)) :
    Mono (infResShortComplex A N (n + 1)).f ∧ (infResShortComplex A N (n + 1)).Exact := by
  have hX := coindShortComplex_shortExact A
  have hS := shortExact_map_res N hX
  have hQ := shortExact_map_quotientToInvariants_coindShortComplex A N (hA 1 one_pos (by omega))
  have hC : ∀ i, 0 < i → i < n + 1 →
      IsZero (cohomology (Rep.res N.subtype (coindCokernel A)) i) := by
    intro i hi hin
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    have hδ := isIso_δ_of_isZero hS m (isZero_cohomology_res_discreteCoind (k := k) A N hN m)
      (isZero_cohomology_res_discreteCoind (k := k) A N hN (m + 1))
    exact (hA (m + 1 + 1) (by omega) (by omega)).of_iso (@asIso _ _ _ _ _ hδ)
  obtain ⟨ihm, ihe⟩ := ih (coindCokernel A) hC
  have hδQ := isIso_δ_of_isZero hQ n
    (isZero_cohomology_quotientToInvariants_discreteCoind (k := k) A N n)
    (isZero_cohomology_quotientToInvariants_discreteCoind (k := k) A N (n + 1))
  have hδX := isIso_δ_of_isZero hX n (isZero_cohomology_discreteCoind k G A n)
    (isZero_cohomology_discreteCoind k G A (n + 1))
  have hδS := isIso_δ_of_isZero hS n (isZero_cohomology_res_discreteCoind (k := k) A N hN n)
    (isZero_cohomology_res_discreteCoind (k := k) A N hN (n + 1))
  have h1 := δ_comp_cohomologyInfl N hX hQ (n + 1) (n + 1 + 1) rfl
  have h2 := δ_comp_cohomologyRes N hX (n + 1) (n + 1 + 1) rfl
  let e : infResShortComplex (coindCokernel A) N n ≅ infResShortComplex A N (n + 1) :=
    ShortComplex.isoMk (@asIso _ _ _ _ _ hδQ) (@asIso _ _ _ _ _ hδX) (@asIso _ _ _ _ _ hδS) h1 h2
  refine ⟨?_, (ShortComplex.exact_iff_of_iso e).1 ihe⟩
  have hf : e.inv.τ₁ ≫ (infResShortComplex (coindCokernel A) N n).f ≫ e.hom.τ₂ =
      (infResShortComplex A N (n + 1)).f := by
    rw [← Category.assoc, e.inv.comm₁₂, Category.assoc, ← ShortComplex.comp_τ₂, e.inv_hom_id,
      ShortComplex.id_τ₂, Category.comp_id]
  rw [← hf]
  infer_instance
end GroundTheory.ProfCoh
