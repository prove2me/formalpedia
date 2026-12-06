-- Prove2me | solution 1 for GroundTheory.Global.hasDirichletDensity_setOf_exists_arithFrobAt_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:35:15.367768+00:00
-- url     : https://prove2.me/submissions/e5b88fac-42ec-46e0-b8d0-78f2bed24436

import Mathlib
import Definitions.hex_2d.hex_ed.Def_GroundTheory_GlobalFields_TateThesis_ChebotarevCount
import Definitions.hex_ff.hex_3a.Def_GroundTheory_GlobalFields_TateThesis_ChebotarevAbelian
import Definitions.hex_72.hex_8b.Def_GroundTheory_GlobalFields_TateThesis_DegreeOneDensity
import Definitions.hex_78.hex_e9.Def_GroundTheory_GlobalFields_TateThesis_Chebotarev
import Theorems.hex_f3.hex_74.Thm_GroundTheory_Global_isConj_arithFrobAt_of_liesOver
import Theorems.hex_2e.hex_fd.Thm_GroundTheory_Global_hasDirichletDensity_chebotarevSet
import Theorems.hex_37.hex_50.Thm_GroundTheory_Global_InfinitePlace_nonempty_placesOver
import Theorems.hex_4b.hex_6c.Thm_GroundTheory_Global_nonempty_placesOver


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IsDedekindDomain IntermediateField AdeleBaseChange Filter Topology Set
noncomputable section
universe u
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]
namespace GroundTheory.Global
theorem _root_.solution (C : Set Gal(L/K))
    (hC : ∀ σ ∈ C, ∀ τ : Gal(L/K), τ * σ * τ⁻¹ ∈ C) :
    {v : HeightOneSpectrum (𝓞 K) | (∀ w : HeightOneSpectrum (𝓞 L), w.asIdeal.LiesOver v.asIdeal →
      w.asIdeal.ramificationIdx (𝓞 K) = 1) ∧ ∃ w : HeightOneSpectrum (𝓞 L),
        w.asIdeal.LiesOver v.asIdeal ∧ arithFrobAt (𝓞 K) Gal(L/K) w.asIdeal ∈ C}.HasDirichletDensity
      (Nat.card C / Nat.card Gal(L/K)) := by
  convert hasDirichletDensity_chebotarevSet C hC using 1
  ext v
  constructor
  · rintro ⟨he, w1, hw1, hC1⟩ w hw
    refine ⟨he w hw, ?_⟩
    obtain ⟨c, hc⟩ := isConj_iff.1 (isConj_arithFrobAt_of_liesOver w1 w hw1 hw)
    rw [← hc]
    exact hC _ hC1 c
  · intro hv
    obtain ⟨⟨w, hw⟩⟩ := nonempty_placesOver L v
    exact ⟨fun w' hw' ↦ (hv w' hw').1, w, hw, (hv w hw).2⟩
end GroundTheory.Global
