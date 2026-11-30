-- Prove2me | solution 1 for GroundTheory.Global.under_mem_chebotarevSet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:35:29.739762+00:00
-- url     : https://prove2.me/submissions/f8b14c0d-63f3-4227-bdc8-4bb6c6e899f7

import Mathlib
import Definitions.hex_9a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_ChebotarevFrobenius
import Definitions.hex_f0.hex_89.Def_GroundTheory_GlobalFields_KummerTheory_Splitting
import Definitions.hex_2d.hex_ed.Def_GroundTheory_GlobalFields_TateThesis_ChebotarevCount
import Theorems.hex_93.hex_b6.Thm_GroundTheory_Global_arithFrobAt_eq_of_mem_deuringSet
import Theorems.hex_a0.hex_49.Thm_GroundTheory_Global_arithFrobAt_smul
import Theorems.hex_4b.hex_6c.Thm_GroundTheory_Global_nonempty_placesOver
import Theorems.hex_a1.hex_04.Thm_GroundTheory_Global_ramificationIdx_smul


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
open NumberField IsDedekindDomain IntermediateField AdeleBaseChange
open scoped Pointwise
noncomputable section
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]
namespace GroundTheory.Global
theorem _root_.solution (σ : Gal(L/K))
    {u : HeightOneSpectrum (𝓞 (fixedField (Subgroup.zpowers σ)))} (hu : u ∈ deuringSet σ) :
    HeightOneSpectrum.under (𝓞 K) u ∈ chebotarevSet {τ : Gal(L/K) | IsConj σ τ} := by
  have : IsGaloisGroup Gal(L/K) (𝓞 K) (𝓞 L) := IsGaloisGroup.of_isFractionRing _ _ _ K L
  intro w hw
  obtain ⟨⟨w0, hw0⟩⟩ := nonempty_placesOver L u
  obtain ⟨he0, hF0⟩ := arithFrobAt_eq_of_mem_deuringSet σ hu w0
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 K) (𝓞 L) Gal(L/K)
    w0.asIdeal w.asIdeal (by rw [← hw.over, HeightOneSpectrum.under_asIdeal, hw0.over,
      Ideal.under_under])
  have hgw : w = g • w0 := HeightOneSpectrum.ext hg
  subst hgw
  refine ⟨by rw [ramificationIdx_smul, he0], ?_⟩
  rw [arithFrobAt_smul g w0 he0, hF0]
  exact isConj_iff.2 ⟨g, rfl⟩
end GroundTheory.Global
