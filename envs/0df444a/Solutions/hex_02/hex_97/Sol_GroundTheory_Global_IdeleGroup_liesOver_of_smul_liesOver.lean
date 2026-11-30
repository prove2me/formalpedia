-- Prove2me | solution 1 for GroundTheory.Global.IdeleGroup.liesOver_of_smul_liesOver
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:35:28.816398+00:00
-- url     : https://prove2.me/submissions/c1a31836-a091-4696-9187-7c49589c4023

import Mathlib
import Definitions.hex_f2.hex_11.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_Galois
import Definitions.hex_74.hex_af.Def_GroundTheory_GlobalFields_IdeleGroups_StandardOpenEquiv
import Definitions.hex_b5.hex_46.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_Places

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
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum AdeleBaseChange SemiLocal
open scoped NumberField.AdeleRing RestrictedProduct
noncomputable section
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
open GroundTheory.Global.IdeleGroup
variable (v : HeightOneSpectrum (𝓞 K))
omit [NumberField K] [NumberField L]
namespace GroundTheory.Global.IdeleGroup
theorem _root_.solution (σ : L ≃ₐ[K] L) {w : HeightOneSpectrum (𝓞 L)}
    (h : (σ • w).asIdeal.LiesOver v.asIdeal) : w.asIdeal.LiesOver v.asIdeal := by
  have := (σ⁻¹ • (⟨σ • w, h⟩ : PlacesOver L v)).2
  rwa [coe_smul_placesOver, inv_smul_smul] at this
end GroundTheory.Global.IdeleGroup
