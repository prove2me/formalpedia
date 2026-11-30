-- Prove2me | solution 1 for Formalism.MainNotions.EmbeddingTypeJumps.theta_mem_Kur
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:52:10.718139+00:00
-- url     : https://prove2.me/submissions/e3937a3b-957c-4a83-8595-9bc17be71663

import Definitions.hex_b6.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypeJumps
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_1e.hex_f6.Def_Formalism_PadicSubsetSums_StableGradedCounts_ARCReuse
import Definitions.hex_4e.hex_66.Def_Formalism_PadicSubsetSums_StableGradedCounts_FrobeniusDifferenceDividedPower
import Definitions.hex_82.hex_48.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ImageMemOfGens
import Definitions.hex_b5.hex_d9.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementOfDegreeAndBound
import Theorems.hex_dd.hex_0d.Thm_UpperTheory_InertGen_image_inertField
import Theorems.hex_43.hex_ba.Thm_UpperTheory_InertGen_thetaAt_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.EmbeddingTypeJumps
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.FrobeniusOrbits
open scoped Pointwise
variable (D : D7)
open Formalism.BasicNotions.Loc Polynomial UpperTheory.InertGen
variable {l : ℕ} [Fact l.Prime] {R : Ranks} (H : Host R) (J : H.E →+* Om l)
namespace Formalism.MainNotions.EmbeddingTypeJumps
theorem _root_.solution : J (thetaAt H.toHostRaw l) ∈ MaximalUnramifiedExtension l := by
  obtain ⟨z, hz, hθ⟩ := image_inertField H.toHostRaw J (l := l)
  have hN := H.toHostRaw.condN_ne_zero
  have hzK : z ∈ (MaximalUnramifiedExtension l).toSubfield := IntermediateField.subset_adjoin _ _
    ⟨_, Nat.ordCompl_pos l hN, Nat.not_dvd_ordCompl Fact.out hN, hz⟩
  exact (Subfield.closure_le.2 (Set.singleton_subset_iff.2 hzK) : Subfield.closure {z} ≤ (MaximalUnramifiedExtension l).toSubfield)
    (hθ _ (thetaAt_mem _ l))
end Formalism.MainNotions.EmbeddingTypeJumps
