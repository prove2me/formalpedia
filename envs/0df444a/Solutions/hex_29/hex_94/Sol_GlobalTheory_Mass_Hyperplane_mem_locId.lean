-- Prove2me | solution 1 for GlobalTheory.Mass.Hyperplane.mem_locId
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T04:07:56.549053+00:00
-- url     : https://prove2.me/submissions/dbb7b7f1-1c1e-441b-bb18-ab2bd0bce3a2

import Mathlib
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_a2.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLocalizedModuleSubtype
import Definitions.hex_b9.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StarMemLocR
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.Hyperplane
variable {K : Type} [Field K] [StarRing K]
namespace GlobalTheory.Mass.Hyperplane
theorem _root_.solution {P : Ideal (𝓞 K)} {x : K} :
    x ∈ locId P ↔ ∃ s ∈ hcompl (K := K) P, ∃ r ∈ P, algebraMap _ K r = algebraMap _ K s * x := by
  change (∃ s ∈ hcompl (K := K) P, s • x ∈ Submodule.map (Algebra.linearMap (𝓞 K) K) P) ↔ _
  simp only [Submodule.mem_map, Algebra.smul_def, Algebra.linearMap_apply]
end GlobalTheory.Mass.Hyperplane
