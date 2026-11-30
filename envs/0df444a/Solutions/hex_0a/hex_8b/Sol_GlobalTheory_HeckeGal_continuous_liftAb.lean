-- Prove2me | solution 1 for GlobalTheory.HeckeGal.continuous_liftAb
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T08:16:23.247174+00:00
-- url     : https://prove2.me/submissions/cbbc5853-f2ed-4dab-b766-b35ea4843000

import Mathlib
import Definitions.hex_8f.hex_e2.Def_Formalism_LocalToGlobal_UnitaryNorms_IsUnitaryNormOf
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host
open GlobalTheory GlobalTheory.HeckeGal
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] {l : ℕ} [Fact l.Prime]
omit [NumberField E]
namespace GlobalTheory.HeckeGal
theorem _root_.solution {B : Type} [CommGroup B] [TopologicalSpace B] [T1Space B] (φ : G E Ω →* B)
    (hφ : Continuous φ) : Continuous (liftAb φ hφ) :=
  (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr hφ
end GlobalTheory.HeckeGal
