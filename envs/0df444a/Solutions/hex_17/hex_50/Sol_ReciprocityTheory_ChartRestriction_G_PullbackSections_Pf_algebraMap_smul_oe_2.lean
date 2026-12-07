-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.G.PullbackSections.Pf.algebraMap_smul_oe
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:38:57.079581+00:00
-- url     : https://prove2.me/submissions/ce5f041d-db1d-4bda-ac1d-15f7d4129d1b

import Definitions.hex_e8.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_DiffAtOddSt
import Definitions.hex_50.hex_a7.Def_Lemmata_MiscLemmasK_Imports
import Definitions.hex_33.hex_4d.Def_Lemmata_FirstBlockLemmaL_Imports
import Definitions.hex_7c.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_PadicValNatAbsNormEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField UniqueFactorizationMonoid Pointwise
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.PullbackSections.Pf
variable {E : Type} [Field E] [NumberField E]
theorem solution (σ : E ≃ₐ[ℚ] E) (x : 𝓞 E) :
    algebraMap (𝓞 E) E (σ • x) = σ (algebraMap (𝓞 E) E x) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
