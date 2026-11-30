-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.KDq_le_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T14:13:24.715667+00:00
-- url     : https://prove2.me/submissions/89fad7d0-2327-4899-b19d-d8613905612f

import Mathlib
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_f1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitOpenAndCongrOpen
import Definitions.hex_87.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsProdUnifMulUnitIdl
import Definitions.hex_c1.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqIffConjPl
import Definitions.hex_52.hex_59.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitary

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
variable {R : Ranks} (H : Formalism.BasicNotions.Host R) (SQ : Finset (HeightOneSpectrum (𝓞 H.E)))
namespace GlobalTheory.Mem.Col2
theorem _root_.solution {B : Subgroup (Ideles H.E)} :
    KDq H SQ ≤ B ↔ (∀ a ∈ congQ H SQ, a ∈ B) ∧ ∀ v k, locF H.F v k ∈ B := by
  refine ⟨fun h => ⟨fun a ha => h (mem_KDq_of_congQ H SQ ha), fun v k => h (locF_mem_KDq H SQ v k)⟩, fun h => ?_⟩
  refine (Subgroup.closure_le _).2 ?_
  rintro a (ha | ⟨v, k, rfl⟩)
  exacts [h.1 a ha, h.2 v k]
end GlobalTheory.Mem.Col2
