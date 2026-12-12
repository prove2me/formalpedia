-- Prove2me | Definitions.hex_69.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicRestrictionSecondBlock
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicRestrictionSecondBlock
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T13:35:53.757063+00:00
-- url     : https://prove2.me/theorems/693a42fa-bcf9-50df-b6e6-9518f1368ea1
-- title:
--   Automorphic Restriction Second Block
-- statement:
--   Definitions and structural lemmas for Automorphic Restriction Second Block, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AutomorphicRestrictionSecondBlock.lean

import Mathlib
import Definitions.hex_9e.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableAutomorphicSpace
import Definitions.hex_c8.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OfIsBaseChange
import Definitions.hex_bc.hex_83.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CuspidalMultiplicityOne_80fc95ebdfa5d9f7
import Definitions.hex_48.hex_3c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__SquareIntegrableSegment_bbefeb6d10c2f3c2
import Definitions.hex_84.hex_bd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsMultisegments_3817ea712472a9cc
import Definitions.hex_bb.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StandardCosocleGL_b40d423be58a90da
import Definitions.hex_55.hex_d5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsComplementaryProductOfIsCuspidal_082c08aa1e1eebec
import Definitions.hex_83.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicFormsFiniteGL
import Definitions.hex_cd.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermFiniteDimensionalSpan
import Definitions.hex_36.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermFiniteDimensionalSpanParabolic
import Definitions.hex_e1.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalFormsGlInductiveRank
import Definitions.hex_5f.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSpanGenEigenOfFiniteDimensionalOrbit
import Definitions.hex_f1.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsExpand
import Definitions.hex_92.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermCenterActionSmoothForm
import Definitions.hex_e8.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraFiniteFormsGLSingleCharSpanMem
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.ResW GlobalTheory.Published
open scoped TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
namespace GlobalTheory.ResW.SliceTwoAut
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
end GlobalTheory.ResW.SliceTwoAut
namespace GlobalTheory.ResW.SliceTwoAut
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
end GlobalTheory.ResW.SliceTwoAut
namespace GlobalTheory.ResW.SliceTwoAut
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
instance isEmpty_blockIx_zero (N : ℕ) : IsEmpty (BlockIx N 0) := ⟨fun p => Nat.not_lt_zero _ p.2.1⟩
end GlobalTheory.ResW.SliceTwoAut
namespace GlobalTheory.ResW
end GlobalTheory.ResW


