-- Prove2me | Definitions.hex_f6.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAdaptedDecomp
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAdaptedDecomp
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T00:38:42.048517+00:00
-- url     : https://prove2.me/theorems/f6669e7c-344d-54f3-b3dc-41c810fba615
-- title:
--   Lat At VAdapted Decomp
-- statement:
--   Definitions and structural lemmas for Lat At VAdapted Decomp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatAtVAdaptedDecomp.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_59.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixExtendByZeroAdd
import Definitions.hex_b9.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatRestrictionAndProduct
import Definitions.hex_78.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIntegralPointsIndicatorIsVacuum
import Definitions.hex_7b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchrodingerTensorEqLocalOfSupportedAt
import Definitions.hex_e2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AddCharHalfTraceTensorLatticeHeisenbergCocycle
import Definitions.hex_a4.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntAddConjEqOneOfBaseGood
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_9a.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PosHomApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.AdaptEv
open scoped GlobalTheory.VacAny
noncomputable section
namespace GlobalTheory.ThK.AdaptEv.VacuumBlock.Dec
open GlobalTheory.ThK.AdaptEv.VacuumBlock
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end GlobalTheory.ThK.AdaptEv.VacuumBlock.Dec
namespace GlobalTheory.ThK.AdaptEv.VacuumBlock
open GlobalTheory.ThK.AdaptEv.VacuumBlock.Dec
end GlobalTheory.ThK.AdaptEv.VacuumBlock


