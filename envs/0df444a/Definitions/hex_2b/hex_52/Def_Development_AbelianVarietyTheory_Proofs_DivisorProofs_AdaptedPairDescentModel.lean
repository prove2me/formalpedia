-- Prove2me | Definitions.hex_2b.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPairDescentModel
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPairDescentModel
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T14:06:38.374183+00:00
-- url     : https://prove2.me/theorems/2b528c16-5c72-5597-8b6b-2ee9978eec9f
-- title:
--   Adapted Pair Descent Model
-- statement:
--   Definitions and structural lemmas for Adapted Pair Descent Model, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPairDescentModel.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9d.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AvgFormApply
import Definitions.hex_c9.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDiagInt
import Definitions.hex_ac.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSchwartzNe
import Definitions.hex_88.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealisedOne
import Definitions.hex_11.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicSchwartzNeZeroAtOrigin
import Definitions.hex_6b.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinRealisedUnip
import Definitions.hex_e3.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticMemClosureGeneratorsStatement
import Definitions.hex_0f.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxRationalBasisCompatibleStatement
import Definitions.hex_20.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairRestrictionAdaptedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open scoped Classical
noncomputable section
end


