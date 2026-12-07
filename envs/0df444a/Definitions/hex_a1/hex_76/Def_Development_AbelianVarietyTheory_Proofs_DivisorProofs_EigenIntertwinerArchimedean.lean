-- Prove2me | Definitions.hex_a1.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerArchimedean
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerArchimedean
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T11:02:02.043619+00:00
-- url     : https://prove2.me/theorems/a17692f6-88b0-5a25-b94a-8709cd17e768
-- title:
--   Eigen Intertwiner Archimedean
-- statement:
--   Definitions and structural lemmas for Eigen Intertwiner Archimedean, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenIntertwinerArchimedean.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRel
import Definitions.hex_45.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrPApply
import Definitions.hex_98.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerPreservesSchwartzRealStatement
import Definitions.hex_e5.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TracePairingNondegenerateStatement
import Definitions.hex_48.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxSchroedingerArchimedeanActsStatement
import Definitions.hex_58.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianInvariantFunctionalUniqueStatement
import Definitions.hex_c6.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianSetAdditiveSubgroupStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ArchSch
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
variable {F : Type} [Field F] [NumberField F]
end GlobalTheory.ArchSch
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK


