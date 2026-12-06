-- Prove2me | Definitions.hex_d6.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianSetSubspace
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianSetSubspace
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T02:27:34.973697+00:00
-- url     : https://prove2.me/theorems/d6307422-f882-57f3-8a91-597aa12058e0
-- title:
--   Lagrangian Set Subspace
-- statement:
--   Definitions and structural lemmas for Lagrangian Set Subspace, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LagrangianSetSubspace.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRel
import Definitions.hex_45.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrPApply
import Definitions.hex_3c.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AtVecMulVecRight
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ArchSch GlobalTheory.ArchSchB
noncomputable section
namespace GlobalTheory.ArchSchB
variable {F : Type} [Field F] [NumberField F]
end GlobalTheory.ArchSchB
namespace GlobalTheory.ArchSchB
end GlobalTheory.ArchSchB


