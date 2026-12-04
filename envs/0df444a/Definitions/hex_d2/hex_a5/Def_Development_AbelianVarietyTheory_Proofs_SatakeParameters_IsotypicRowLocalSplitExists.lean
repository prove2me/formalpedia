-- Prove2me | Definitions.hex_d2.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsotypicRowLocalSplitExists
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsotypicRowLocalSplitExists
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T01:46:55.399605+00:00
-- url     : https://prove2.me/theorems/d2a5a997-4623-5a60-b16e-d3db35c4ae45
-- title:
--   Isotypic Row Local Split Exists
-- statement:
--   Definitions and structural lemmas for Isotypic Row Local Split Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsotypicRowLocalSplitExists.lean

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_b2.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FinTypInvariantFormOfIsotIn
import Definitions.hex_81.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitaryFiniteAdelesSplitPlaceDecompositionStatement
import Definitions.hex_b0.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIrreducibleSubspaceTrivialOutsideSplitPlacStatement
import Definitions.hex_95.hex_25.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsNhdsOnePrincipalCongruenceSplitPlace
import Definitions.hex_d2.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitPlaceCompletionRealSubfieldRingEquiv
import Definitions.hex_cb.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLocalComponent
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
namespace GlobalTheory.RowLocal
end GlobalTheory.RowLocal
namespace GlobalTheory.RowLocal
section Asm
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
end Asm
end GlobalTheory.RowLocal
namespace GlobalTheory.RowLocal
end GlobalTheory.RowLocal
end


