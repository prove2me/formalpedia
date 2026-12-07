-- Prove2me | Definitions.hex_45.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DefiniteLevelPreimageFinitelyManyCosets
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_DefiniteLevelPreimageFinitelyManyCosets
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T21:13:06.722479+00:00
-- url     : https://prove2.me/theorems/45e4e662-26dd-5d55-984c-2dab3250d063
-- title:
--   Definite Level Preimage Finitely Many Cosets
-- statement:
--   Definitions and structural lemmas for Definite Level Preimage Finitely Many Cosets, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DefiniteLevelPreimageFinitelyManyCosets.lean

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_83.hex_42.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsUniqueVec
import Definitions.hex_50.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PrincipalCongruenceLevelContained
import Definitions.hex_3c.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFiniteClass
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin Formalism.IndefR Formalism.IndefR.Links Formalism.L2.Theta
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.LevCosetFin
open ReciprocityTheory.Aut
section Grp
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
end Grp
end GlobalTheory.LevCosetFin
namespace GlobalTheory.LevCosetFin
section Den
variable {D : D7}
end Den
end GlobalTheory.LevCosetFin
namespace GlobalTheory.LevCosetFin
section Den2
variable {D : D7}
end Den2
end GlobalTheory.LevCosetFin


