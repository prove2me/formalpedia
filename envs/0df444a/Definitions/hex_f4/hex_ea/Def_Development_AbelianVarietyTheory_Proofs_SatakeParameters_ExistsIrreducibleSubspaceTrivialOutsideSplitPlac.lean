-- Prove2me | Definitions.hex_f4.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIrreducibleSubspaceTrivialOutsideSplitPlac
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIrreducibleSubspaceTrivialOutsideSplitPlac
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T00:33:15.990684+00:00
-- url     : https://prove2.me/theorems/f4ea973e-f447-5df0-92a9-dd1b366ba842
-- title:
--   Exists Irreducible Subspace Trivial Outside Split Plac
-- statement:
--   Definitions and structural lemmas for Exists Irreducible Subspace Trivial Outside Split Plac, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsIrreducibleSubspaceTrivialOutsideSplitPlac.lean

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_a7.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemMaxCompactOfTrivOutsideLocalIntegral
import Definitions.hex_52.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteInertHeckeSupportCosets
import Definitions.hex_d7.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitaryAdmissibleMatrixCoefficient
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
namespace GlobalTheory.IrrSplitSub
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
end GlobalTheory.IrrSplitSub


