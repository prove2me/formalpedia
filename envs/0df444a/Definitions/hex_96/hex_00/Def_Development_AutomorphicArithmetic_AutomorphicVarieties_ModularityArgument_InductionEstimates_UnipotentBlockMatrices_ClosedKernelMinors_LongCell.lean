-- Prove2me | Definitions.hex_96.hex_00.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosedKernelMinors_LongCell
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosedKernelMinors_LongCell
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-19T00:48:30.60491+00:00
-- url     : https://prove2.me/theorems/96007739-9ecc-5e8a-aa6b-f1ee41960e4b
-- title:
--   Long Cell
-- statement:
--   Definitions and structural lemmas for Long Cell, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/InductionEstimates/UnipotentBlockMatrices/ClosedKernelMinors/LongCell.lean

import Definitions.hex_5b.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_UnipotentBlockPairs
import Definitions.hex_2c.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosedKernelMinors_HpSpec
import Definitions.hex_d4.hex_20.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosedKernelMinors_SubDet
import Definitions.hex_e3.hex_40.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosedKernelMinors_UnipBlocks
import Definitions.hex_46.hex_62.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosedKernelMinors_BlkInvVal
import Definitions.hex_9a.hex_84.Def_GroundTheory_AutomorphicForms_ReductionIdele
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Set Filter Topology
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Adel PositivityTheory.Rg.Tf.IntegralApplyAeEq
open scoped ENNReal NumberField.AdeleRing InnerProductSpace ComplexConjugate
open UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial
noncomputable def lcF {K : Type} [Field K] [NumberField K] (q : 𝔸[K] × AdelicGLn.AdelicGL K (2 + 2)) (p : UPos (2 + 2) 2) : 𝔸[K] :=
  q.1 * ((q.2.val.submatrix (Fin.natAdd 2) (Fin.castAdd 2)).adjugate * q.2.val.submatrix (Fin.natAdd 2) (Fin.natAdd 2))
    ⟨(p.1.1 : ℕ), p.2.1⟩ ⟨(p.1.2 : ℕ) - 2, by have := p.1.2.2; omega⟩


