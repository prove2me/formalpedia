-- Prove2me | Definitions.hex_ae.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContDiffOfHeisenbergDerivativeClosedClass
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContDiffOfHeisenbergDerivativeClosedClass
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-08T00:04:32.586953+00:00
-- url     : https://prove2.me/theorems/aebf82e5-f3da-5801-8106-a56793f5be91
-- title:
--   Cont Diff Of Heisenberg Derivative Closed Class
-- statement:
--   Definitions and structural lemmas for Cont Diff Of Heisenberg Derivative Closed Class, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ContDiffOfHeisenbergDerivativeClosedClass.lean

import Mathlib
import Definitions.hex_5c.hex_85.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SchwartzBruhatMixedFamilies
import Definitions.hex_fc.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealSizeNonneg
import Definitions.hex_24.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HeckeFormNSOfHeckeForm
import Definitions.hex_a0.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SobolevBoundedThetaFormMatrixCoeffSmooth
import Definitions.hex_b2.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsInfFamAndStdChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum NumberField
open GlobalTheory.MixModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped ContDiff Topology
namespace GlobalTheory.HeisSmooth
open GlobalTheory.OrientedHeis GlobalTheory.FockCompare GlobalTheory.Unf.MatCoef
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {σ : (D.what₂.Tau → ℂ) →+ AE D} {S T : HSp D}
end GlobalTheory.HeisSmooth


