-- Prove2me | Definitions.hex_49.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaChainCoefVanishesOffLevel
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaChainCoefVanishesOffLevel
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-10T15:59:23.800165+00:00
-- url     : https://prove2.me/theorems/49fe8816-24f7-5aad-82f9-cc7a8d8a8f1c
-- title:
--   Theta Chain Coef Vanishes Off Level
-- statement:
--   Definitions and structural lemmas for Theta Chain Coef Vanishes Off Level, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ThetaChainCoefVanishesOffLevel.lean

import Mathlib
import Definitions.hex_f2.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChainParSucc
import Definitions.hex_8d.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsThetaFunOOfThetaAt
import Definitions.hex_cd.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergCombinationCommFockPolynomialVectorsStatement
import Definitions.hex_df.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilMatrixCoefficientEqZeroOfHeisenbergRelationsStatement
import Definitions.hex_b8.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaChainStepFiniteDatumIsSchwartzBruhatHalfStatement
import Definitions.hex_91.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergFixAndKillThetaOffSupportMoveStatement
import Definitions.hex_6c.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FinitePartMemLevelOfThetaDatumNeZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.ChainOnto
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Classical
namespace GlobalTheory.ChainOnto.CoefSuppPf
end GlobalTheory.ChainOnto.CoefSuppPf


