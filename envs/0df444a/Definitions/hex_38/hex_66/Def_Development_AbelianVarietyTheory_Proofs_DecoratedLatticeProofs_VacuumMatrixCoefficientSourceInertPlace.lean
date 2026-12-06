-- Prove2me | Definitions.hex_38.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_VacuumMatrixCoefficientSourceInertPlace
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_VacuumMatrixCoefficientSourceInertPlace
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T00:49:05.463397+00:00
-- url     : https://prove2.me/theorems/3866c7e1-7f02-5f8f-8827-c172d81d5a18
-- title:
--   Vacuum Matrix Coefficient Source Inert Place
-- statement:
--   Definitions and structural lemmas for Vacuum Matrix Coefficient Source Inert Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/VacuumMatrixCoefficientSourceInertPlace.lean

import Mathlib
import Definitions.hex_91.hex_94.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TransferOn
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPairingSingleNe
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_3a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConstMemBddAut
import Definitions.hex_23.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFinWeil
import Definitions.hex_fa.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGoodIndexNormalizationNegativeInert
import Definitions.hex_73.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSelfDualCLatFrame
import Definitions.hex_a5.hex_93.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IndexNormalizationInertNormEqNeg
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
import Definitions.hex_0a.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilLatticeIntertwinerCoefficientAtPlace
import Definitions.hex_f2.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilDatumSourceInertPlaceEqLatticeIntertwinerStatement
import Definitions.hex_27.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RelIndexHomLatticeInertMoveSourceStatement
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
open GlobalTheory.ChainOnto GlobalTheory.LFun GlobalTheory.AdelicU GlobalTheory.PRep
open GlobalTheory.FinZeta (Gv embV Kv VacFin IsLocKer KerU)
open GlobalTheory.SphTheta (IsStd CayleyRule intMat liftPar)
open Formalism.UG (IsUnifV qV IsUnramInv GU KU IsInertAt Hecke IsCommensurated Tj SatU ordL Ov)
open Formalism.MainNotions.SchurIrreducible (IsSplit)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.VacSource
end GlobalTheory.VacSource
end


