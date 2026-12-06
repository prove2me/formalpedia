-- Prove2me | Definitions.hex_ed.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceIdempotentVacuumHyperspecialDictionary
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceIdempotentVacuumHyperspecialDictionary
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-05T22:39:32.498043+00:00
-- url     : https://prove2.me/theorems/ed4f52cc-5db8-5cc0-b38d-144e2a328d7b
-- title:
--   Split Place Idempotent Vacuum Hyperspecial Dictionary
-- statement:
--   Definitions and structural lemmas for Split Place Idempotent Vacuum Hyperspecial Dictionary, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SplitPlaceIdempotentVacuumHyperspecialDictionary.lean

import Definitions.hex_91.hex_94.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TransferOn
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPairingSingleNe
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_b8.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOverBoth
import Definitions.hex_26.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnramifiedCharTrivialOnIntegralUnitsAtPlaceStatement
import Definitions.hex_a6.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemHyperspecialSubgroupAtPlaceIffLocalStabilizerStatement
import Definitions.hex_e6.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaLatticeVacuumSplitPlaceVacuumAtPrimeStatement
import Definitions.hex_8e.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaLatticeVacuumNonsplitPlaceVacuumAtPrimeStatement
import Definitions.hex_ca.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceUniformiserIdeleValueUnramifiedCharStatement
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
open GlobalTheory.Hk3 (hyp IsVacAt UnrPl)
namespace GlobalTheory.PlaceDict
end GlobalTheory.PlaceDict


