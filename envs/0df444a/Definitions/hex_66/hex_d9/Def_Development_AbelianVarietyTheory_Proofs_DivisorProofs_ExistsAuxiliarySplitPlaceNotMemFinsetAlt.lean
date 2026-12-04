-- Prove2me | Definitions.hex_66.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAuxiliarySplitPlaceNotMemFinsetAlt
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAuxiliarySplitPlaceNotMemFinsetAlt
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T15:57:30.935626+00:00
-- url     : https://prove2.me/theorems/66d986b9-ee06-5bd4-bd8d-07604aa23d6a
-- title:
--   Exists Auxiliary Split Place Not Mem Finset Alt
-- statement:
--   Definitions and structural lemmas for Exists Auxiliary Split Place Not Mem Finset Alt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAuxiliarySplitPlaceNotMemFinsetAlt.lean

import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.AuxiliarySplitPlace
end GlobalTheory.AuxiliarySplitPlace


