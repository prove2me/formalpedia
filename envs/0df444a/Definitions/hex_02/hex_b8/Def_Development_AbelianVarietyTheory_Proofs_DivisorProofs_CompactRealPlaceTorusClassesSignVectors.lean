-- Prove2me | Definitions.hex_02.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactRealPlaceTorusClassesSignVectors
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactRealPlaceTorusClassesSignVectors
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T16:12:13.576332+00:00
-- url     : https://prove2.me/theorems/02b8a71e-b5eb-5e8f-afce-3ca903756a47
-- title:
--   Compact Real Place Torus Classes Sign Vectors
-- statement:
--   Definitions and structural lemmas for Compact Real Place Torus Classes Sign Vectors, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactRealPlaceTorusClassesSignVectors.lean

import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_a2.hex_70.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacter
import Definitions.hex_e5.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactWeyl
import Definitions.hex_ea.hex_73.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealPlaceCompactTorusClassesCompactWeylCosetsStatement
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
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.HCChar GlobalTheory.Published
open scoped ComplexConjugate TensorProduct
noncomputable section
namespace GlobalTheory.RealSigns
end GlobalTheory.RealSigns


