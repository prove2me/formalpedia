-- Prove2me | Definitions.hex_a8.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealStableOfCharacters
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealStableOfCharacters
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T17:03:42.660513+00:00
-- url     : https://prove2.me/theorems/a8472075-48cf-5fbf-b62e-b0e3ffe05209
-- title:
--   Real Stable Of Characters
-- statement:
--   Definitions and structural lemmas for Real Stable Of Characters, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RealStableOfCharacters.lean

import Mathlib
import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_a2.hex_70.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacter
import Definitions.hex_f9.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegularSemisimpleTorusEllipticElementRealPlaceStatement
import Definitions.hex_0c.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralizerTorusEllipticElementRealPlaceStatement
import Definitions.hex_a9.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PseudoCoefficientRegularCharacterStatement
import Definitions.hex_9b.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactRealPlaceTorusClassesSignVectorsStatement
import Definitions.hex_0f.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumDiscreteSeriesCharacterEqWeylCharacterStatement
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
namespace GlobalTheory.TrMult
end GlobalTheory.TrMult


