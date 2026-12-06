-- Prove2me | Definitions.hex_6d.hex_24.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_InertFrames_AntiJMulSelf
-- name    : Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_InertFrames_AntiJMulSelf
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T07:16:24.482777+00:00
-- url     : https://prove2.me/theorems/6d24fb8a-995a-5239-a9c2-0e05d787fac3
-- title:
--   Anti JMul Self
-- statement:
--   Definitions and structural lemmas for Anti JMul Self, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/InertFrames/AntiJMulSelf.lean

import Definitions.hex_08.hex_b1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameInert
import Definitions.hex_64.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormOneUnitHilbertNinety
import Definitions.hex_48.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceConjugationPropertiesCmFieldStatement
import Definitions.hex_a0.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralElementCharPolyNonsplit
import Theorems.hex_20.hex_41.Thm_GlobalTheory_InertThetaCompare_Good_rev
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace PositivityTheory.Rg.BcB.F.Inert.WittBasisGramMatrix
variable {R : Type} [CommRing R]
def bM {n : ℕ} (d₁ d₂ : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  fun i j => (if i = j then d₁ i else 0) + (if i = Fin.rev j then d₂ i else 0)
end PositivityTheory.Rg.BcB.F.Inert.WittBasisGramMatrix
namespace PositivityTheory.Rg.BcB.F.Inert
end PositivityTheory.Rg.BcB.F.Inert
end


