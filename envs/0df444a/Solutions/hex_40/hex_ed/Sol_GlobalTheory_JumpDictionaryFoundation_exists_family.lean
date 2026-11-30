-- Prove2me | solution 1 for GlobalTheory.JumpDictionaryFoundation.exists_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:55:59.676388+00:00
-- url     : https://prove2.me/submissions/286e4ed6-b09b-4b52-b325-c41cfba956ea

import Mathlib
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_04.hex_16.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_JumpDictionary
import Definitions.hex_0c.hex_6b.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_PrimeTypeRows
import Definitions.hex_0a.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BlockComplementLattice
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AbsNormPrimeIffInertiaDegEqOneAndFiniteRamified
import Definitions.hex_00.hex_87.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_TwistedGLEmbedding
import Definitions.hex_39.hex_f4.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_DeterminantInTorus
import Definitions.hex_e2.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JumpDictCrysAtOfWeights

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.IndefiniteRowSideFullHecke.JumpDictionary
open GlobalTheory GlobalTheory.JumpDictionaryFoundation
variable (D : D7)
namespace GlobalTheory.JumpDictionaryFoundation
theorem _root_.solution {i : D.nd.Loc} (hR : GlobalTheory.IndefiniteRowSideFullHecke.DeterminantInTorus.RxConcl D i) {x : D.nd.X i}
    {r : GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)} (hr : IsHeckeGalois D.nd i x r) :
    ∃ r', GoodR D.nd i r' ∧ r' x = r := by
  classical
  obtain ⟨r₀, h₀, -⟩ := hR
  refine ⟨Function.update r₀ x r, fun y => ?_, Function.update_self ..⟩
  by_cases hy : y = x
  · subst hy
    rwa [Function.update_self]
  · rw [Function.update_of_ne hy]
    exact h₀ y
end GlobalTheory.JumpDictionaryFoundation
