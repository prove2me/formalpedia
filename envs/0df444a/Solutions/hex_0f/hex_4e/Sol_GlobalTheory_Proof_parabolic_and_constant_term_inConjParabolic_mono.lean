-- Prove2me | solution 1 for GlobalTheory.Proof.parabolic_and_constant_term.inConjParabolic_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T15:39:33.515988+00:00
-- url     : https://prove2.me/submissions/d8805069-5f1b-4528-bac8-02ad4c6ac9fb

import Mathlib
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_9e.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMapInfFinEquivEqProd
import Definitions.hex_87.hex_44.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TotallyIsotropicDimBoundsOddRankStatement
import Definitions.hex_69.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsotropicStabilizerSplitPlaceInConjParabolicsStatement
import Definitions.hex_09.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TypeIdempotentUnipotentIntegralVanishSplitPlaceStatement
import Definitions.hex_22.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnipotentIntegralsPureTensorVanishOfLocalStatement
import Definitions.hex_3c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicAndConstantTerm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Mult Formalism.MainNotions.S
open MeasureTheory IsDedekindDomain NumberField GlobalTheory.AdelicU GlobalTheory.Cusp GlobalTheory.Orb
open GlobalTheory.AutomorphicL2Unitary (starFn)
open GlobalTheory.IndefiniteRowSideFullHecke.RadicalNoFixedVectors (HypH)
open GlobalTheory.IndefiniteRowSideFullHecke.ConstantTermVanishing
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.parabolic_and_constant_term
namespace GlobalTheory.Proof.parabolic_and_constant_term
theorem _root_.solution {k : Type} [Field k] {r : ℕ} {H H' : Subgroup (GL (Fin r) k)} (h : H ≤ H') {a : ℕ}
    (h' : InConjParabolic H' a) : InConjParabolic H a :=
  let ⟨g, hg⟩ := h'; ⟨g, fun p hp => hg p (h hp)⟩
end GlobalTheory.Proof.parabolic_and_constant_term
