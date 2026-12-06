-- Prove2me | solution 1 for GlobalTheory.PlaceTop.integralityCondition_of_addedPoints_secondNorm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:44:57.41371+00:00
-- url     : https://prove2.me/submissions/929191cc-bf0d-48ad-8f92-1a107a28ea40

import Mathlib
import Definitions.hex_dd.hex_a6.Def_Development_AbelianVarietyTheory_Statements_ShortVectorBound_ScaledLatticesInSupLattices
import Definitions.hex_09.hex_41.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ShortGeneratorPlaceValuationBoundProofStatement
import Definitions.hex_17.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_WeightNormalizerAndExponentsOfWeightSumStatement
import Definitions.hex_56.hex_93.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ScaledThetaLatticeLeSupLatticeEveryWeightStatement
import Definitions.hex_9c.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ScaledShortLatticeLeOfShortGeneratorBoundStatement
import Definitions.hex_33.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ScaledRunLatticesInSupLatticesProof
import Theorems.hex_c4.hex_97.Thm_GlobalTheory_FrameBiextId_hX


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.DIV.Cons Formalism.L2.Pj GlobalTheory.PtTie GlobalTheory.PlaceTop
open GlobalTheory GlobalTheory.PlaceTop
set_option maxHeartbeats 4000000
namespace GlobalTheory.PlaceTop
theorem _root_.solution {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (n : GlobalTheory.RunIn.SecNorm B) (X : PJ D B P j)
    (E : PtExt X) (hM : IntAtExt X E) (S : Scal B) (ka wL wF : WeightFamilies.Wt D j) (hX : H2 X S ka wL wF) :
    H2 (PJ.tol2NormAlt n.N n.h0 n.h1 n.h2 n.h3 n.h4 (xplus X E hM)) (scalarsWithNorm n.N n.h0 n.h1 n.h2 n.h3 n.h4 S) ka wL wF := hX
end GlobalTheory.PlaceTop
