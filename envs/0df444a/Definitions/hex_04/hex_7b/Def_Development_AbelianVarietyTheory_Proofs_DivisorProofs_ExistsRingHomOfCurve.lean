-- Prove2me | Definitions.hex_04.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingHomOfCurve
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingHomOfCurve
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T06:11:27.454844+00:00
-- url     : https://prove2.me/theorems/047bdf09-c4d6-5164-8e1e-0470244bad19
-- title:
--   Exists Ring Hom Of Curve
-- statement:
--   Definitions and structural lemmas for Exists Ring Hom Of Curve, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRingHomOfCurve.lean

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_02.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NefFibOfCurveDegreesNonneg
import Definitions.hex_1f.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NefFibOfSurjectivePullback
import Definitions.hex_89.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsumSmul
import Definitions.hex_3b.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegDataOfCurveData
import Definitions.hex_a4.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntEmbCoe
import Definitions.hex_e3.hex_46.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_FiniteDegreeMorphisms
import Definitions.hex_ff.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_IsLocallyConstantRankAtStalkEigenSub
import Definitions.hex_cc.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIsoAppTopOfIsPullbackOfSurjective
import Definitions.hex_c5.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalCompactificationData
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
open CategoryTheory AlgebraicGeometry Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.IndefiniteRowSideFullHecke.FrobeniusTwistEigen
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.CurveRootGeometry
section Emb
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {l : Level H} (c : Coeff l)
  {q : ℕ} [Fact q.Prime] {k : Type} [Field k] [CharP k q] (hd : ¬ q ∣ (discr E).natAbs) (β : 𝓞 c.F →+* k)
end Emb
end GlobalTheory.CurveRootGeometry


