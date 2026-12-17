-- Prove2me | Definitions.hex_8a.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GreenFunctionPullbackEquality
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GreenFunctionPullbackEquality
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T07:49:59.269195+00:00
-- url     : https://prove2.me/theorems/8a764240-3920-5f4d-af47-f9b79e43db35
-- title:
--   Green Function Pullback Equality
-- statement:
--   Definitions and structural lemmas for Green Function Pullback Equality, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GreenFunctionPullbackEquality.lean

import Mathlib
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_58.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ChernOn
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_36.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackSmoothFunctionCInfAt
import Definitions.hex_47.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticDegreeMixedLinearRoot
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_0c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsOfInduces
import Definitions.hex_0f.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOnPts
import Definitions.hex_0d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothExtensionOfPhaseFunction
import Definitions.hex_a7.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousOfSmooth
import Definitions.hex_0b.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatSectionDivDetUnit
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open scoped ENNReal Classical
open MvPolynomial GlobalTheory.ArInt
open CategoryTheory AlgebraicGeometry GlobalTheory GlobalTheory.Mean4O GlobalTheory.HermLB
open GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ShFam.Pad GlobalTheory.FlatSecCover
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.FlatSecConst
open GlobalTheory.ShFam GlobalTheory.CxPts GlobalTheory.Toroidal
variable {D : D7} {O : Setup D} (hO : O.Core) (c : O.s.Comp) (σ : D.what₂.LL →+* ℂ) (y : Pts (O.var c) σ)
include hO
end GlobalTheory.FlatSecConst
end


