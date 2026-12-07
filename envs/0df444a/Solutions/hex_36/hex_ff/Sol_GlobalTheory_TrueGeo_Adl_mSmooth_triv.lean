-- Prove2me | solution 1 for GlobalTheory.TrueGeo.Adl.mSmooth_triv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T18:42:15.873482+00:00
-- url     : https://prove2.me/submissions/77b53e20-27f9-401a-98d3-1897d6a3ef54

import Mathlib
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_12.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankRiemannRochNsmulHyperplane
import Definitions.hex_75.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemEqnSetOmegaCoeff
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Theorems.hex_c2.hex_fc.Thm_GlobalTheory_TrueGeo_CxSt_mSmooth_ofWeight_iff
import Theorems.hex_fe.hex_c3.Thm_GlobalTheory_Cartier_presents_zero
import Theorems.hex_88.hex_3b.Thm_GlobalTheory_ProjVar_Var_mSmooth_ofWeight_iff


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
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter MeasureTheory NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Cartier GlobalTheory.ProjVar Formalism.BasicNotions
open GlobalTheory GlobalTheory.TrueGeo
variable {F : Type} [Field F] [NumberField F]
attribute [instance] CxSt.fnCRing CxSt.fnCAlg
open Base
open GlobalTheory.TrueGeo.Adl
variable {C : CxSt F} {Y : Var F} {A : Adl C Y} {M : Model Y} {L : HermLB M.p} {k : ℕ+}
  {cf : HeightOneSpectrum (𝓞 F) → ℝ}
namespace GlobalTheory.TrueGeo.Adl
theorem _root_.solution (σ : F →+* ℂ) : C.mSmooth Y σ 0 ((triv C Y).m σ) :=
  (C.mSmooth_ofWeight_iff Y σ 0 presents_zero _).2 (Weight.isCInf_ofFun (CxPts.cInfAt_const 0))
end GlobalTheory.TrueGeo.Adl
