-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KUnit.subsingleton_below
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:59:53.093509+00:00
-- url     : https://prove2.me/submissions/9863a842-e650-48af-82a4-ac75d5f90353

import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_f1.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalUnitIntegralAlmostEverywhere
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
open GroundTheory.Global.AdicLiesOver
open GlobalTheory.CompanionTheory.FexTheta
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KUnit
namespace GlobalTheory.CompanionTheory.KUnit
theorem _root_.solution (K : Type) [Field K] [NumberField K] (w : PlK K) :
    {v : Pl | w.asIdeal.LiesOver v.asIdeal}.Subsingleton := by
  intro v hv v' hv'
  have h1 : v.asIdeal = w.asIdeal.under (𝓞 ℚ) := (hv : w.asIdeal.LiesOver v.asIdeal).over
  have h2 : v'.asIdeal = w.asIdeal.under (𝓞 ℚ) := (hv' : w.asIdeal.LiesOver v'.asIdeal).over
  exact HeightOneSpectrum.ext (h1.trans h2.symm)
end GlobalTheory.CompanionTheory.KUnit
