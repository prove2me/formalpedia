-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinHecke.finAt_finEmb_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:07:13.122486+00:00
-- url     : https://prove2.me/submissions/8487fb25-d84b-4735-9a8d-ed83b218caca

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_31.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftHeckeEigenvalues
import Theorems.hex_b4.hex_1e.Thm_GlobalTheory_CompanionTheory_RankinHecke_finAt_finEmb
import Theorems.hex_d7.hex_9e.Thm_GroundTheory_Automorphic_AdelicGLn_mem_integralFiniteGL_iff_forall


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 godementSection archSection partialLFunction modPow)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinHecke
open Ad3 Ad3.R
namespace GlobalTheory.CompanionTheory.RankinHecke
theorem _root_.solution {u : AdelicGLn.FiniteAdelicGL ℚ 2} (hu : u ∈ AdelicGLn.integralFiniteGL ℚ 2) (v : Pl) :
    finAt v (finEmb ℚ 2 u) ∈ integralGL (Qv v) 2 := by
  rw [finAt_finEmb]
  exact (AdelicGLn.mem_integralFiniteGL_iff_forall ℚ 2).1 hu v
end GlobalTheory.CompanionTheory.RankinHecke
