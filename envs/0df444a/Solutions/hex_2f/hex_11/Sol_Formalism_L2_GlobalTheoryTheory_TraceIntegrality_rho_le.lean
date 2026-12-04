-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.rho_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:12:19.691829+00:00
-- url     : https://prove2.me/submissions/9ae6e6c8-0a42-4b4a-975e-2fdb5f311f04

import Definitions.hex_12.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLemTMain
import Definitions.hex_b6.hex_0a.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PShortSpan
import Definitions.hex_57.hex_f7.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PShortFrame
import Theorems.hex_68.hex_20.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_one_le_f
import Theorems.hex_a3.hex_82.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_one_le_hostv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.MainNotions.flipTwoThree
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution (D : D7) (u : D.what₂.Word) (n : ℕ) (hn : 1 ≤ n) (q : ℝ) (hq0 : 0 ≤ q) (hq : q ≤ (Tu D u : ℝ)) :
    18 * (n : ℝ) ^ 2 * (q * (2 * D.host.v) ^ 2) + 18 ≤ msRho D u 90 n := by
  have hv : 1 ≤ D.host.v := one_le_hostv D
  have hf : (1 : ℝ) ≤ D.R.f := by exact_mod_cast one_le_f D
  have hT : (1 : ℝ) ≤ (Tu D u : ℝ) := by exact_mod_cast (D.mem u).A.T_prime.one_lt.le
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold msRho radiusSq
  have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn1
  have hv2 : (1 : ℝ) ≤ D.host.v ^ 2 := one_le_pow₀ hv
  have hT2 : (Tu D u : ℝ) ≤ (Tu D u : ℝ) ^ 2 := by nlinarith
  have hA : 0 ≤ (n : ℝ) ^ 2 * D.host.v ^ 2 := by positivity
  have h1 : 18 * (n : ℝ) ^ 2 * (q * (2 * D.host.v) ^ 2) ≤ 72 * ((n : ℝ) ^ 2 * D.host.v ^ 2) * (Tu D u : ℝ) ^ 2 := by
    have : q ≤ (Tu D u : ℝ) ^ 2 := hq.trans hT2
    nlinarith
  have h2 : (18 : ℝ) ≤ 18 * ((n : ℝ) ^ 2 * D.host.v ^ 2) * (Tu D u : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (n : ℝ) ^ 2 * D.host.v ^ 2 := one_le_mul_of_one_le_of_one_le hn2 hv2
    have : (1 : ℝ) ≤ (Tu D u : ℝ) ^ 2 := one_le_pow₀ hT
    nlinarith
  have h3 : 90 * ((n : ℝ) ^ 2 * D.host.v ^ 2) * (Tu D u : ℝ) ^ 2 ≤ 90 * D.R.f * (n : ℝ) ^ 2 * D.host.v ^ 2 * (Tu D u : ℝ) ^ 2 := by
    have : 0 ≤ (n : ℝ) ^ 2 * D.host.v ^ 2 * (Tu D u : ℝ) ^ 2 := by positivity
    nlinarith
  linarith
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
