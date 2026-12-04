-- Prove2me | solution 1 for GlobalTheory.FunObj.Ms_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T18:31:16.736475+00:00
-- url     : https://prove2.me/submissions/0c94792a-6a1e-453f-866e-865867d74a32

import Mathlib
import Definitions.hex_60.hex_61.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelNormConstantSpec
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_1c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightBelow
import Theorems.hex_55.hex_18.Thm_GlobalTheory_FunObj_num_be
import Theorems.hex_cb.hex_a0.Thm_GlobalTheory_FunObj_num_b_le
import Theorems.hex_e2.hex_08.Thm_GlobalTheory_FunObj_blockM_bd
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MvPolynomial
open scoped TensorProduct nonZeroDivisors
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Formalism.L2.DIV Formalism.L2.Ker
open GlobalTheory GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Finset
variable (D : D7) (C : ℝ) (τ : D.what₂.Tau)
local notation "Γ" => num D C τ
namespace GlobalTheory.FunObj
theorem _root_.solution {x : ℚ} (hx : x ∈ (Icc 1 (Γ).m).biUnion (Γ).blockM) : x < -((Γ).b 1 : ℚ) := by
  obtain ⟨l, hl, hx⟩ := mem_biUnion.1 hx
  have hl := mem_Icc.1 hl
  have ht : (0 : ℚ) ≤ D.R.t := by positivity
  have hbe := num_be D C τ hl.1 hl.2
  have hb := num_b_le D C τ le_rfl hl.1 hl.2
  linarith [(blockM_bd D C τ hx).2]
end GlobalTheory.FunObj
