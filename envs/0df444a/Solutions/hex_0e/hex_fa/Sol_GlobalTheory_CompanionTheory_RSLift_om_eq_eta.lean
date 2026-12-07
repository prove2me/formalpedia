-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSLift.om_eq_eta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:18:42.97155+00:00
-- url     : https://prove2.me/submissions/421b614a-633c-4bef-b894-29a62a6dcb6e

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_2b.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftLevel
import Theorems.hex_f8.hex_9d.Thm_GlobalTheory_CompanionTheory_RSLift_exists_int_sub_mem
import Theorems.hex_a9.hex_df.Thm_GlobalTheory_CompanionTheory_RSLift_res_eq
import Theorems.hex_6e.hex_58.Thm_GlobalTheory_CompanionTheory_RSLift_entry_int
import Theorems.hex_bf.hex_82.Thm_GroundTheory_Global_mem_valuationInteger_iff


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
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt)
open GroundTheory.Automorphic.GL2Classical
open GroundTheory.Automorphic.AdelicGLn
open CongruenceSubgroup
open scoped NumberField.AdeleRing ValuativeRel MatrixGroups ModularForm Classical
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSLift
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
variable (N : ℕ) [NeZero N]
variable {N}
variable {χ : DirichletCharacter ℂ N} {ω : HeckeCharacter ℚ}
namespace GlobalTheory.CompanionTheory.RSLift
theorem _root_.solution (hω : Om N χ ω) {u : FiniteAdelicGL ℚ 2} (hu : u ∈ Gamma0Level N) (d : 𝔸fˣ)
    (h1 : ∀ v, ord (lf v d : Qv v) = 0)
    (h2 : ∀ v, pOf v ∣ N → (lf v d : Qv v) = glAt v u 1 1) :
    (ω.toIdele (IdeleGroup.ofFinite d) : ℂ) = eta χ u := by
  obtain ⟨n, hn⟩ := exists_int_sub_mem N (entry_int hu 1 1)
  have key := hω.val d n h1 (fun v hv => ?_)
  · rw [eta, res_eq hn]
    exact eq_inv_of_mul_eq_one_left key
  · obtain ⟨t, ht, e⟩ := hn
    have e' : (glAt v u 1 1 : Qv v) - (n : Qv v) = (N : Qv v) * t v := by
      have := congrArg (adeleAt v) e
      rw [map_sub, map_mul, map_intCast, map_natCast] at this
      exact this
    have hN : (N : Qv v) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
    rw [h2 v hv, e', inv_mul_cancel_left₀ hN]
    exact (mem_valuationInteger_iff v _).2 (ht v)
end GlobalTheory.CompanionTheory.RSLift
