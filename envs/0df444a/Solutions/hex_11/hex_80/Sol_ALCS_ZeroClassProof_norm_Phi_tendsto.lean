-- Prove2me | solution 1 for ALCS.ZeroClassProof.norm_Phi_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:17:12.769034+00:00
-- url     : https://prove2.me/submissions/314e4398-0ab7-4539-8592-5550c7ac05aa

module
public import Definitions.hex_65.hex_6f.Def_ALCS_Definitions
public import Definitions.hex_3c.hex_0e.Def_ALCS_Background_Phillips
public import Definitions.hex_b3.hex_ec.Def_ALCS_ZeroClass
public import Theorems.hex_62.hex_0a.Thm_ALCS_ZeroClassProof_ell_le
public import Theorems.hex_e9.hex_53.Thm_ALCS_ZeroClassProof_exists_norm_lt
public import Theorems.hex_8e.hex_0a.Thm_ALCS_norm_Phi_mono
public import Theorems.hex_05.hex_f9.Thm_Phillips_chi_apply
public import Theorems.hex_19.hex_aa.Thm_Phillips_e_apply
attribute [local simp] Phillips.chi_apply
attribute [local simp] Phillips.e_apply



set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
open scoped BigOperators
variable {𝕜 : Type*} [RCLike 𝕜]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace 𝕜 U]
open ALCS
open ALCS.ZeroClassProof
variable (S : ALCS 𝕜 X U ∞)
namespace ALCS.ZeroClassProof
theorem _root_.solution (t : ℕ → ℝ) (htpos : ∀ n, 0 < t n)
    (ht : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun n => ‖S.Φ (t n)‖) atTop (𝓝 (ell S)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨τ, hτ, hτnorm⟩ := exists_norm_lt S ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 ht τ hτ
  refine ⟨N, fun n hn => ?_⟩
  have htn : t n < τ := by
    have hdist := hN n hn
    simpa only [Real.dist_eq, sub_zero, abs_of_pos (htpos n)] using hdist
  have hupper := norm_Phi_mono S (htpos n).le htn.le
  have hlower := ell_le S (t n) (htpos n)
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hlower)]
  linarith
end ALCS.ZeroClassProof
