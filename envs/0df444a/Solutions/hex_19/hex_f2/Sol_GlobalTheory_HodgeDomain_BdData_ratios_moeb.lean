-- Prove2me | solution 1 for GlobalTheory.HodgeDomain.BdData.ratios_moeb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:06:57.760971+00:00
-- url     : https://prove2.me/submissions/5362bd3b-2a4d-4f1e-a2e9-bf053aee28f4

import Mathlib
import Definitions.hex_3b.hex_0c.Def_Formalism_LocalToGlobal_LatticeGeometry_DegFlLApply
import Definitions.hex_8c.hex_62.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HPInvEqForm
import Definitions.hex_9b.hex_54.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CurvNormNonneg
import Theorems.hex_8a.hex_81.Thm_GlobalTheory_HodgeDomain_ratios_conj
import Theorems.hex_f9.hex_50.Thm_GlobalTheory_HodgeDomain_BdData_met_moeb
import Theorems.hex_b7.hex_30.Thm_GlobalTheory_HodgeDomain_autE_isUnit
import Theorems.hex_5d.hex_05.Thm_GlobalTheory_HodgeDomain_hodge_moeb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.DegreeFormula Formalism.MJ Formalism.UG Formalism.L2.Geo
open scoped ComplexOrder ContDiff
open GlobalTheory GlobalTheory.HodgeDomain
variable {ι : Type} [Fintype ι] {p q : ℕ}
open GlobalTheory.HodgeDomain.BdData
variable {Γ : Subgroup (ι → GL (Fin p ⊕ Fin q) ℂ)} (B : BdData ι p q Γ)
namespace GlobalTheory.HodgeDomain.BdData
theorem _root_.solution (hΓ : Γ ≤ UpqI ι p q) (c : ι → ℝ) {γ : ι → GL (Fin p ⊕ Fin q) ℂ} (hγ : γ ∈ Γ) {z : Pt ι p q}
    (hz : z ∈ DomI ι p q) : ratios (hodgeI c (moebI γ z)) (B.met (moebI γ z)) = ratios (hodgeI c z) (B.met z) := by
  have hg : ∀ τ, γ τ ∈ Upq p q := fun τ => (Subgroup.mem_pi _).mp (hΓ hγ) τ (Set.mem_univ τ)
  have hT : ∀ τ, IsUnit (autE (γ τ) (z τ)).det := fun τ => autE_isUnit (hg τ) (hz τ)
  rw [← ratios_conj (hodgeI c (moebI γ z)) (B.met (moebI γ z)) (fun τ => autE (γ τ) (z τ)) hT]
  congr 1
  · funext τ
    exact hodge_moeb (c τ) (hg τ) (hz τ)
  · funext τ
    exact B.met_moeb hγ hz τ
end GlobalTheory.HodgeDomain.BdData
