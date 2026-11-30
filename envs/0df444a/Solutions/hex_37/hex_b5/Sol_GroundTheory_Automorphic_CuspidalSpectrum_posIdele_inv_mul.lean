-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.posIdele_inv_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T22:02:16.782859+00:00
-- url     : https://prove2.me/submissions/5893319e-8e68-4610-901d-18c15c2a76d3

import Mathlib
import Definitions.hex_89.hex_f9.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces
import Definitions.hex_a6.hex_4e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelConj
import Theorems.hex_99.hex_c4.Thm_GroundTheory_Automorphic_Reduction_posIdele_mul
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Set Filter Topology Matrix
open scoped NumberField.AdeleRing Classical
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalSpectrum
open Reduction AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.CuspidalSpectrum
theorem _root_.solution {s ρ : ℝ} (hs : 0 < s) (hρ : 0 < ρ) :
    (posIdele (K := K) s hs)⁻¹ * posIdele ρ hρ = posIdele (s⁻¹ * ρ) (mul_pos (inv_pos.2 hs) hρ) := by
  have h1 : (posIdele (K := K) s hs)⁻¹ = posIdele s⁻¹ (inv_pos.2 hs) := by
    have := map_inv (posIdeleHom K) ⟨s, hs⟩
    rw [posIdeleHom_apply] at this
    exact this.symm
  rw [h1, posIdele_mul]
end GroundTheory.Automorphic.CuspidalSpectrum
