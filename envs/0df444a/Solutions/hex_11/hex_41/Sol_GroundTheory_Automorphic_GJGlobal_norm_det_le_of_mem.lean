-- Prove2me | solution 1 for GroundTheory.Automorphic.GJGlobal.norm_det_le_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:16:29.169716+00:00
-- url     : https://prove2.me/submissions/34653452-10cf-4985-b5b0-2fbc6e24d675

import Mathlib
import Definitions.hex_f7.hex_a7.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalDefs
import Definitions.hex_80.hex_b2.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaFinite
import Definitions.hex_d1.hex_25.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsDecay
import Definitions.hex_b8.hex_e6.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLattice
import Theorems.hex_e8.hex_31.Thm_GroundTheory_Automorphic_Reduction_norm_le_one_of_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Topology Filter Set
open scoped NumberField.AdeleRing Classical nonZeroDivisors
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJGlobal
open GroundTheory.Global GJMatrix
variable {K : Type*} [Field K] [NumberField K]
variable {n : ℕ}
variable {n : ℕ}
namespace GroundTheory.Automorphic.GJGlobal
theorem _root_.solution {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}
    {t : v.adicCompletion K} (ht : t ≠ 0) {A : Matrix (Fin n) (Fin n) (v.adicCompletion K)}
    (hA : ∀ i j, t⁻¹ * A i j ∈ IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers K v) :
    ‖A.det‖ ≤ ‖t‖ ^ n := by
  set O := IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers K v
  set A' : Matrix (Fin n) (Fin n) O := fun i j => ⟨t⁻¹ * A i j, hA i j⟩
  have hmap : A'.map O.subtype = t⁻¹ • A := by
    ext i j; rfl
  have hdet : (t⁻¹ • A).det ∈ O := by
    have h := RingHom.map_det O.subtype A'
    rw [RingHom.mapMatrix_apply, hmap] at h
    rw [← h]
    exact (A'.det).2
  rw [Matrix.det_smul, Fintype.card_fin] at hdet
  have h1 := Reduction.norm_le_one_of_mem v hdet
  rw [norm_mul, norm_pow, norm_inv] at h1
  have htp : 0 < ‖t‖ ^ n := pow_pos (norm_pos_iff.2 ht) n
  rw [inv_pow, inv_mul_le_iff₀ htp, mul_one] at h1
  exact h1
end GroundTheory.Automorphic.GJGlobal
