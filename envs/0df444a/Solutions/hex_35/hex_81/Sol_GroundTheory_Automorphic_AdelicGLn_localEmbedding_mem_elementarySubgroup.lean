-- Prove2me | solution 1 for GroundTheory.Automorphic.AdelicGLn.localEmbedding_mem_elementarySubgroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:54:46.026947+00:00
-- url     : https://prove2.me/submissions/e6a7b068-4b30-46b9-bd14-30fadd8e4746

import Mathlib
import Definitions.hex_5c.hex_fa.Def_GroundTheory_AutomorphicForms_AdelicGLn
import Definitions.hex_03.hex_05.Def_GroundTheory_AutomorphicForms_StrongApproximationSLElementary
import Definitions.hex_cb.hex_c6.Def_GroundTheory_GlobalFields_Adele_Approximation
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Definitions.hex_0d.hex_81.Def_GroundTheory_AutomorphicForms_StrongApproximationSLDense
import Theorems.hex_1f.hex_82.Thm_GroundTheory_Automorphic_AdelicGLn_localEmbedding_transvectionGL
import Theorems.hex_bb.hex_c1.Thm_GroundTheory_Automorphic_mem_elementarySubgroup_of_det_eq_one
import Theorems.hex_2a.hex_6b.Thm_GroundTheory_Automorphic_transvectionGL_mem_elementarySubgroup


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set Matrix
open scoped RestrictedProduct
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.AdelicGLn
variable (K : Type*) [Field K] [NumberField K]
variable (n : ℕ)
variable {K n}
namespace GroundTheory.Automorphic.AdelicGLn
theorem _root_.solution (v : HeightOneSpectrum (𝓞 K))
    {x : GL (Fin n) (v.adicCompletion K)} (hx : Matrix.GeneralLinearGroup.det x = 1) :
    localEmbedding v x ∈ elementarySubgroup (Fin n) (FiniteAdeleRing (𝓞 K) K) := by
  have hle : (elementarySubgroup (Fin n) (v.adicCompletion K)).map (localEmbedding v) ≤
      elementarySubgroup (Fin n) (FiniteAdeleRing (𝓞 K) K) := by
    rw [elementarySubgroup, MonoidHom.map_closure, Subgroup.closure_le]
    rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    rw [localEmbedding_transvectionGL]
    exact transvectionGL_mem_elementarySubgroup _
  exact hle ⟨x, mem_elementarySubgroup_of_det_eq_one hx, rfl⟩
end GroundTheory.Automorphic.AdelicGLn
