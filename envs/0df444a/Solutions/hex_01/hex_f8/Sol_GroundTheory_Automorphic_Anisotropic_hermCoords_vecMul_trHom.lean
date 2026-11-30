-- Prove2me | solution 1 for GroundTheory.Automorphic.Anisotropic.hermCoords_vecMul_trHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:39:47.449481+00:00
-- url     : https://prove2.me/submissions/f174d797-865d-4b50-baa6-0bd0e8c78022

import Mathlib
import Definitions.hex_d3.hex_48.Def_GroundTheory_AutomorphicForms_AnisotropicUnitaryRes
import Definitions.hex_24.hex_86.Def_GroundTheory_AutomorphicForms_AnisotropicHeight
import Definitions.hex_8d.hex_c0.Def_GroundTheory_AutomorphicForms_AnisotropicUnitaryHeight
import Theorems.hex_25.hex_00.Thm_GroundTheory_Automorphic_Anisotropic_hermValue_baseMap
import Theorems.hex_eb.hex_e5.Thm_GroundTheory_Automorphic_Anisotropic_coords_baseMap
import Theorems.hex_08.hex_a9.Thm_GroundTheory_Automorphic_Anisotropic_ofResVec_resVec
import Theorems.hex_ed.hex_f8.Thm_GroundTheory_Automorphic_Anisotropic_resVec_baseMap
import Theorems.hex_ab.hex_90.Thm_GroundTheory_Automorphic_Anisotropic_resVec_ofResVec
import Theorems.hex_87.hex_6f.Thm_GroundTheory_Automorphic_Anisotropic_resVec_vecMul_trHom
import Theorems.hex_75.hex_5f.Thm_GroundTheory_Automorphic_hermValue_mulVec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open Module Matrix TensorProduct NumberField IsDedekindDomain
open scoped NumberField.AdeleRing
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Anisotropic
variable {K E : Type*} [Field K] [CommRing E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι E)
variable {κ : Type*} [Fintype κ] [DecidableEq κ] (b : Basis κ K E)
local notation "𝒩" => Fintype.card (ι × κ)
variable [NumberField K] {d : ℕ} (b : Basis (Fin d) K E)
local notation "𝒩'" => Fintype.card (ι × Fin d)
namespace GroundTheory.Automorphic.Anisotropic
theorem _root_.solution (x : Fin 𝒩' → K) (u : unitaryPoints K E H 𝔸[K]) :
    hermCoords H b 𝔸[K] (Reduction.ratVec x ᵥ* (trHom b 𝔸[K] (u : GL ι (𝔸[K] ⊗[K] E)) :
      Matrix (Fin 𝒩') (Fin 𝒩') 𝔸[K])) = Reduction.ratVec (hermCoords H b K x) := by
  have hx : Reduction.ratVec x = resVec b 𝔸[K]
      (fun i => baseMap (Algebra.ofId K 𝔸[K]) (ofResVec b K x i)) := by
    rw [resVec_baseMap, resVec_ofResVec]
    rfl
  rw [hx, resVec_vecMul_trHom, hermCoords, ofResVec_resVec]
  have h := hermValue_mulVec (K := K) (H := H) (u⁻¹)
    (fun i => baseMap (Algebra.ofId K 𝔸[K]) (ofResVec b K x i))
  rw [show unitaryMat (u⁻¹) = (↑(u : GL ι (𝔸[K] ⊗[K] E))⁻¹ : Matrix ι ι (𝔸[K] ⊗[K] E)) from rfl]
    at h
  rw [h, ← hermValue_baseMap, coords_baseMap]
  rfl
end GroundTheory.Automorphic.Anisotropic
