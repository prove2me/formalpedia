-- Prove2me | solution 2 for GlobalTheory.AutReps.comap_ne_bot_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T18:46:13.906025+00:00
-- url     : https://prove2.me/submissions/ee01d9c4-7064-467b-8a9f-c023bb7aadba

import Mathlib
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_80.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypeSpacesOrthogonalOfClassSumInnerStatement
import Definitions.hex_28.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgebraicModularFormsIrreducibleDecomposition
import Theorems.hex_15.hex_db.Thm_Formalism_L2_DIV_map_injective_of_injective
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
open GlobalTheory GlobalTheory.AutReps
variable {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
namespace GlobalTheory.AutReps
theorem _root_.solution {f : M →ₗ[ℂ] N} (hf : Function.Injective f) (A : Submodule ℂ N) :
    A.comap f ≠ ⊥ ↔ A ⊓ LinearMap.range f ≠ ⊥ := by
  rw [inf_comm, ← Submodule.map_comap_eq, not_iff_not]
  constructor
  · intro h; rw [h, Submodule.map_bot]
  · intro h
    exact Submodule.map_injective_of_injective hf (by rw [h, Submodule.map_bot])
end GlobalTheory.AutReps
