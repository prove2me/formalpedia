-- Prove2me | solution 1 for GlobalTheory.AutReps.iSup_comap_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:38:16.824112+00:00
-- url     : https://prove2.me/submissions/1cdc8d6a-f0f2-4394-961e-afd19e6ed821

import Mathlib
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_80.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypeSpacesOrthogonalOfClassSumInnerStatement
import Definitions.hex_28.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgebraicModularFormsIrreducibleDecomposition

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
theorem solution {ι : Type} {f : M →ₗ[ℂ] N} (hf : Function.Injective f) {A : ι → Submodule ℂ N}
    (hA : ⨆ i, A i ⊓ LinearMap.range f = LinearMap.range f) : ⨆ i, (A i).comap f = ⊤ := by
  apply Submodule.map_injective_of_injective hf
  rw [Submodule.map_iSup, Submodule.map_top]
  simp_rw [Submodule.map_comap_eq]
  simpa only [inf_comm] using hA
