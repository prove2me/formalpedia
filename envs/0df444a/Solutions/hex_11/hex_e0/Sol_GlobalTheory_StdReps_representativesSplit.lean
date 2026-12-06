-- Prove2me | solution 1 for GlobalTheory.StdReps.representativesSplit
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:35:32.71321+00:00
-- url     : https://prove2.me/submissions/dcc6d719-3bd4-42d8-97c1-b8730f8b4bca

import Mathlib
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_a3.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_StrongApproximationUnitaryCongruence
import Definitions.hex_d6.hex_73.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_StandardDeterminantUnit
import Definitions.hex_5f.hex_47.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsUnitaryCarries
import Theorems.hex_6c.hex_c9.Thm_GlobalTheory_StdReps_exists_unitary_carries
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section Lemmas
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end Lemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section Lemmas
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end Lemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section Lemmas
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end Lemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section Lemmas
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end Lemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section Lemmas
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end Lemmas
end Formalism.L2.Col
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.StdReps
open Formalism.L2.Col Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
variable [StarRing E]
theorem solution : GlobalTheory.IndefiniteRowSideFullHecke.StandardDeterminantUnit.RepresentativesSplit := by
  intro E _ _ _ n ST SG hST d
  obtain ⟨g, hg, hc⟩ := exists_unitary_carries hST d.2.lat
  let f : Sp E n ≃ₗ[E] Sp E n := Matrix.toLin'OfInv (M := gᴴ) (M' := g) hg (mul_eq_one_comm.1 hg)
  have hf : ∀ x, f x = g *ᵥ x := fun x => rfl
  have hU : f ∈ UF E n := by
    intro x y
    rw [hf, hf, hStd_apply, hStd_apply]
    change star (g *ᵥ x) ⬝ᵥ (g *ᵥ y) = star x ⬝ᵥ y
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hg, one_mulVec]
  refine ⟨⟨f, hU⟩, fun P hP => ?_⟩
  ext x
  change x ∈ localization₂ P.asIdeal (gmap f d.1.N) ↔ _
  rw [mem_localization_gmap, ← (hc P hP).2, ← hf, LinearEquiv.apply_symm_apply]
