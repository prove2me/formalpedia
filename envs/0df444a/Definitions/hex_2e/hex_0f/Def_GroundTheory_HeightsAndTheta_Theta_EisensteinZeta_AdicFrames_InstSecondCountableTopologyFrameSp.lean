-- Prove2me | Definitions.hex_2e.hex_0f.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_InstSecondCountableTopologyFrameSp
-- name    : GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_InstSecondCountableTopologyFrameSp
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T13:51:20.070075+00:00
-- url     : https://prove2.me/theorems/2e0f9206-67ef-5df9-a286-0d236998e628
-- title:
--   Inst Second Countable Topology Frame Sp
-- statement:
--   Definitions and structural lemmas for Inst Second Countable Topology Frame Sp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/AdicFrames/InstSecondCountableTopologyFrameSp.lean

import Mathlib
import Definitions.hex_b5.hex_d8.Def_GroundTheory_AutomorphicForms_AdelicUnitaryGroups_Topology
import Definitions.hex_7d.hex_0a.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_IsHermitianForExH
import Theorems.hex_9c.hex_7c.Thm_GroundTheory_Automorphic_AdelicGLn_locallyCompactSpace
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_cc.hex_36.Thm_GroundTheory_Automorphic_t2Space_tensor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace GroundTheory.Heights₂.Theta
namespace IsoFrames
namespace Chart
open Matrix TensorProduct GroundTheory.Automorphic Topology
noncomputable section
variable {K E : Type*} [Field K] [Field E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {R : Type*} [CommRing R] [Algebra K R] [TopologicalSpace R] [IsTopologicalRing R]
attribute [local instance] scTop finite_of_isQuadraticExtension isModuleTopology_tensor
  isTopologicalRing_tensor
theorem t2Space_tensor_product [T2Space R] : T2Space (R ⊗[K] E) := t2Space_tensor R
theorem locallyCompactSpace_A [LocallyCompactSpace R] : LocallyCompactSpace (R ⊗[K] E) :=
  (tensorCoordsHomeomorph R (Module.finBasis K E)).isClosedEmbedding.locallyCompactSpace
theorem secondCountableTopology_A [SecondCountableTopology R] :
    SecondCountableTopology (R ⊗[K] E) :=
  (tensorCoordsHomeomorph R (Module.finBasis K E)).isEmbedding.secondCountableTopology
section Inverse
variable (K E R) in

abbrev bA :
    Module.Basis (Fin (Module.finrank K E)) R (R ⊗[K] E) :=
  Algebra.TensorProduct.basis R (Module.finBasis K E)
abbrev mulMat : R ⊗[K] E →ₐ[R] Matrix (Fin (Module.finrank K E)) (Fin (Module.finrank K E)) R :=
  Algebra.leftMulMatrix (bA K E R)
def ofMulMat (M : Matrix (Fin (Module.finrank K E)) (Fin (Module.finrank K E)) R) : R ⊗[K] E :=
  (bA K E R).equivFun.symm (M *ᵥ (bA K E R).equivFun 1)
variable (hRu : IsOpen {r : R | IsUnit r}) (hRi : ∀ r : R, IsUnit r → ContinuousAt Ring.inverse r)
end Inverse
section Spaces
variable [LocallyCompactSpace R] [T2Space R] [SecondCountableTopology R]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
instance instIsTopologicalAddGroupFrameSp : IsTopologicalAddGroup (FrameSp K E R ι p) :=
  inferInstanceAs (IsTopologicalAddGroup (ι → Fin p → R ⊗[K] E))
instance instLocallyCompactSpaceFrameSp : LocallyCompactSpace (FrameSp K E R ι p) := by
  have := locallyCompactSpace_A (K := K) (E := E) (R := R)
  exact inferInstanceAs (LocallyCompactSpace (ι → Fin p → R ⊗[K] E))
instance instT2SpaceFrameSp : T2Space (FrameSp K E R ι p) := by
  have := t2Space_tensor_product (K := K) (E := E) (R := R)
  exact inferInstanceAs (T2Space (ι → Fin p → R ⊗[K] E))
instance instSecondCountableTopologyFrameSp : SecondCountableTopology (FrameSp K E R ι p) := by
  have := secondCountableTopology_A (K := K) (E := E) (R := R)
  exact inferInstanceAs (SecondCountableTopology (ι → Fin p → R ⊗[K] E))
theorem isClosed_hermSub :
    IsClosed (hermSub K E R p : Set (Matrix (Fin p) (Fin p) (R ⊗[K] E))) := by
  have := t2Space_tensor_product (K := K) (E := E) (R := R)
  exact isClosed_eq ((continuous_id.matrix_map (continuous_conjBase R)).matrix_transpose)
    continuous_id
instance instIsTopologicalAddGroupHermSp : IsTopologicalAddGroup (HermSp K E R p) :=
  inferInstanceAs (IsTopologicalAddGroup (hermSub K E R p))
instance instLocallyCompactSpaceHermSp : LocallyCompactSpace (HermSp K E R p) := by
  have := locallyCompactSpace_A (K := K) (E := E) (R := R)
  exact (isClosed_hermSub (K := K) (E := E) (R := R) (p := p)).isClosedEmbedding_subtypeVal.locallyCompactSpace
instance instT2SpaceHermSp : T2Space (HermSp K E R p) := by
  have := t2Space_tensor_product (K := K) (E := E) (R := R)
  exact inferInstanceAs (T2Space (hermSub K E R p))
instance instSecondCountableTopologyHermSp : SecondCountableTopology (HermSp K E R p) := by
  have := secondCountableTopology_A (K := K) (E := E) (R := R)
  have : SecondCountableTopology (Matrix (Fin p) (Fin p) (R ⊗[K] E)) :=
    inferInstanceAs (SecondCountableTopology (Fin p → Fin p → R ⊗[K] E))
  exact (Topology.IsEmbedding.subtypeVal (p := fun S ↦ S ∈ hermSub K E R p)).secondCountableTopology
end Spaces
end
end Chart
end IsoFrames
end GroundTheory.Heights₂.Theta


