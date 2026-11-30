-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__c3sub_span_gmap_bc9d569c1b48
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T15:20:38.128169+00:00
-- url     : https://prove2.me/submissions/e6f13be6-cd06-4682-8832-9cb7b43d616d

import Definitions.hex_ef.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_PrimitiveMeanOverWords
import Definitions.hex_0d.hex_a0.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IsomAct
import Definitions.hex_3c.hex_e5.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_IdxRules
import Definitions.hex_3a.hex_42.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GenusMassPosOfMassLowerBound
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {K : Type} [Field K] [NumberField K] [StarRing K] {V : Type} [AddCommGroup V] [Module K V] [Module (𝓞 K) V]
  [IsScalarTower (𝓞 K) K V]
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution (γ : V ≃ₗ[K] V) (M : Submodule (𝓞 K) V) :
    (Submodule.span K ((Formalism.HermitianLatticesTheory.gmap γ M : Submodule (𝓞 K) V) : Set V)).restrictScalars (𝓞 K) =
      Formalism.HermitianLatticesTheory.gmap γ ((Submodule.span K (M : Set V)).restrictScalars (𝓞 K)) := by
  unfold Formalism.HermitianLatticesTheory.gmap
  have key : Submodule.span K (⇑(LinearMap.restrictScalars (𝓞 K) (γ : V →ₗ[K] V)) '' (M : Set V)) =
      (Submodule.span K (M : Set V)).map (γ : V →ₗ[K] V) :=
    Submodule.span_image (γ : V →ₗ[K] V)
  ext x
  rw [Submodule.restrictScalars_mem, Submodule.map_coe, key]
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
    exact Submodule.mem_map.mpr ⟨y, hy, rfl⟩
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
    exact Submodule.mem_map.mpr ⟨y, hy, rfl⟩
end Formalism.MainNotions.BridgeLemma₂
