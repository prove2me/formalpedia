-- Prove2me | solution 1 for GroundTheory.ProfCoh.AdditiveFunction.toFun_funRep_sigma
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T16:03:53.010053+00:00
-- url     : https://prove2.me/submissions/d561d044-b158-41eb-8668-75a797b8eff0

import Mathlib
import Definitions.hex_5d.hex_22.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_Additive
import Definitions.hex_9d.hex_09.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_ArtinDefs
import Definitions.hex_f7.hex_5d.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_ArtinCount
import Definitions.hex_1e.hex_f7.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_PermLattice
import Definitions.hex_ae.hex_02.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_OrbitInvariants
import Definitions.hex_15.hex_1b.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_ToFunEqZeroOfForallIsCyclic
import Theorems.hex_86.hex_b3.Thm_GroundTheory_ProfCoh_AdditiveFunction_toFun_piFamilyRep
import Theorems.hex_6e.hex_50.Thm_GroundTheory_ProfCoh_AdditiveFunction_toFun_congr
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open MulAction Representation
open scoped TensorProduct
universe u
attribute [local instance] QuotientGroup.subsingleton_quotient_top
open GroundTheory.ProfCoh.AdditiveFunction
variable {l : ℕ} {Γ : Type u} [Group Γ] (d : AdditiveFunction.{u} l Γ)
namespace GroundTheory.ProfCoh.AdditiveFunction
theorem _root_.solution {N : Type u} [AddCommGroup N] [Module (ZMod l) N] [Finite N]
    (σ : Representation (ZMod l) Γ N) {J : Type u} [Fintype J] (Y : J → Type u)
    [∀ j, MulAction Γ (Y j)] [∀ j, Finite (Y j)] :
    d.toFun ((Σ j, Y j) → N) (funRep (Σ j, Y j) σ) = ∑ j, d.toFun (Y j → N) (funRep (Y j) σ) := by
  rw [← d.toFun_piFamilyRep J (fun j => Y j → N) (fun j => funRep (Y j) σ)]
  exact d.toFun_congr _ _ (LinearEquiv.piCurry (ZMod l) fun j (_ : Y j) => N) fun γ F => rfl
end GroundTheory.ProfCoh.AdditiveFunction
