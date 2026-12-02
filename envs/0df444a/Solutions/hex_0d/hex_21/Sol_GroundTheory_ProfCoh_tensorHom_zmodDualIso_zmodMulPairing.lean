-- Prove2me | solution 1 for GroundTheory.ProfCoh.tensorHom_zmodDualIso_zmodMulPairing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T11:08:14.637536+00:00
-- url     : https://prove2.me/submissions/e26dbb91-ea8b-4ea4-acc1-52ecb398424c

import Mathlib
import Definitions.hex_ca.hex_1e.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_NsmulEqZeroOfNonemptyAddEquiv
import Definitions.hex_ec.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Torsion
import Definitions.hex_87.hex_ec.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_TensorHomZmodDualIsoZmodMulPairing
import Theorems.hex_4e.hex_ab.Thm_GroundTheory_ProfCoh_tensorHom_dualEvalAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory
universe u
attribute [local instance 2000] Rep.hV2
attribute [local instance 3000] zmodULiftModule
variable {G : Type u} [Group G] {n : ℕ}
variable (n) (D : Rep.{u} (ULift.{u} ℤ) G) (hD : ∀ d : D, n • d = 0)
namespace GroundTheory.ProfCoh
theorem _root_.solution :
    (𝟙 (zmodRep.{u} G n) ⊗ₘ (zmodDualIso n D hD).hom) ≫ zmodMulPairing n D hD =
      evalPairing D (zmodRep.{u} G n) :=
  tensorHom_dualEvalAt D (zmodRep.{u} G n) (ULift.up 1) (fun _ => rfl) _ fun a ν => by
    obtain ⟨a⟩ := a
    change zmodMulAddHom n hD a (ν (ULift.up 1)) = ν (ULift.up a)
    rw [zmodMulAddHom_apply]
    exact (dualRep_zmodRep_apply n D ν a).symm
end GroundTheory.ProfCoh
