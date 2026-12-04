-- Prove2me | solution 1 for GroundTheory.ProfCoh.zmodToCyclic_tensor_zmodMulPairingRight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:31:31.21459+00:00
-- url     : https://prove2.me/submissions/29ca0846-71f3-4980-8452-d21707498e3b

import Mathlib
import Definitions.hex_fd.hex_fb.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Natural
import Definitions.hex_f2.hex_58.Def_GroundTheory_ProfiniteCohomology_CupProducts_Graded
import Definitions.hex_55.hex_7f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Induced
import Definitions.hex_ec.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Torsion
import Definitions.hex_c6.hex_16.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseFormal
import Theorems.hex_24.hex_c1.Thm_GroundTheory_ProfCoh_zmodMulPairing_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.ProfCoh.zmodMulPairing_tmul



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory
universe u
attribute [local instance 2000] Rep.hV2
variable {G : Type u} [Group G] {n : ℕ} (D : Rep.{u} (ULift.{u} ℤ) G) (e : D ≃+ ZMod n)
  (htriv : ∀ (g : G) (d : D), D.ρ g d = d)
variable (hD : ∀ d : D, n • d = 0)
namespace GroundTheory.ProfCoh
theorem _root_.solution [NeZero n] :
    (zmodToCyclic D e htriv ⊗ₘ 𝟙 (zmodRep.{u} G n)) ≫ zmodMulPairingRight n D hD =
      (𝟙 (zmodRep.{u} G n) ⊗ₘ zmodToCyclic D e htriv) ≫ zmodMulPairing n D hD := by
  have he : ∀ a : ZMod n, e.symm a = a.val • e.symm 1 := fun a => by
    conv_lhs => rw [← ZMod.natCast_zmod_val a]
    rw [← nsmul_one, map_nsmul]
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (TensorProduct.ext' fun (a b : ULift.{u} (ZMod n)) => ?_))
  change (zmodMulPairing n D hD).hom (b ⊗ₜ[ULift.{u} ℤ] e.symm a.down) =
    (zmodMulPairing n D hD).hom (a ⊗ₜ[ULift.{u} ℤ] e.symm b.down)
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  rw [zmodMulPairing_tmul, zmodMulPairing_tmul, ZMod.cast_eq_val, ZMod.cast_eq_val, natCast_zsmul, natCast_zsmul,
    he a, he b, smul_smul, smul_smul, mul_comm]
end GroundTheory.ProfCoh
