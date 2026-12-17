-- Prove2me | solution 1 for GlobalTheory.RingChain.FrobLin.lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:06:21.454055+00:00
-- url     : https://prove2.me/submissions/6ed7644b-1101-44b3-9484-282ace944add

import Mathlib
import Definitions.hex_d0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingRChain
import Definitions.hex_fd.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrob
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_7d.hex_e7.Thm_GlobalTheory_IsGradedMap_liftQ
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_c2.hex_25.Thm_GlobalTheory_ShFam_Pad_HTBound_Rep_map_mul
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory.RingChain GlobalTheory.PerfdLat
open scoped TensorProduct Pointwise ChangeOfRings
open GlobalTheory GlobalTheory.RingChain GlobalTheory.RingChain.FrobLin
variable {A : Type} [CommRing A]
variable {p q : ℕ} {M N N' : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] [AddCommGroup N'] [Module A N']
namespace GlobalTheory.RingChain.FrobLin
theorem _root_.solution (f : A →+* A ⧸ Ideal.span {(p : A)}) (hf : ∀ a, f a = Ideal.Quotient.mk _ (a ^ q)) (τ : M →+ N)
    (hp : ∀ y : N, (p : A) • y = 0) (hτ : ∀ (a : A) (x : M), τ (a • x) = a ^ q • τ x) :
    ∃ u : (ModuleCat.extendScalars f).obj (ModuleCat.of A M) →+ N,
      ∀ (a : A) (x : M), u ((Ideal.Quotient.mk _ a : A ⧸ Ideal.span {(p : A)}) ⊗ₜ[A, f] x) = a • τ x := by
  let X : ModuleCat A := (ModuleCat.restrictScalars f).obj (ModuleCat.of _ (A ⧸ Ideal.span {(p : A)}))
  let k : A → X := fun r => (Ideal.Quotient.mk _ r : A ⧸ Ideal.span {(p : A)})
  have hs : ∀ r s : A, r • k s = k (r ^ q * s) := fun r s => by
    change f r * Ideal.Quotient.mk _ s = Ideal.Quotient.mk _ _
    rw [hf, map_mul]
  let v : (A ⧸ Ideal.span {(p : A)}) →ₗ[A] (M →+ N) :=
    Submodule.liftQ (Ideal.span {(p : A)}) (LinearMap.toSpanSingleton A (M →+ N) τ) (by
      rw [Ideal.span_le, Set.singleton_subset_iff]
      exact AddMonoidHom.ext fun x => hp _)
  let v' : X →+ (M →+ N) := v.toAddMonoidHom
  have hv : ∀ a x, v' (k a) x = a • τ x := fun _ _ => rfl
  let u : X ⊗[A] M →+ N := TensorProduct.liftAddHom v' fun r b x => by
    obtain ⟨s, rfl⟩ : ∃ s, k s = b := Ideal.Quotient.mk_surjective (I := Ideal.span {(p : A)}) b
    rw [hs, hv, hv, hτ, mul_comm, mul_smul]
  exact ⟨u, fun a x => hv a x⟩
end GlobalTheory.RingChain.FrobLin
