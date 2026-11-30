-- Prove2me | solution 1 for UpperTheory.V.Ws.Asm.pair_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:58:27.123635+00:00
-- url     : https://prove2.me/submissions/552d2970-4da0-4a01-8551-5dfb2ee4af0b

import Definitions.hex_df.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_SpaceMap
import Definitions.hex_1c.hex_91.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_AlgHomResUnique
import Definitions.hex_b4.hex_be.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_SomeInOfLocZero
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom



set_option autoImplicit false
open IsLocalRing Polynomial UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
open UpperTheory UpperTheory.V UpperTheory.V.Ws UpperTheory.V.Ws.Asm
variable {O Γ R R' : Type} [CommRing O] [Group Γ] [CommRing R] [CommRing R'] {Φ : Fr O Γ} {a : O →+* R} {P : PD Φ.ι Γ R}
namespace UpperTheory.V.Ws.Asm
theorem _root_.solution (f : R →+* R') (hf : Function.Injective f) (h : Φ.IsPair (f.comp a) (P.map f)) : Φ.IsPair a P := by
  have hi : ∀ X Y : M4 R, X.map f = Y.map f → X = Y := fun X Y e => Matrix.map_injective hf e
  have z : ∀ x, f x = 0 → x = 0 := fun x => (map_eq_zero_iff f hf).1
  have gs : ∀ (ν : R) (X : M4 R), IsGSp (f ν) (X.map f) → IsGSp ν X := fun ν X k => by
    unfold IsGSp at k ⊢
    apply hi
    rw [Matrix.map_mul, ← adj_map, k]
    ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  refine ⟨fun g => gs _ _ (h.mult g), fun g hg => hi _ _ ?_, fun i j hij => z _ (h.nrm hij),
    fun v => ⟨gs _ _ (by rw [map_one]; exact (h.low v).1), fun i => hf ?_, fun i j hij => z _ ((h.low v).2.2 i j hij)⟩,
    fun v s hs i j hij => z _ ?_, fun v s hs i => hf ?_⟩
  · exact (h.kill g hg).trans (Matrix.map_one f (map_zero f) (map_one f)).symm
  · rw [map_one]; exact (h.low v).2.1 i
  · have k := h.flag v s hs i j hij
    rwa [PD.map_flag] at k
  · rw [map_one, ← PD.map_ψ]; exact h.mu v s hs i
end UpperTheory.V.Ws.Asm
