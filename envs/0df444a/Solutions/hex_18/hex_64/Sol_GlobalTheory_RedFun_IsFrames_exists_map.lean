-- Prove2me | solution 1 for GlobalTheory.RedFun.IsFrames.exists_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:45:30.698104+00:00
-- url     : https://prove2.me/submissions/7722fb66-656d-4271-ba0a-03dd30dd147b

import Mathlib
import Definitions.hex_a8.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardLeOfSpan
import Definitions.hex_5e.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsExactFunctorPhiGammaOfFrames
import Theorems.hex_51.hex_bd.Thm_GlobalTheory_RedFun_frame_transport

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RedFun
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps GlobalTheory.Present GlobalTheory.RedFun Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries TensorProduct
variable {k G : Type} [Field k] [Group G] {Rk : Type} [CommRing Rk] [Algebra k Rk] {l n : ℕ} [NeZero n]
  {R : RingPG k l} {κ : k⸨X⸩ →+* Rk} {φ : Rk →ₐ[k] Rk} {a : G → (Rk →ₐ[k] Rk)} {g₀ : G} {ε : ZMod n → Rk}
  {Obj : Ob k G → Prop} {β : ∀ A : Ob k G, ZMod n → (Vc k A.m →+ Rk ⊗[k] (Fin A.m → k))}
namespace GlobalTheory.RedFun
namespace IsFrames
theorem _root_.solution (H : IsFrames R κ φ a g₀ ε Obj β) (A B : Ob k G)
    (f : (Fin A.m → k) →ₗ[k] (Fin B.m → k)) (i : ZMod n) :
    ∃ u : Vc k A.m →ₗ[k⸨X⸩] Vc k B.m, Obj A → Obj B → IsHom A B f →
      ∀ x, β B i (u x) = f.baseChange Rk (β A i x) := by
  by_cases h : Obj A ∧ Obj B ∧ IsHom A B f
  · obtain ⟨hA, hB, hf⟩ := h
    obtain ⟨u, hu, hs⟩ := frame_transport (H.frame A hA i) (H.frame B hB i) (f.baseChange Rk).toAddMonoidHom id
      (fun c y => map_smul (f.baseChange Rk) _ _) (H.st_map A B f hA hB hf i)
    exact ⟨{ toFun := u, map_add' := map_add u, map_smul' := hs }, fun _ _ _ => hu⟩
  · exact ⟨0, fun hA hB hf => (h ⟨hA, hB, hf⟩).elim⟩
end IsFrames
end GlobalTheory.RedFun
