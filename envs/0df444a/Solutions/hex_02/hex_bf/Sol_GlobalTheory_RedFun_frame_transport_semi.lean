-- Prove2me | solution 1 for GlobalTheory.RedFun.frame_transport_semi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:49:59.455239+00:00
-- url     : https://prove2.me/submissions/6e0d8d59-f5cc-462f-b3ef-9ea5c1b5bb9e

import Mathlib
import Definitions.hex_a8.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardLeOfSpan
import Definitions.hex_5e.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsExactFunctorPhiGammaOfFrames
import Theorems.hex_02.hex_e2.Thm_GlobalTheory_RedFun_vc_const_smul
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
variable {k : Type} [Field k] {Rk : Type} [CommRing Rk] [Algebra k Rk] {κ : k⸨X⸩ →+* Rk}
namespace GlobalTheory.RedFun
theorem _root_.solution {ε ε' : Rk} {m m' : ℕ} {β : Vc k m →+ Rk ⊗[k] (Fin m → k)}
    {β' : Vc k m' →+ Rk ⊗[k] (Fin m' → k)} (h : IsFrame κ ε β) (h' : IsFrame κ ε' β')
    (T : Rk ⊗[k] (Fin m → k) →ₗ[k] Rk ⊗[k] (Fin m' → k)) (s : k⸨X⸩ →ₐ[k] k⸨X⸩)
    (hT : ∀ c y, T (κ c • y) = κ (s c) • T y) (hst : ∀ x, ∃ y, β' y = T (β x)) :
    ∃ u : Vc k m →ₗ[k] Vc k m', (∀ x, β' (u x) = T (β x)) ∧ Semi s u := by
  obtain ⟨u, hu, hs⟩ := frame_transport h h' T.toAddMonoidHom s hT hst
  refine ⟨{ toFun := u, map_add' := map_add u, map_smul' := fun c x => ?_ }, hu, hs⟩
  rw [RingHom.id_apply, vc_const_smul, vc_const_smul, hs, AlgHom.commutes]
end GlobalTheory.RedFun
