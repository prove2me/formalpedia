-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GE.closedSys_pullSys
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T01:53:21.125423+00:00
-- url     : https://prove2.me/submissions/4533bfb0-7607-45dd-a41e-69f15076c2f2

import Mathlib
import Definitions.hex_e0.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowIdeal
import Definitions.hex_e3.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuasicoherentSupSections
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_8b.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedSystemPullback
import Theorems.hex_42.hex_a7.Thm_GlobalTheory_CompanionTheory_GE_arrow_comp_cokernel_eq_zero
import Theorems.hex_52.hex_7e.Thm_GlobalTheory_CompanionTheory_GE_closedSys_pow
import Theorems.hex_68.hex_f5.Thm_GlobalTheory_CompanionTheory_GE_powSub_succ_le
import Theorems.hex_74.hex_98.Thm_GlobalTheory_CompanionTheory_GE_pullback_map_comp_eq_zero_iff
import Theorems.hex_df.hex_14.Thm_GlobalTheory_CompanionTheory_GE_supsecs
import Theorems.hex_f9.hex_c8.Thm_P2M_GlobalTheory_CompanionTheory_GE_pullback_idealPow__comp_eq_zero_628ad038e2fd
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false

section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
universe w' w u
noncomputable section
namespace GlobalTheory.QCoh
variable {X : Scheme.{u}} {M N P : X.Modules} {U V : X.Opens}
section Colimits
variable {J : Type w} [Category.{w'} J]
set_option backward.isDefEq.respectTransparency false
end Colimits
end GlobalTheory.QCoh
end
end
section
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh TensorProduct
namespace GlobalTheory.CompanionTheory.GE
attribute [local instance] algebraOfOver
variable {X Z : Scheme.{0}}
variable {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A)
private theorem isQuasicoherent_imageSubobject_of_isQuasicoherent {W : Scheme.{0}} {M N : W.Modules} (f : M ⟶ N)
    (T : Subobject N) (hT : T = imageSubobject f) :
    SheafOfModules.IsQuasicoherent M ∧ SheafOfModules.IsQuasicoherent N →
      SheafOfModules.IsQuasicoherent (Subobject.underlying.obj T) := by
  subst hT
  have e := (imageSubobjectIso f).symm
  intro h
  exact @GlobalTheory.QCoh.isQuasicoherent_of_iso _ _ _ e (@GlobalTheory.QCoh.isQuasicoherent_image _ _ _ f h.1 h.2)
end GlobalTheory.CompanionTheory.GE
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
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE
attribute [local instance] algebraOfOver
variable {X Z : Scheme.{0}}
variable {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A)
theorem solution {X Z : Scheme.{0}} [X.Over (Spec (.of A))] [Z.Over (Spec (.of A))]
    [IsLocallyNoetherian X] (φ : Z ⟶ X) (hφ : φ ≫ (X ↘ Spec (.of A)) = (Z ↘ Spec (.of A)))
    {E : X.Modules} (hE : IsCoherent E) {S : ℕ → Subobject E} (hS : ClosedSys I E S) :
    ClosedSys I ((Scheme.Modules.pullback φ).obj E) (pullSys I φ E S) := by
  have hle : ∀ e, S (e + 1) ≤ S e := fun e => by
    rw [hS.succ e]
    exact le_sup_left
  unfold GlobalTheory.CompanionTheory.GE.pullSys
  refine ⟨fun e => ?_, fun e => le_sup_right, fun e => ?_⟩
  · have hpb : SheafOfModules.IsQuasicoherent ((Scheme.Modules.pullback φ).obj E) :=
      @GlobalTheory.QCoh.isQuasicoherent_pullback _ _ φ E hE.1
    exact (GlobalTheory.CompanionTheory.GE.supsecs hpb _ _
      (isQuasicoherent_imageSubobject_of_isQuasicoherent ((Scheme.Modules.pullback φ).map (S e).arrow) _ rfl
        ⟨@GlobalTheory.QCoh.isQuasicoherent_pullback _ _ φ _ (hS.qcoh e), hpb⟩)
      ((@closedSys_pow A _ _ I _ _ ((Scheme.Modules.pullback φ).obj E) hpb).qcoh e)).1
  · apply le_antisymm
    · refine sup_le ?_ le_sup_right
      generalize hT : (imageSubobject ((Scheme.Modules.pullback φ).map (S (e + 1)).arrow) ⊔
          powSub I ((Scheme.Modules.pullback φ).obj E) (e + 1 + 1)) ⊔
          powSub I ((Scheme.Modules.pullback φ).obj E) (e + 1) = T
      have hT1 : imageSubobject ((Scheme.Modules.pullback φ).map (S (e + 1)).arrow) ≤ T := by
        rw [← hT]
        exact le_sup_left.trans le_sup_left
      have hT2 : powSub I ((Scheme.Modules.pullback φ).obj E) (e + 1) ≤ T := by
        rw [← hT]
        exact le_sup_right
      have hK : S e ≤ kernelSubobject ((Scheme.Modules.pullbackPushforwardAdjunction φ).homEquiv E _
          (cokernel.π T.arrow)) := by
        rw [hS.succ e]
        refine sup_le (le_kernelSubobject _ _ ?_) (le_kernelSubobject _ _ ?_)
        · refine (pullback_map_comp_eq_zero_iff φ _ _).1 ?_
          have e1 := imageSubobject_arrow_comp ((Scheme.Modules.pullback φ).map (S (e + 1)).arrow)
          refine (congrArg (· ≫ cokernel.π T.arrow) e1).symm.trans ?_
          rw [Category.assoc, arrow_comp_cokernel_eq_zero hT1, Limits.comp_zero]
        · have e2 := (pullback_map_comp_eq_zero_iff φ _ _).1
            (pullback_idealPowι_comp_eq_zero I φ hφ E (e + 1) hT2)
          have e3 := Subobject.underlyingIso_hom_comp_eq_mk
            (GroundTheory.Arith.SchemeCoh.idealPowι I E (e + 1))
          exact (congrArg (· ≫ _) e3.symm).trans
            ((Category.assoc _ _ _).trans (by rw [e2]; exact Limits.comp_zero))
      have hz : (S e).arrow ≫ (Scheme.Modules.pullbackPushforwardAdjunction φ).homEquiv E _
          (cokernel.π T.arrow) = 0 := by
        rw [← Subobject.ofLE_arrow hK, Category.assoc, kernelSubobject_arrow_comp, Limits.comp_zero]
      exact imageSubobject_le _ (Abelian.monoLift _ _ ((pullback_map_comp_eq_zero_iff φ _ _).2 hz))
        (Abelian.monoLift_comp _ _ _)
    · have him : imageSubobject ((Scheme.Modules.pullback φ).map (S (e + 1)).arrow) ≤
          imageSubobject ((Scheme.Modules.pullback φ).map (S e).arrow) := by
        rw [← Subobject.ofLE_arrow (hle e), Functor.map_comp]
        exact imageSubobject_comp_le _ _
      exact sup_le (sup_le (him.trans le_sup_left)
        ((powSub_succ_le I _ (e + 1)).trans le_sup_right)) le_sup_right
