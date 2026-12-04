-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.reesCoefFam_reesMul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T16:29:43.750483+00:00
-- url     : https://prove2.me/submissions/22ad31b9-fd89-4878-9dae-55ad2031f212

import Mathlib
import Definitions.hex_18.hex_80.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalCechLemmas
import Definitions.hex_1f.hex_62.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalCechSmul
import Theorems.hex_47.hex_9a.Thm_GroundTheory_Arith_SchemeCoh_cls_sum
import Theorems.hex_3f.hex_46.Thm_GroundTheory_Arith_SchemeCoh_reesCoef_reesInr_smul
import Theorems.hex_04.hex_3b.Thm_GroundTheory_Arith_SchemeCoh_CechFamily_cechH_cls
import Theorems.hex_70.hex_d5.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_isAffineOpen_inter
import Theorems.hex_1a.hex_7d.Thm_GroundTheory_Arith_SchemeCoh_push_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
attribute [local instance] algebraOfOver
variable {A : Type u} [CommRing A] [IsNoetherianRing A] (I : Ideal A) {X : Scheme.{u}}
  [X.Over (Spec (.of A))] {F : X.Modules} [F.IsQuasicoherent] (hF : IsCoherent F)
variable {ι : Type u} (𝔘 : ι → X.Opens)
  (hU : ∀ (m : ℕ) (t : Fin (m + 1) → ι), IsAffineOpen (⨅ a, 𝔘 (t a))) (p : ℕ)
set_option maxHeartbeats 4000000
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution (r : reesAlgebra I) (N : ℕ) (x : cechH (reesPre I F) 𝔘 p) :
    (reesCoefFam I hF 𝔘 hU N).cechH p (cechHMap 𝔘 (modulesAbMap (reesMul I F r)).hom p x) =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal N,
        ((r : Polynomial A).coeff ij.1) • (reesCoefFam I hF 𝔘 hU ij.2).cechH p x := by
  obtain ⟨σ, hσ, rfl⟩ := exists_cls x
  have hterm : ∀ ij : ℕ × ℕ, ((r : Polynomial A).coeff ij.1) •
      (reesCoefFam I hF 𝔘 hU ij.2).cechH p (cls σ hσ) =
      cls (push 𝔘 (smulAbRingHom F (algebraMap A Γ(X, ⊤) ((r : Polynomial A).coeff ij.1))).hom p
        ((reesCoefFam I hF 𝔘 hU ij.2).cochain p σ))
        (by rw [← push_d, ← CechFamily.cochain_d, hσ, map_zero, map_zero]) := fun ij => rfl
  rw [Finset.sum_congr rfl (fun ij _ => hterm ij), ← cls_sum]
  · rw [cechHMap_cls, CechFamily.cechH_cls]
    refine cls_congr 𝔘 (funext fun t => ?_) _ _
    rw [Finset.sum_apply]
    exact reesCoef_reesInr_smul I hF (isAffineOpen_inter 𝔘 hU t) r N (σ t)
  · rw [map_sum]
    exact Finset.sum_eq_zero fun ij _ => by
      rw [← push_d, ← CechFamily.cochain_d, hσ, map_zero, map_zero]
end GroundTheory.Arith.SchemeCoh
