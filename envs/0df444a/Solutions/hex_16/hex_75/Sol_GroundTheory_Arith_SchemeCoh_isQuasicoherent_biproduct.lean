-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.isQuasicoherent_biproduct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T12:32:33.9867+00:00
-- url     : https://prove2.me/submissions/a1086cb0-195e-4b4c-92b2-1dc0b766396c

import Mathlib
import Definitions.hex_dd.hex_df.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_CokernelCoherent
import Definitions.hex_5d.hex_d4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_HasFiniteBiproductsModules
import Theorems.hex_00.hex_35.Thm_GroundTheory_Arith_SchemeCoh_resF_app
import Theorems.hex_77.hex_53.Thm_GroundTheory_Arith_SchemeCoh_biproduct_app_eq_sum
import Theorems.hex_c3.hex_e3.Thm_GroundTheory_Arith_SchemeCoh_app_smul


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
variable {X : Scheme.{u}}
variable {ι : Type} [Fintype ι] [DecidableEq ι] (M : ι → X.Modules)
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution [∀ i, (M i).IsQuasicoherent] : (⨁ M).IsQuasicoherent := by
  refine isQuasicoherent_of_affineCover _ (fun V : X.affineOpens => (V : X.Opens)) (fun V => V.2)
    (iSup_affineOpens_eq_top X) ?_ ?_
  · intro V f m
    have key : ∀ j, ∃ (e : ℕ) (m' : Γ(M j, (V : X.Opens))),
        resF (M j) (X.basicOpen_le f) m' =
          resO (X.basicOpen_le f) f ^ e • (biproduct.π M j).app _ m :=
      fun j => qcoh_exists_res_eq (M j) V.2 f _
    choose e m' hm' using key
    refine ⟨∑ j, e j, ∑ j, (biproduct.ι M j).app _ (f ^ (∑ k, e k - e j) • m' j), ?_⟩
    rw [map_sum]
    conv_rhs => rw [biproduct_app_eq_sum M _ m, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [resF_app, resF_smul, hm' j, smul_smul, map_pow, ← pow_add,
      Nat.sub_add_cancel (Finset.single_le_sum (fun k _ => Nat.zero_le (e k))
        (Finset.mem_univ j)), Scheme.Modules.Hom.app_smul]
  · intro V f m hm
    have key : ∀ j, ∃ e : ℕ, f ^ e • (biproduct.π M j).app _ m = 0 := fun j => by
      refine qcoh_exists_pow_smul_eq_zero (M j) V.2 f _ ?_
      rw [resF_app, hm, map_zero]
    choose e he using key
    refine ⟨∑ j, e j, ?_⟩
    rw [biproduct_app_eq_sum M _ m, Finset.smul_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Scheme.Modules.Hom.app_smul, ← Nat.sub_add_cancel (Finset.single_le_sum
      (fun k _ => Nat.zero_le (e k)) (Finset.mem_univ j)), pow_add, mul_smul, he j, smul_zero,
      map_zero]
end GroundTheory.Arith.SchemeCoh
