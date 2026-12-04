-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeLocal.DlogApprox.frame_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T19:34:47.801389+00:00
-- url     : https://prove2.me/submissions/328880f3-38bf-4860-9ddd-951331ac5be3

import Mathlib
import Definitions.hex_c5.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_LocDefs
import Definitions.hex_01.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_GlobSerreSt
import Definitions.hex_86.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RepUnique
import Definitions.hex_d0.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StCocycle
import Definitions.hex_6e.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeCocycleClassIndependent
import Definitions.hex_7b.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFrameTaylorClassEq
import Theorems.hex_b9.hex_7e.Thm_GlobalTheory_CompanionTheory_ConeLocal_DlogApprox_alg_core
import Theorems.hex_58.hex_ca.Thm_GlobalTheory_CompanionTheory_ConeLocal_DlogApprox_mul2
import Theorems.hex_39.hex_5a.Thm_GlobalTheory_CompanionTheory_ConeLocal_DlogApprox_const1
import Theorems.hex_f0.hex_44.Thm_GlobalTheory_Cris_Thick_Hom_mem
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Pb GlobalTheory.CompanionTheory.ConeLocal
open GlobalTheory.CatH (face toLast)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeLocal GlobalTheory.CompanionTheory.ConeLocal.DlogApprox
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {Φ : PDF R C}
namespace GlobalTheory.CompanionTheory.ConeLocal.DlogApprox
theorem _root_.solution {Fil : ℤ → IdF Φ.A} (hF : IsFil Φ Fil) {d : ℕ} (E : Frame Φ d) (hc : E.GrConst Fil)
    (p : Fin d → Φ.A.obj E.D → Φ.A.obj E.D) (ht : Taylor Fil E p) (σ : ∀ T : C, E.D ⟶ T)
    (G : Φ.A.obj E.D) (hG : IsUnit G) {T T' : C} (φ : T ⟶ T') {H H0 W : Φ.A.obj T'}
    (hH : H ∈ Φ.J.S T') (hH0 : H0 ∈ Φ.J.S T')
    (hW : W * ((1 + H0) * (Φ.A.map (σ T ≫ φ)).hom G) = 1) :
    (1 + H) * (Φ.A.map (σ T')).hom G * W - 1 -
      (∑ i, E.a σ i φ * (Φ.A.map (σ T')).hom (Ring.inverse G * p i G) + (H - H0)) ∈ (Fil 2).S T' := by
  set v := (Φ.A.map (σ T ≫ φ)).hom with hv
  set w := (Φ.A.map (σ T')).hom with hw
  have hI : v G * v (Ring.inverse G) = 1 := by
    rw [← map_mul, Ring.mul_inverse_cancel _ hG, map_one]
  have hD : w G - v G ∈ Φ.J.S T' := const1 hF hc _ _ G
  have h1 := alg_core (Φ.J.S T') ((Fil 2).S T') (mul2 hF T') hH hH0 hD hI hW
  have h2 := ((Fil 2).S T').mul_mem_left (v (Ring.inverse G)) (ht T' (σ T') (σ T ≫ φ) G)
  have h3 : ∑ i, E.a σ i φ * (v (Ring.inverse G * p i G) - w (Ring.inverse G * p i G)) ∈ (Fil 2).S T' :=
    ((Fil 2).S T').sum_mem fun i _ => mul2 hF T' _ (E.mem i _ _) _ (const1 hF hc _ _ _)
  have h4 : ∑ i, E.a σ i φ * (v (Ring.inverse G * p i G) - w (Ring.inverse G * p i G)) =
      v (Ring.inverse G) * ∑ i, E.a σ i φ * v (p i G) - ∑ i, E.a σ i φ * w (Ring.inverse G * p i G) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul v]
    ring
  have h5 : (∑ k, E.τ k (σ T ≫ φ) (σ T') * v (p k G)) = ∑ i, E.a σ i φ * v (p i G) := rfl
  rw [h4] at h3
  change v (Ring.inverse G) * (w G - v G - ∑ k, E.τ k (σ T ≫ φ) (σ T') * v (p k G)) ∈ _ at h2
  rw [h5] at h2
  have e : (1 + H) * w G * W - 1 - (∑ i, E.a σ i φ * w (Ring.inverse G * p i G) + (H - H0)) =
      ((1 + H) * (v G + (w G - v G)) * W - 1 - ((w G - v G) * v (Ring.inverse G) + H - H0)) +
      v (Ring.inverse G) * (w G - v G - ∑ i, E.a σ i φ * v (p i G)) +
      (v (Ring.inverse G) * (∑ i, E.a σ i φ * v (p i G)) - ∑ i, E.a σ i φ * w (Ring.inverse G * p i G)) := by
    ring
  rw [e]
  exact ((Fil 2).S T').add_mem (((Fil 2).S T').add_mem h1 h2) h3
end GlobalTheory.CompanionTheory.ConeLocal.DlogApprox
