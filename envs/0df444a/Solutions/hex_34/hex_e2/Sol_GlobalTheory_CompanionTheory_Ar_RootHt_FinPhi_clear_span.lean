-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.RootHt.FinPhi.clear_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:36:17.847728+00:00
-- url     : https://prove2.me/submissions/269625e2-8157-465c-abd7-7a368edcfd1c

import Mathlib
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_78.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrGenOfIsFlagVBOn
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_22.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExistsUniqueSemilinearStatement
import Definitions.hex_db.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelIsBaseChangeStatement
import Definitions.hex_18.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeEvalAtLocalRingStatement
import Definitions.hex_78.hex_98.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GradedSandwichDegreeBoundStatement
import Definitions.hex_1c.hex_55.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeRegularAtLocalPointStatement
import Definitions.hex_b9.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordDegreeBoundGeneric
import Theorems.hex_4e.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_add
import Theorems.hex_92.hex_8d.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_smul
import Theorems.hex_05.hex_4b.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_add
import Theorems.hex_84.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_smul
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.RootHt GroundTheory.Heights₂.Heights
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.RootHt GlobalTheory.CompanionTheory.Ar.RootHt.FinPhi
variable {L : Type} [Field L] [NumberField L] {B T : Type} [AddCommGroup B] [Module (𝓞 L) B]
  [AddCommGroup T] [Module L T] [Module (𝓞 L) T] [IsScalarTower (𝓞 L) L T]
namespace GlobalTheory.CompanionTheory.Ar.RootHt.FinPhi
theorem _root_.solution (j : B →ₗ[𝓞 L] T) {A : Type} (v : A → T) (S : Set B)
    (hS : ∀ l, ∃ (n : ℕ) (x : B), n ≠ 0 ∧ x ∈ S ∧ j x = n • v l) (w : T)
    (hw : w ∈ Submodule.span L (Set.range v)) :
    ∃ (d : 𝓞 L) (y : B), d ≠ 0 ∧ y ∈ Submodule.span (𝓞 L) S ∧ j y = d • w := by
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    obtain ⟨n, x, hn, hx, hj⟩ := hS l
    refine ⟨n, x, by exact_mod_cast hn, Submodule.subset_span hx, ?_⟩
    rw [hj]; exact (Nat.cast_smul_eq_nsmul _ _ _).symm
  | zero => exact ⟨1, 0, one_ne_zero, zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨d, a, hd, ha, hja⟩ := hx
    obtain ⟨d', a', hd', ha', hja'⟩ := hy
    refine ⟨d * d', d' • a + d • a', mul_ne_zero hd hd',
      add_mem (Submodule.smul_mem _ _ ha) (Submodule.smul_mem _ _ ha'), ?_⟩
    rw [map_add, map_smul, map_smul, hja, hja', smul_add, smul_smul, smul_smul, mul_comm d' d]
  | smul s x _ hx =>
    obtain ⟨d, a, hd, ha, hja⟩ := hx
    obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 L) s
    have hq0 : (q : 𝓞 L) ≠ 0 := nonZeroDivisors.ne_zero hq
    have hq1 : algebraMap (𝓞 L) L q ≠ 0 := by simpa using hq0
    refine ⟨q * d, p • a, mul_ne_zero hq0 hd, Submodule.smul_mem _ _ ha, ?_⟩
    rw [map_smul, hja, ← algebraMap_smul L p (d • x), ← algebraMap_smul L (q * d) _]
    rw [← algebraMap_smul L d x, smul_smul, smul_smul, map_mul]
    congr 1
    field_simp
end GlobalTheory.CompanionTheory.Ar.RootHt.FinPhi
