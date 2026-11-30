-- Prove2me | solution 1 for GlobalTheory.existsUnique_level_expansion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:31:21.806622+00:00
-- url     : https://prove2.me/submissions/28bcc518-65ce-4f71-a3de-e396a27a044f

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_10.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_WCompat
import Definitions.hex_05.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_InvariantFunctionsDescend
import Definitions.hex_65.hex_20.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsDescentOfIsReduced
import Definitions.hex_7a.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorusStableAffineOpenFunctionsWeightGraded
import Definitions.hex_0c.hex_48.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValTorusPointAndTranslate
import Definitions.hex_41.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SvalEqZeroOfSumMulCoord
import Definitions.hex_a2.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_StalkMapInjectiveOfFlat
import Definitions.hex_e2.hex_72.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueThickTorusLevelWeightExpansion
import Theorems.hex_ea.hex_05.Thm_GlobalTheory_LevelExpansion_exists_weights
import Theorems.hex_bb.hex_41.Thm_GlobalTheory_LevelExpansion_exists_coeff
import Theorems.hex_3d.hex_34.Thm_GlobalTheory_LevelExpansion_coeff_unique
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
noncomputable section
open GlobalTheory
open LevelExpansion
namespace GlobalTheory
theorem _root_.solution : (∀ (R : Type) [CommRing R] [IsDomain R] (I : Ideal R) (D : DegPre R) (e : ℕ) (G : Over (Spec (CommRingCat.of R))) [GrpObj G] [IsCommMonObj G] (g : GtCoord I D e G) (k : ℕ) (σ : LB.Sec (LB.LinComb D.P.L (K := Fin 1) (fun _ => g.pG.left) (fun _ => (k : ℤ)))), ∃! f : ∀ α : D.X, LB.Sec (LB.LinComb D.P.L (fun i => (D.prBe I e).left ≫ D.famφB α i) (DegPre.famε k)), ∃ s : Finset D.X, (∀ α ∉ s, ∀ j, (f α).f j = 0) ∧ ∀ (z : (thickObj R I e G).left) (J), Good D.P.L z J → sval σ (𝟙 (thickObj R I e G).left) z J = ∑ α ∈ s, sval (f α) g.q.left z J * (val (g.t α) (𝟙 (thickObj R I e G).left) z J).val) := by
  intro R _ _ I D e G _ _ g k σ
  classical
  have := g.q_hom
  have := g.i_hom
  have := g.q_affine
  have : IsProper (thickObj R I e D.P.A).hom := by
    have := D.P.isAb.proper; show IsProper (pullback.snd _ _); infer_instance
  have : CompactSpace (thickObj R I e D.P.A).left :=
    QuasiCompact.compactSpace_of_compactSpace (thickObj R I e D.P.A).hom
  obtain ⟨s, τ, -, h₁, h₂⟩ := exists_weights (q := g.q) (i := g.i) (φ := fun _ : Fin 1 => (D.prBe I e).left) (ε := fun _ => (k : ℤ))
    g.isKernel D.P.isLB σ
  choose d hd using fun α => exists_coeff g k α (τ α) (h₁ α)
  refine existsUnique_of_exists_of_unique ⟨fun α => if α ∈ s then d α else DVR.SecOps.secZero, s,
    fun α hα j => by beta_reduce; rw [if_neg hα]; rfl, fun z J hJ => ?_⟩ ?_
  · refine (h₂ _ (𝟙 _) z J hJ).trans (Finset.sum_congr rfl fun α hα => ?_)
    beta_reduce
    rw [if_pos hα]
    exact hd α z J hJ
  · rintro f f' ⟨s₁, a₁, b₁⟩ ⟨s₂, a₂, b₂⟩
    exact coeff_unique g k f f' s₁ s₂ a₁ a₂ fun z J hJ => (b₁ z J hJ).symm.trans (b₂ z J hJ)
end GlobalTheory
