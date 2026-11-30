-- Prove2me | solution 1 for GlobalTheory.ZJ.GenericWt.stab_generic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T21:53:15.510446+00:00
-- url     : https://prove2.me/submissions/386c6e03-3a90-4256-85bb-24eac4b6c382

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_c5.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfTorusBased
import Definitions.hex_63.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsScalMulEqZero
import Definitions.hex_f9.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PullPullAndSplitPull
import Definitions.hex_1b.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusCutByInvariantRatiosField
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_2b.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusStableWeightsGenericFibre
import Theorems.hex_7a.hex_40.Thm_GlobalTheory_ZJ_GenericWt_spread_open
import Theorems.hex_52.hex_8e.Thm_GlobalTheory_ZJ_GenericWt_le_comp
import Theorems.hex_1c.hex_bf.Thm_GlobalTheory_ZJ_GenericWt_inK_comp
import Theorems.hex_81.hex_88.Thm_GlobalTheory_ZJ_GenericWt_exists_universal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ GlobalTheory.ZJ.SplitPull
noncomputable section
open GlobalTheory GlobalTheory.ZJ GlobalTheory.ZJ.GenericWt
variable {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R] {G : Over (Sp R)} [GrpObj G]
  [LocallyOfFiniteType G.hom] [QuasiCompact G.hom] {C : Charts G.left} {a a' : {i // C.wt i = C.c₀}}
  (he : ⊤ ≤ eSec G ⁻¹ᵁ C.W a) {Sg : Set (Sp R)} (hD : Dense Sg)
include he hD
namespace GlobalTheory.ZJ.GenericWt
theorem _root_.solution
    (H : ∀ x ∈ Sg, ∃ (K : Type) (_ : Field K) (t : Sp K ⟶ Sp R), Set.range t = {x} ∧
      ∀ T : Over (Sp K), Stab C a a' (Over.mk (T.hom ≫ t)))
    (T : Over (Sp (FractionRing R))) : Stab C a a' (Over.mk (T.hom ≫ Out.jK R)) := by
  obtain ⟨Z, k₀, g₀, _, _, hk, hg, u⟩ := exists_universal C a a' he
  intro k g hk' hg'
  obtain ⟨φ, rfl, rfl⟩ := u _ k g hk' hg'
  rw [← MonObj.comp_mul]
  refine spread_open Z hD ((k₀ * g₀).left ⁻¹ᵁ C.W a') (fun x hx => ?_) T φ
  obtain ⟨K, _, t, ht, h⟩ := H x hx
  refine ⟨K, inferInstance, t, ht, fun T ψ => ?_⟩
  have := h T _ _ (inK_comp ψ hk) (le_comp ψ rfl hg)
  rwa [← MonObj.comp_mul] at this
end GlobalTheory.ZJ.GenericWt
