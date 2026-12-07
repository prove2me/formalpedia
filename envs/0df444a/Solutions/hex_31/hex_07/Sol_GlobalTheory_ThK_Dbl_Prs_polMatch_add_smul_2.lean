-- Prove2me | solution 2 for GlobalTheory.ThK.Dbl.Prs.polMatch_add_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:25:05.566639+00:00
-- url     : https://prove2.me/submissions/cd805b9c-c311-4d81-b88b-4f6f8743198e

import Definitions.hex_c2.hex_bf.Def_Development_WeilBound_ThetaLifts_LatticeBasics_PairsStable
import Definitions.hex_3f.hex_8a.Def_Development_WeilBound_ThetaLifts_LatticeBasics_PairsD
import Definitions.hex_2a.hex_3c.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_PureEqPureA
import Definitions.hex_06.hex_a7.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_CartanConj
import Definitions.hex_d4.hex_06.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_InertDef
import Definitions.hex_d7.hex_2d.Def_Development_WeilBound_ThetaLifts_LatticeBasics_PairsL
import Theorems.hex_f8.hex_e4.Thm_GlobalTheory_ThK_Dbl_Prs_polMatch_iff
import Theorems.hex_a7.hex_44.Thm_GlobalTheory_ThK_Dbl_Prs_polMatch_big
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Prs
open scoped TensorProduct Classical
open NumberField IsDedekindDomain Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Matrix
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl.Dens
open PositivityTheory.ThKF (ArchOp PureAct)
open PositivityTheory.ThK (LocRepEx)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {a a' n d : ℕ}
  {Y : Spc F E n} {W : Spc F E d} {B : Base F E} {M : Model σ Y W} {o : Rep σ Y W} {R : RealMaps F a a'} {Rf : FinMaps F a a'}
  {p : SInf F (Fin n × Fin d) →ₗ[ℂ] R.Pi} {q : ∀ v, ((Fin n × Fin d → Fv F v) → ℂ) →ₗ[ℂ] Rf.Pi v} {T T₁ : Finset (Pl F)}
variable {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W}
namespace GlobalTheory.ThK.Dbl.Prs
theorem _root_.solution (hm : IsMatched B G X om om' R Rf) {Φ Φ' Ψ Ψ'} (h : PolMatch B G X R Rf Φ Φ')
    (h' : PolMatch B G X R Rf Ψ Ψ') (c : ℂ) : PolMatch B G X R Rf (Φ + c • Ψ) (Φ' + c • Ψ') := by
  obtain ⟨T, hT, H⟩ := polMatch_big hm h
  obtain ⟨T', -, H'⟩ := polMatch_big hm h'
  obtain ⟨ξ, h1, h2⟩ := H _ (Finset.subset_union_left (s₂ := T'))
  obtain ⟨η, h3, h4⟩ := H' _ (Finset.subset_union_right (s₁ := T))
  exact polMatch_iff.2 ⟨_, hT.trans Finset.subset_union_left, ξ + c • η, add_mem h1 (Submodule.smul_mem _ c h3),
    add_mem h2 (Submodule.smul_mem _ c h4)⟩
end GlobalTheory.ThK.Dbl.Prs
