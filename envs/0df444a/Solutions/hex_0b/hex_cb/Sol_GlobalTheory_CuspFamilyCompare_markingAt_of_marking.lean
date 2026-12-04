-- Prove2me | solution 1 for GlobalTheory.CuspFamilyCompare.markingAt_of_marking
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T04:05:13.429203+00:00
-- url     : https://prove2.me/submissions/16ec722d-6cc6-4be6-830c-25ff3e93f972

import Mathlib
import Definitions.hex_ff.hex_84.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_PairingSsNu
import Definitions.hex_70.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_MonomialNorms
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_99.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolomorphicHomDetermined
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_41.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DualNumberRingHomExt
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_af.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LiePush
import Definitions.hex_3b.hex_b9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasisBaseChange
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_7e.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_CmHostUnitAddConjEqOne
import Definitions.hex_34.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SplitTorusToAbelianVarietyConst
import Definitions.hex_0d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsSmulPtSmulPt
import Definitions.hex_da.hex_78.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_GenericExistsUniqueOActOfIsGrpPullback
import Definitions.hex_ef.hex_90.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsLocalRingDual
import Definitions.hex_1f.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcDatumArcLieBasis
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_ab.hex_de.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_InputExistsOfMemberExists
import Theorems.hex_94.hex_c5.Thm_GlobalTheory_CuspFamilyCompare_congr_of_exp
import Theorems.hex_5b.hex_da.Thm_GlobalTheory_CuspFamilyCompare_exists_isMarkingAt
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_83.hex_3e.Thm_Formalism_MainNotions_G_IsCs_three_le
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1
import Theorems.hex_5a.hex_59.Thm_ReciprocityTheory_PGsh_b4


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.L2.Pj Formalism.L2.Pj.QAt Formalism.L2.Pj.abelian₂ Formalism.L2.LamCM Formalism.MainNotions Formalism.BasicNotions
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke
open GlobalTheory GlobalTheory.CuspFamilyCompare
namespace GlobalTheory.CuspFamilyCompare
theorem _root_.solution : ∀ (D : D7) (T : Core D) (j : ℕ) (σ : T.Q.c.F →+* ℂ) (k : (T.U j σ).Comp) (x : ((T.U j σ).X k).dom) (g : ℕ) (e : Fin g ≃ Σ τ : D.host.E →+* ℂ, Fin ((T.Q.Dw j).mult τ)) (t : (T.Q.Dw j).La →ₗ[𝓞 D.host.E] ((T.U j σ).X k).Λ), IsUnf (T.U j σ) → GlobalTheory.IndefiniteRowSideFullHecke.MonomialNorms.IsMarking k x e t → ∃ (g' : ℕ) (e' : Fin g' ≃ Σ τ : D.host.E →+* ℂ, Fin ((T.Q.Dw j).mult τ)) (t' : (T.Q.Dw j).La → ((T.U j σ).X k).Λ), GlobalTheory.IndefiniteRowSideFullHecke.SemisimplePairingSeparation.IsMarkingAt (T.U j σ) k x e' t' ∧ (∀ v, ∃ w : ((T.U j σ).X k).Λ, t' v = t v + T.Q.l.A • w) ∧ ∀ v ∈ T.Q.l.Mb.map (T.Q.H.bar : 𝓞 D.host.E →+* 𝓞 D.host.E) • (⊤ : Submodule (𝓞 D.host.E) (T.Q.Dw j).La), ∃ w : ((T.U j σ).X k).Λ, t' v = t v + T.Q.l.M • w := by
  intro D T j σ k x g e t hU hm
  obtain ⟨ex, a1, a2, a3, -, a5, a6⟩ := hm
  obtain ⟨g', e', t', hm'⟩ := exists_isMarkingAt hU k x
  refine ⟨g', e', t', hm', ?_⟩
  obtain ⟨F, i, φ, Pm, -, hP, hper, hu, hd, ht⟩ := hm'
  let π : Fin g' ≃ Fin g := e'.trans e.symm
  let ρ : (Fin g' → ℂ) →L[ℂ] (Fin g → ℂ) := ContinuousLinearMap.pi fun m => ContinuousLinearMap.proj (π.symm m)
  have hρ : ∀ z m, ρ z m = z (π.symm m) := fun _ _ => rfl
  have hv : ∀ a, MonomialNorms.perVec (σ := σ) _ e x.1 (φ a : Fin D.R.r → D.host.E) = ρ (Pm a) := fun a => funext fun m => by
    rw [hρ, hP]
    show perFr _ _ _ (relab _ σ (e m).1) (e m).2 =
      perFr _ _ _ (relab _ σ (e' (e'.symm (e m))).1) (e' (e'.symm (e m))).2
    rw [Equiv.apply_symm_apply]
  have b3 : ∀ m, IsDerivAt0 (fun z => (ex z).left) (ρ (Pi.single m 1)) (((T.U j σ).un k x).u (e' m).1 (e' m).2) := fun m => by
    have : ρ (Pi.single m 1) = Pi.single (e.symm ⟨(e' m).1, (e' m).2⟩) 1 := funext fun m' => by
      rw [hρ, Pi.single_apply, Pi.single_apply]
      exact if_congr (π.symm_apply_eq) rfl rfl
    rw [this]
    exact a3 _ _
  have b4 : ∀ m, IsDerivAt0 (fun z => (F.ex i Pm z).left) (Pi.single m 1)
      (((T.U j σ).un k x).u (e' m).1 (e' m).2) := fun m => by
    have := hd (e' m).1 (e' m).2
    rwa [Sigma.eta, Equiv.symm_apply_apply] at this
  have key := congr_of_exp F i hper ρ hu ex _ a1 a2 b3 b4
  have fin : ∀ (n : ℕ) v w, F.t i v = φ.symm (t v) + n • w → φ (F.t i v) = t v + n • φ w :=
    fun n v w h => by rw [h, map_add, map_nsmul, LinearEquiv.apply_symm_apply]
  have hv' : ∀ v, MonomialNorms.perVec (σ := σ) _ e x.1 (t v : Fin D.R.r → D.host.E) = ρ (Pm (φ.symm (t v))) := fun v => by
    rw [← hv, LinearEquiv.apply_symm_apply]
  refine ⟨fun v => ?_, fun v hm => ?_⟩
  · obtain ⟨w, hw⟩ := key _ T.Q.l.A_pos.ne' _ _ _ ((a5 v).trans (by rw [hv'])) (F.ex_etaA _ _ hper v)
    exact ⟨_, (ht v).trans (fin _ _ _ hw)⟩
  · obtain ⟨w, hw⟩ := key _ (by have := T.Q.l.three_le; omega) _ _ _ ((a6 v hm).trans (by rw [hv']))
      (F.ex_eta _ _ hper v hm)
    exact ⟨_, (ht v).trans (fin _ _ _ hw)⟩
end GlobalTheory.CuspFamilyCompare
