-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.CocCls.d_yc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T18:30:10.872222+00:00
-- url     : https://prove2.me/submissions/b8ecfffa-2dd1-4c43-9d15-e7a56050cc49

import Mathlib
import Definitions.hex_d5.hex_1f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_IsFirstChernClassOfLineBundle
import Definitions.hex_3f.hex_92.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_DatPull
import Definitions.hex_34.hex_12.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_Precomp
import Definitions.hex_32.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_GrSplit
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_36.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DividedPowerLogMultiplicativeStatement
import Definitions.hex_8a.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrystallineCocycleClosed
import Theorems.hex_a2.hex_6b.Thm_GlobalTheory_CompanionTheory_CocCls_divided_power_log_three_term_relation
import Theorems.hex_0f.hex_56.Thm_GlobalTheory_CompanionTheory_CocCls_sub_one_mem
import Theorems.hex_0c.hex_c7.Thm_GlobalTheory_CompanionTheory_CocCls_red_um
import Theorems.hex_50.hex_f2.Thm_GlobalTheory_CompanionTheory_CocCls_red_Rf
import Theorems.hex_a3.hex_ab.Thm_GlobalTheory_CompanionTheory_CocCls_map_id_of
import Theorems.hex_de.hex_f5.Thm_GlobalTheory_CompanionTheory_CocCls_dlog_arrow
import Theorems.hex_d8.hex_06.Thm_GlobalTheory_CompanionTheory_CocCls_alt3
import Theorems.hex_7a.hex_49.Thm_GlobalTheory_CompanionTheory_CocCls_red_Ef
import Theorems.hex_14.hex_00.Thm_GlobalTheory_CompanionTheory_CocCls_rel_ind
import Theorems.hex_8d.hex_57.Thm_GlobalTheory_CompanionTheory_TensOne_hv
import Theorems.hex_38.hex_9e.Thm_GlobalTheory_CompanionTheory_UntiltRegular_key
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9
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
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb GroundTheory.PAdicHodge
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CocCls
open CrystallineSemistableComparison.B
variable {O : Type} [CommRing O] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of O)} {b : Base} {ht : b.t = 1}
  {κ : O →+* b.R ⧸ b.I} {C : Type 1} [Category.{0} C] {G : C ⥤ Thick ((schFn q).cr b ht κ)} {D : E.LineData X}
variable (Λ Λ' : CLift G D) (v : ∀ T : C, ((G.obj T).B)ˣ)
variable {Λ Λ' v}
variable (Λ Λ' v)
variable {Λ Λ' v}
namespace GlobalTheory.CompanionTheory.CocCls
theorem _root_.solution (hv : ∀ T, red T G (v T) = uq D (Λ.p T) (Λ'.p T) ((Λ.hp T).trans (Λ'.hp T).symm))
    {R : Type} [CommRing R] (c : R →+* b.R) (N : ℕ)
    (hN : ∀ T k, N ≤ k → ∀ x ∈ (G.obj T).J, (k.factorial : (G.obj T).B) * (G.obj T).δ.dpow (k + 1) x = 0) :
    CH.d _ 1 (yc Λ Λ' v c N) = Λ.coc c N - Λ'.coc c N := by
  funext s
  change ∑ i : Fin 3, (-1 : ℤ) ^ (i : ℕ) • ((G ⋙ B.OM _ c).map (GlobalTheory.CatH.toLast i s)).hom (yc Λ Λ' v c N (GlobalTheory.CatH.face i s)) =
    Λ.coc c N s - Λ'.coc c N s
  rw [Fin.sum_univ_three]
  have h0 : GlobalTheory.CatH.toLast (0 : Fin 3) s = 𝟙 _ := s.map_id _
  have h1 : GlobalTheory.CatH.toLast (1 : Fin 3) s = 𝟙 _ := s.map_id _
  let f := s.map' 0 1
  let g := s.map' 1 2
  have hfg : s.map' 0 2 = f ≫ g := s.map'_comp 0 1 2
  have r1 : Ef Λ Λ' v ((GlobalTheory.CatH.face 1 s).map' 0 1) = Ef Λ Λ' v (f ≫ g) := by rw [← hfg]; rfl
  have mr := red_Rf Λ f g
  have mr' := red_Rf Λ' f g
  have me0 := red_Ef hv g
  have me1 := red_Ef hv (f ≫ g)
  have me2 : red _ G (um g G (Ef Λ Λ' v f)) = 1 := by rw [red_um, red_Ef hv, map_one]
  have key := divided_power_log_three_term_relation (G.obj (s.obj (Fin.last 2))).δ N (hN _) (sub_one_mem me0) (sub_one_mem me2) (sub_one_mem mr')
    (sub_one_mem me1) (sub_one_mem mr) (congrArg Units.val (rel_ind f g))
  have v0 : ((G ⋙ B.OM _ c).map (GlobalTheory.CatH.toLast 0 s)).hom (yc Λ Λ' v c N (GlobalTheory.CatH.face 0 s)) =
      dlog (G.obj (s.obj (Fin.last 2))).δ N (Ef Λ Λ' v g).val := map_id_of _ _ h0 _
  have v1 : ((G ⋙ B.OM _ c).map (GlobalTheory.CatH.toLast 1 s)).hom (yc Λ Λ' v c N (GlobalTheory.CatH.face 1 s)) =
      dlog (G.obj (s.obj (Fin.last 2))).δ N (Ef Λ Λ' v (f ≫ g)).val :=
    (map_id_of _ _ h1 _).trans (congrArg (fun u : ((G.obj (s.obj (Fin.last 2))).B)ˣ => dlog (G.obj (s.obj (Fin.last 2))).δ N u.val) r1)
  have v2 : ((G ⋙ B.OM _ c).map (GlobalTheory.CatH.toLast 2 s)).hom (yc Λ Λ' v c N (GlobalTheory.CatH.face 2 s)) =
      dlog (G.obj (s.obj (Fin.last 2))).δ N (um g G (Ef Λ Λ' v f)).val :=
    dlog_arrow g N (red_Ef hv f)
  have c1 : Λ.coc c N s = dlog (G.obj (s.obj (Fin.last 2))).δ N (Rf Λ f g (f ≫ g)).val := by
    change dlog _ N (Rf Λ f g (s.map' 0 2)).val = _
    rw [hfg]
  have c2 : Λ'.coc c N s = dlog (G.obj (s.obj (Fin.last 2))).δ N (Rf Λ' f g (f ≫ g)).val := by
    change dlog _ N (Rf Λ' f g (s.map' 0 2)).val = _
    rw [hfg]
  refine alt3 ?_
  rw [c2, v0, v2, v1, c1]
  exact key
end GlobalTheory.CompanionTheory.CocCls
