-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.MemChart.exists_charts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:57:37.851614+00:00
-- url     : https://prove2.me/submissions/ce8fc6a2-e616-4676-96c3-f2d49d7b318c

import Mathlib
import Definitions.hex_d7.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SetStab
import Definitions.hex_3d.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPDivOfUnit
import Definitions.hex_3e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsDefiniteLaws
import Definitions.hex_cd.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoordsStatement
import Definitions.hex_6d.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DecoratedLatticeDiagonalBasePointMulStatement
import Definitions.hex_d9.hex_23.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryDiagonalBasePointLevelPrimeStatement
import Definitions.hex_85.hex_85.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CouplingCosetInFramesEqIffReductionEqStatement
import Definitions.hex_d2.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColumnPointEqOfDecoAndCosetReductionStatement
import Definitions.hex_9d.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCouplingCosetWithGivenReductionStatement
import Definitions.hex_14.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAdelicPointDecoratedLatticeAllTwistsStatement
import Definitions.hex_95.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMemberStepCharts
import Theorems.hex_c0.hex_1d.Thm_GlobalTheory_Mem_Col2_MemChart_lev_iff
import Theorems.hex_4b.hex_54.Thm_GlobalTheory_Mem_Col2_MemChart_cos_iff
import Theorems.hex_60.hex_bf.Thm_GlobalTheory_Mem_Col2_MemChart_cos_of_ne
import Theorems.hex_06.hex_91.Thm_GlobalTheory_Mem_Col2_MemChart_kStd_spec
import Theorems.hex_55.hex_f6.Thm_GlobalTheory_Mem_Col2_MemChart_yStd_spec
import Theorems.hex_5a.hex_5d.Thm_GlobalTheory_Mem_Col2_MemChart_dia_of_pt
import Theorems.hex_cb.hex_85.Thm_GlobalTheory_Mem_Col2_MemChart_chart_of
import Theorems.hex_c0.hex_7d.Thm_GlobalTheory_Mem_Col2_MemChart_levU_congr
import Theorems.hex_a1.hex_3d.Thm_GlobalTheory_Mem_Col2_MemChart_chr_congr
import Theorems.hex_45.hex_69.Thm_GlobalTheory_Mem_Col2_MemChart_mem_baseLb
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_7e.hex_5a.Thm_Formalism_L2_DIV_ChainTie_chain
import Theorems.hex_8c.hex_28.Thm_Formalism_L2_DIV_FirstCols_chain
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_88.hex_c8.Thm_Formalism_SLP_P_step
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_d2.hex_29.Thm_GlobalTheory_IterationConvergence_step
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_e6.hex_b1.Thm_GlobalTheory_Mem_Col2_ColIn_twistPrimes_reference_tuple_eq_empty
import Theorems.hex_7a.hex_79.Thm_GlobalTheory_Mem_Col2_Idx_eq_top
import Theorems.hex_95.hex_ef.Thm_GlobalTheory_Mem_Col2_Idx_of_get
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_e4.hex_94.Thm_GlobalTheory_SerreTorsion_step
import Theorems.hex_6f.hex_87.Thm_GlobalTheory_ThetaConj_CjF_bar
import Theorems.hex_2e.hex_3d.Thm_GlobalTheory_ThetaConj_GalRel_bar
import Theorems.hex_c5.hex_af.Thm_GlobalTheory_ThetaConj_step
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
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
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.MemChart
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
variable {B : Base} {X : PreX B.toPre} (I : TC B X)
set_option maxHeartbeats 1000000
namespace GlobalTheory.Mem.Col2.MemChart
theorem _root_.solution : ∀ {B : Base} {X : PreX B.toPre} (I : TC B X), I.Ok → TC.Pins B X → ∀ (l : I.Laws) (Z : TC.Later B (I.cols l)), ∀ (u : B.Word) (i : ℕ) (hi : i ≤ B.R.m), ∃ (Ch : Type) (_ : Finite Ch) (chOf : (I.stp u I.mu0 i).Cl → Ch) (K : ∀ β : Ch, LevelChart (I.rec7 l Z) (B.T u) (badG (I.rec7 l Z)) i hi (fun c : {c // chOf c = β} => (I.chain l u I.mu0).stab i c.1) (fun c => latCrd (I.rec7 l Z) i hi (I.latAt u I.mu0 i c.1))), I.ReadsK l Z u I.mu0 i hi chOf K ∧ (∀ c, ((K (chOf c)).y ⟨c, rfl⟩).1 = I.yStd u i c) ∧ ((i = 0 ∨ i = B.R.m) → Nonempty (Unique Ch)) := by
  intro B X I hI hP l Z u i hi
  have hPr := l.pr
  let φ : (I.stp u I.mu0 i).Cl → (I.stp u I.mu0 i).β × (rowSG (B.primes X) I.sel (I.tup I.mu0) → Set (Sp B.fields.E (B.R.N i))) :=
    fun c => (c.1, cosetIn (rpI I u i c))
  have := ((l.ch u I.mu0).step i).fin_orb
  let chOf : (I.stp u I.mu0 i).Cl → Set.range φ := fun c => ⟨φ c, c, rfl⟩
  have key : ∀ c c', chOf c = chOf c' ↔ c.1 = c'.1 ∧ cosetIn (rpI I u i c) = cosetIn (rpI I u i c') := fun c c' =>
    Subtype.ext_iff.trans Prod.ext_iff
  have onto : Function.Surjective chOf := fun β => ⟨β.2.choose, Subtype.ext β.2.choose_spec⟩
  choose s hs using onto
  have hp : ∀ β c, chOf c = β ↔ c.1 = (s β).1 ∧ bar (rpI I u i c) = bar (rpI I u i (s β)) := fun β c => by
    rw [← cos_iff I hPr, ← key, hs]
  choose K K1 K2 K3 K4 K5 using fun β => chart_of I hI hP l Z u i hi (s β) (fun c => chOf c = β) (hp β)
  obtain ⟨k1, k2, k3⟩ := kStd_spec hPr u (B.R.N i)
  refine ⟨Set.range φ, Finite.of_surjective chOf fun β => ⟨_, hs β⟩, chOf, K, ⟨fun _ => kStd X u (B.R.N i),
    ⟨key, fun β => ⟨_, hs β⟩, fun β x => ?_, fun _ => k1, fun _ v hv _ _ => k2 v hv, fun _ => k3, fun c => ?_, fun c x q h => ?_,
      fun c x κ h1 h2 => ?_, fun c a => K5 _ _ _⟩⟩, fun c => K4 _ _, fun h => ?_⟩
  · exact (K1 β ▸ Iff.rfl : x ∈ (K β).lev.Lb ↔ x ∈ baseLb B.fields.E (B.R.N i) ((B.primes X).vT u)).trans (mem_baseLb hPr u _ x)
  · have e := K4 (chOf c) ⟨c, rfl⟩
    exact e ▸ yStd_spec I hI u i c
  · have e : ((K (chOf c)).y ⟨c, rfl⟩).1 = I.yStd u i c := K4 (chOf c) ⟨c, rfl⟩
    replace h : PtOf (I.yStd u i c * x * kStd X u (B.R.N i)) q := e ▸ h
    have e2 := (K2 (chOf c)).trans (levU_congr I ((hp _ c).1 rfl).1 ((hp _ c).1 rfl).2).symm
    refine (e2 ▸ Iff.rfl : x ∈ (K (chOf c)).lev.U ↔ x ∈ levU B.sp.cm (B.R.N i) ((B.primes X).vT u) (B.primes X).vGs
      (chG (lvG I i c.1) (bar (rpI I u i c)))).trans ?_
    refine (lev_iff (X := B.fields) B.sp.cm I.twistPrimes_reference_tuple_eq_empty (lvG I i c.1) (lvQ I i c.1) (rpI I u i c) _
      (dia_of_pt hPr u (yStd_spec I hI u i c)).1 (dia_of_pt hPr u h).1 q (dia_of_pt hPr u (yStd_spec I hI u i c)).2
      (dia_of_pt hPr u h).2).trans ?_
    exact exists_congr fun κ => and_congr Iff.rfl (and_congr Iff.rfl (cos_iff I hPr _ _).symm)
  · have e : ((K (chOf c)).y ⟨c, rfl⟩).1 = I.yStd u i c := K4 (chOf c) ⟨c, rfl⟩
    have hx : (id x.1 : GA B (B.R.N i)) ∈ levU (F := B.host.F) B.sp.cm (B.R.N i) ((B.primes X).vT u) (B.primes X).vGs
      (chG (lvG I i (s (chOf c)).1) (bar (rpI I u i (s (chOf c))))) := K2 (chOf c) ▸ x.2
    refine (congrArg Units.val (K3 (chOf c) x hx)).trans ?_
    exact chr_congr I hPr hI c _ ((hp _ c).1 rfl).1 _ ⟨x.1, hx⟩ κ h1 (e ▸ h2)
  · have hm := B.R.two_le_m
    have hb : ∃ b : (I.stp u I.mu0 i).β, ∀ b', b' = b := by
      rcases h with rfl | rfl
      · obtain ⟨b, hb⟩ := (hI.idx_ok I.mu0).zero_uniq
        exact ⟨Idx.of b (by omega), fun b' => by rw [← hb (Idx.get b' (by omega)), Idx.of_get]⟩
      · exact ⟨_, fun b' => Idx.eq_top b' le_rfl⟩
    obtain ⟨b, hb⟩ := hb
    obtain ⟨q, -⟩ := exists_ptAt (R := B.R) I.sel (I.tup I.mu0) (I.cst I.mu0) (u := u) (j := i) (DecoF.base _ _ _ _ _)
    refine ⟨⟨⟨chOf ((I.stp u I.mu0 i).cl b q)⟩, fun β => ?_⟩⟩
    rw [← hs β]
    exact (key _ _).2 ⟨hb _, cos_of_ne I (by omega) _ _⟩
end GlobalTheory.Mem.Col2.MemChart
