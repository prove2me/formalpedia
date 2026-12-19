-- Prove2me | solution 1 for GlobalTheory.HeightCounting.Fin3.thetaTie_yStructureLocal_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T07:39:06.954101+00:00
-- url     : https://prove2.me/submissions/6700312a-e12d-4263-8fcc-f11440eb4ac5

import Definitions.hex_83.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistDataAgreeAcrossCoefficientsLocalized
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_0b.hex_42.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_SameGaloisLevelExists
import Definitions.hex_88.hex_42.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_RootsOfUnityRingLeWittIntegers
import Definitions.hex_fe.hex_7e.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_HeckeOpen
import Definitions.hex_6f.hex_50.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_IsRecTOfIsRec
import Definitions.hex_61.hex_cb.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_LocalMultiplicityFamily
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_fe.hex_f3.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_pt
import Theorems.hex_79.hex_62.Thm_Formalism_FourierDecayAlt_P_RecText_geo
import Theorems.hex_a5.hex_93.Thm_GlobalTheory_CxPts_ev_eq
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_32.hex_95.Thm_GlobalTheory_GalChar_IsGal_side
import Theorems.hex_c9.hex_62.Thm_GlobalTheory_KS_Exist_ev_eq
import Theorems.hex_87.hex_fc.Thm_GlobalTheory_LocDerExt_cover
import Theorems.hex_13.hex_60.Thm_GlobalTheory_MemLoc_CrisUnique_ev_eq
import Theorems.hex_54.hex_b7.Thm_GlobalTheory_PsiScalUnit_ev_eq
import Theorems.hex_1d.hex_a1.Thm_GlobalTheory_SegreCoord_ev_eq
import Theorems.hex_cb.hex_55.Thm_GlobalTheory_ShFam_FinalTheorems_geo
import Theorems.hex_3b.hex_8b.Thm_GlobalTheory_TorusConst_ev_eq
import Theorems.hex_97.hex_da.Thm_GlobalTheory_ZV_CoordEmbed_cover
import Theorems.hex_b5.hex_ec.Thm_GlobalTheory_ZV_SegreSquare_cover
import Theorems.hex_15.hex_08.Thm_ReciprocityTheory_AnForm_R_WData_cover
import Theorems.hex_21.hex_2e.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_cover
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Fin3
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR Formalism.IndefR.NX NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top
  GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.Mem.R3.Tr GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000
variable {hL : _root_.UpperTheory.Zero.LLC.RecTExists} {K : Ctx} {B : Base} {f : Fr B.toPre} {T : TwDat B} {w : ColW B f T} {P : Pre2 K w}
variable {x : St P} (L : LocAll (lay0 (Dof x)))
variable (l : _root_.GlobalTheory.HeightCounting.Up.StrictHenselianAcyclicLevel hL x)
namespace GlobalTheory.HeightCounting.Fin3
open scoped TensorProduct in
private theorem p2m_mem_ratForms {D : D7} (S : RatDat D.ntw) {i : D.ntw.Tw} (j : ℕ) (b : Bool) (L : Subfield (FractionRing (D.ntw.O i))) (x : Fm S i j b) :
    x ∈ GlobalTheory.GeoTie.ratForms S j b L ↔
      ∃ y : FreeAddMonoid (KB S i b × FmK S j), (∀ p ∈ FreeAddMonoid.toList y, (show FractionRing (D.ntw.O i) from p.1) ∈ L) ∧
        (show TensorProduct S.Ks (KB S i b) (FmK S j) from x) = AddCon.toQuotient y := by
  constructor
  · intro hx
    refine AddSubgroup.closure_induction (p := fun x _ => ∃ y : FreeAddMonoid (KB S i b × FmK S j), (∀ p ∈ FreeAddMonoid.toList y, (show FractionRing (D.ntw.O i) from p.1) ∈ L) ∧
        (show TensorProduct S.Ks (KB S i b) (FmK S j) from x) = AddCon.toQuotient y) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨a, ha, f, rfl⟩
      refine ⟨FreeAddMonoid.of (a, f), ?_, rfl⟩
      intro p hp
      have hp' : p = (a, f) := List.mem_singleton.1 hp
      subst hp'
      exact ha
    · exact ⟨0, fun p hp => absurd hp List.not_mem_nil, rfl⟩
    · rintro _ _ _ _ ⟨y, hy, hy'⟩ ⟨z, hz, hz'⟩
      refine ⟨y + z, fun p hp => (List.mem_append.1 hp).elim (hy p) (hz p), ?_⟩
      exact congrArg₂ (fun u v : TensorProduct S.Ks (KB S i b) (FmK S j) => u + v) hy' hz'
    · rintro _ _ ⟨y, hy, hy'⟩
      refine ⟨FreeAddMonoid.map (fun p : KB S i b × FmK S j => (-p.1, p.2)) y, ?_, ?_⟩
      · intro p hp
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
        exact L.neg_mem (hy q hq)
      · refine (congrArg (fun u : TensorProduct S.Ks (KB S i b) (FmK S j) => -u) hy').trans ?_
        exact DFunLike.congr_fun (FreeAddMonoid.hom_eq (f := (negAddMonoidHom : TensorProduct S.Ks (KB S i b) (FmK S j) →+ _).comp (AddCon.mk' (addConGen (TensorProduct.Eqv S.Ks (KB S i b) (FmK S j)))))
          (g := (AddCon.mk' (addConGen (TensorProduct.Eqv S.Ks (KB S i b) (FmK S j)))).comp (FreeAddMonoid.map (fun p : KB S i b × FmK S j => (-p.1, p.2))))
          (fun p => (TensorProduct.neg_tmul p.1 p.2).symm)) y
  · rintro ⟨y, hy, hy'⟩
    have key : ∀ l : List (KB S i b × FmK S j), (∀ p ∈ l, (show FractionRing (D.ntw.O i) from p.1) ∈ L) →
        (show Fm S i j b from (AddCon.toQuotient (FreeAddMonoid.ofList l) : TensorProduct S.Ks (KB S i b) (FmK S j))) ∈ GlobalTheory.GeoTie.ratForms S j b L := by
      intro l
      induction l with
      | nil => intro _; exact (GlobalTheory.GeoTie.ratForms S j b L).zero_mem
      | cons p l ih =>
        intro hl
        exact (GlobalTheory.GeoTie.ratForms S j b L).add_mem (AddSubgroup.subset_closure ⟨p.1, hl p List.mem_cons_self, p.2, rfl⟩)
          (ih fun q hq => hl q (List.mem_cons_of_mem _ hq))
    have hx : x = (show Fm S i j b from (AddCon.toQuotient y : TensorProduct S.Ks (KB S i b) (FmK S j))) := hy'
    rw [hx]
    exact key (FreeAddMonoid.toList y) hy
theorem _root_.solution : Nonempty (GlobalTheory.GeoTie.ThetaTie (_root_.GlobalTheory.HeightCounting.Fin3.yStructureLocal L l) (datL x L).geo.fw (DL x L).nth) := by
  obtain ⟨g⟩ := l.b.geo
  exact ⟨⟨fun i j b => ⟨(by set_option backward.isDefEq.lazyWhnfCore false in exact ((g.side ((i)) ((j)) b).pt :)), (by set_option backward.isDefEq.lazyWhnfCore false in exact ((g.side ((i)) ((j)) b).cover :)), (by set_option backward.isDefEq.lazyWhnfCore false in exact ((g.side ((i)) ((j)) b).ev_eq :)), (by
      intro f
      refine Iff.trans ?_ (p2m_mem_ratForms _ _ _ _ _).symm
      have h := ((g.side ((i)) ((j)) b).fmUr ((f))).trans (p2m_mem_ratForms _ _ _ _ _)
      set_option backward.isDefEq.lazyWhnfCore false in exact (h :)), (by set_option backward.isDefEq.lazyWhnfCore false in exact ((g.side ((i)) ((j)) b).hk :)), (by set_option backward.isDefEq.lazyWhnfCore false in exact ((g.side ((i)) ((j)) b).hk_none :))⟩, (by set_option backward.isDefEq.lazyWhnfCore false in exact (g.isUnramified₂ :))⟩⟩
end GlobalTheory.HeightCounting.Fin3
