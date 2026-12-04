-- Prove2me | solution 1 for GlobalTheory.AdTh.SplitClass.exists_rat_sub_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:42:03.419993+00:00
-- url     : https://prove2.me/submissions/98974ea2-2d95-454b-a944-e35304e857c9

import Mathlib
import Definitions.hex_56.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PerCEmb
import Definitions.hex_b0.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MarkAd
import Definitions.hex_d5.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CplxOfFrame
import Definitions.hex_01.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinTensAlgebraMap
import Definitions.hex_92.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjAGphiEqSum
import Definitions.hex_6c.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaReadingLinearInjectiveAtOrthonormalFrame
import Definitions.hex_d3.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HxTranslateExponent
import Definitions.hex_bb.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenMapTranspose
import Definitions.hex_c4.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_OmVacuumEqSplitFacSmulSum
import Definitions.hex_12.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumSplitPlaceReadsThetaClassically
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_42.hex_cf.Thm_GlobalTheory_IntDense_mem_of_isClosed
import Theorems.hex_78.hex_e5.Thm_GlobalTheory_LatVac_finTens_add
import Theorems.hex_22.hex_26.Thm_GlobalTheory_LatVac_finTens_add_left
import Theorems.hex_03.hex_e4.Thm_GlobalTheory_LatVac_finTens_mem_latO
import Theorems.hex_0d.hex_ea.Thm_GlobalTheory_LatVac_finTens_neg
import Theorems.hex_f5.hex_1a.Thm_GlobalTheory_LatVac_finTens_zero
import Theorems.hex_61.hex_aa.Thm_GlobalTheory_LatVac_finTens_zero_left
import Theorems.hex_ae.hex_53.Thm_GlobalTheory_LatVac_infPart_pair
import Theorems.hex_2e.hex_8f.Thm_GlobalTheory_LatVac_latO_induction
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_11.hex_c9.Thm_GlobalTheory_VacSign_continuous_finTens
import Theorems.hex_3a.hex_77.Thm_GlobalTheory_VacSign_finTens_algebraMap
import Theorems.hex_1b.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_add_mem
import Theorems.hex_68.hex_eb.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_zero_mem
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex MeasureTheory IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open scoped TensorProduct Classical ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.AdTh GlobalTheory.AdTh.SplitClass
open GlobalTheory.SplitScalar
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
namespace GlobalTheory.AdTh.SplitClass
theorem _root_.solution {LS : Set (Fin S.rank → D.host.E)} {LT : Set (Fin T.rank → D.host.E)}
    {Λ : AddSubgroup (WO S T)}
    (hΛ : ∃ U : Set (WO S T), IsOpen U ∧ ∀ u : WO S T, u.map (infPart D) = 0 → (u ∈ Λ ↔ u ∈ U))
    {u : WO S T} (hu : u ∈ latO S T LS LT fun _ => True) :
    ∃ γ, (LatVac.finTens 1 γ : WO S T) ∈ (latO S T LS LT fun _ => True) ∧ u - LatVac.finTens 1 γ ∈ Λ := by
  obtain ⟨U, hU, hUΛ⟩ := hΛ
  have hfin : ∀ (α : Af D.host.F) (M : Matrix (Fin T.rank) (Fin S.rank) D.host.E),
      (LatVac.finTens α M : WO S T).map (infPart D) = 0 := fun α M =>
    Matrix.ext fun i j => LatVac.infPart_pair _ _
  refine LatVac.latO_induction (p := fun u => ∃ γ,
    (LatVac.finTens 1 γ : WO S T) ∈ (latO S T LS LT fun _ => True) ∧ u - LatVac.finTens 1 γ ∈ Λ) ?_ ?_ ?_ ?_ hu
  · intro α hα M hM
    let φ : Af D.host.F →+ WO S T := AddMonoidHom.mk' (fun β => LatVac.finTens β M)
      fun a b => LatVac.finTens_add_left a b M
    let C : AddSubgroup (Af D.host.F) :=
      { carrier := {β | ∃ γ, (LatVac.finTens 1 γ : WO S T) ∈ (latO S T LS LT fun _ => True) ∧
          φ β - LatVac.finTens 1 γ ∈ Λ}
        zero_mem' := ⟨0, by rw [LatVac.finTens_zero]; exact zero_mem _,
          by rw [LatVac.finTens_zero, map_zero, sub_self]; exact zero_mem _⟩
        add_mem' := by
          rintro a b ⟨γ, h1, h2⟩ ⟨γ', h1', h2'⟩
          refine ⟨γ + γ', by rw [LatVac.finTens_add]; exact add_mem h1 h1', ?_⟩
          rw [LatVac.finTens_add, map_add, add_sub_add_comm]
          exact add_mem h2 h2'
        neg_mem' := by
          rintro a ⟨γ, h1, h2⟩
          refine ⟨-γ, by rw [LatVac.finTens_neg]; exact neg_mem h1, ?_⟩
          rw [LatVac.finTens_neg, map_neg, neg_sub_neg, ← neg_sub]
          exact neg_mem h2 }
    have hc := VacSign.continuous_finTens (D := D) M
    have hop : IsOpen (C : Set (Af D.host.F)) := by
      refine C.isOpen_of_mem_nhds (g := 0) (Filter.mem_of_superset
        ((hU.preimage hc).mem_nhds ?_) fun β hβ => ⟨0, ?_, ?_⟩)
      · refine (hUΛ _ (hfin _ _)).1 ?_
        rw [LatVac.finTens_zero_left]
        exact zero_mem _
      · rw [LatVac.finTens_zero]; exact zero_mem _
      · rw [LatVac.finTens_zero, sub_zero]
        exact (hUΛ _ (hfin _ _)).2 hβ
    refine IntDense.mem_of_isClosed D.host.F (C := (C : Set (Af D.host.F))) (C.isClosed_of_isOpen hop)
      (fun a => ?_) α hα
    have hm : LatVac.finTens (algebraMap D.host.F (Af D.host.F) (a : D.host.F)) M ∈
        latO S T LS LT fun _ => True :=
      LatVac.finTens_mem_latO (fun v => by
        rw [AlgHom.commutes]; exact v.coe_algebraMap_mem (𝓞 D.host.F) D.host.F a) hM
    rw [VacSign.finTens_algebraMap] at hm
    refine ⟨_, hm, ?_⟩
    rw [← VacSign.finTens_algebraMap]
    change LatVac.finTens _ M - LatVac.finTens _ M ∈ Λ
    rw [sub_self]
    exact zero_mem _
  · exact ⟨0, by rw [LatVac.finTens_zero]; exact zero_mem _,
      by rw [LatVac.finTens_zero, sub_self]; exact zero_mem _⟩
  · rintro a b ⟨γ, h1, h2⟩ ⟨γ', h1', h2'⟩
    refine ⟨γ + γ', by rw [LatVac.finTens_add]; exact add_mem h1 h1', ?_⟩
    rw [LatVac.finTens_add, add_sub_add_comm]
    exact add_mem h2 h2'
  · rintro a ⟨γ, h1, h2⟩
    refine ⟨-γ, by rw [LatVac.finTens_neg]; exact neg_mem h1, ?_⟩
    rw [LatVac.finTens_neg, neg_sub_neg, ← neg_sub]
    exact neg_mem h2
end GlobalTheory.AdTh.SplitClass
