-- Prove2me | solution 1 for P2M_GlobalTheory_RowRealInt_exists_mul_of_cellVan__2f37120464de
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T14:22:07.639499+00:00
-- url     : https://prove2.me/submissions/662c57d1-71d2-4aaf-8f5d-84f203ff1fce

import Mathlib
import Definitions.hex_e1.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsRealFam
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_04.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatIntegrableAaVacOfConductor
import Definitions.hex_cb.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemValuationEq
import Definitions.hex_27.hex_53.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LastRowRealIteratedIntegralEqConstMulFinite
import Theorems.hex_e8.hex_b9.Thm_GlobalTheory_RowRealInt_exists_mul_of_cellVan
import Theorems.hex_6a.hex_a3.Thm_GlobalTheory_RowRealInt_sum_eq_mul_mul
import Theorems.hex_d7.hex_3a.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_prod
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_0b.hex_e4.Thm_Formalism_FourierDecayAlt_P_DiscFubiniVolume_hp1
import Theorems.hex_89.hex_4b.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_prod
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_9a.hex_ff.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_prod
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
import Theorems.hex_09.hex_86.Thm_GlobalTheory_Doubling_HasIwasawa_fin
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_42.hex_8c.Thm_GlobalTheory_ThetaAlgebraic_Gen_prod
import Theorems.hex_a0.hex_33.Thm_GlobalTheory_ThetaConj_ProdLin_Rel_prod
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.RowUnf GlobalTheory.RowChain GlobalTheory.SeeSaw GlobalTheory.RowVal GlobalTheory.RowReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RowRealInt
namespace GlobalTheory.RowRealInt
theorem _root_.solution (hV : CellVan) {ι : Type} [DecidableEq ι] {H : ι → Type} [∀ i, Group (H i)]
    [∀ i, TopologicalSpace (H i)] [∀ i, IsTopologicalGroup (H i)]
    [∀ i, SecondCountableTopology (H i)] [∀ i, LocallyCompactSpace (H i)] [∀ i, T2Space (H i)] [∀ i, MeasurableSpace (H i)]
    [∀ i, BorelSpace (H i)] (A B R K : ∀ i, Subgroup (H i)) (l : List ι) (hl : l.Nodup)
    (hS : ∀ i ∈ l, Split (A i) (B i) (R i) (K i))
    (ρ : ∀ i, Measure (R i)) (μ : ∀ i, Measure (H i)) (ρ' : ∀ i, Measure ((R i).subgroupOf (B i))) (μ' : ∀ i, Measure (B i))
    (hH : ∀ i ∈ l, (ρ i).IsHaarMeasure ∧ (μ i).IsHaarMeasure ∧ (ρ' i).IsHaarMeasure ∧ (μ' i).IsHaarMeasure)
    {T N V : Type*} {X : T → Type} {Ta Pd Y : T → Type*} (F : ∀ t, N → Ta t → Prop) (Is : T → V → Prop)
    (Ok : ∀ t, N → X t → V → Prop) (Ok' : ∀ t, N → X t → Pd t → Prop) (S : ∀ t, N → Set (X t)) (fin : ∀ t a, (S t a).Finite)
    (b : ∀ t, X t → ∀ i, H i) (w : ∀ t, X t → ℂ) (q : ∀ t, N → Ta t → ∀ M, Is t M → Y t → (∀ i, H i) → ℂ)
    (L : ∀ t, N → Ta t → V → Y t → ℂ) (g : ∀ t, N → X t → V → Pd t → Y t → ℂ) (u : T → ℂ)
    (h1 : ∀ t β, (∀ i, i ∉ l → b t β i = 1) ∧ ∃ hb : ∀ i, b t β i ∈ B i,
        w t β = (l.map fun i => cellWt (ρ' i) (μ' i) ((K i).subgroupOf (B i)) ⟨b t β i, hb i⟩).prod)
    (h2 : ∀ t β β', InCells A R K l (b t β) (b t β') → β = β')
    (h3 : ∀ t a τ, F t a τ → ∀ M hM y, BiInv R K l (q t a τ M hM y))
    (h4 : ∀ t a τ, F t a τ → ∀ M hM y h, (∀ i, i ∉ l → h i = 1) → q t a τ M hM y h ≠ 0 →
      ∃ β ∈ S t a, InCells A R K l (b t β) h)
    (h5 : ∀ t a τ, F t a τ → ∀ M hM y, NIter ρ μ (q t a τ M hM y) l 1 (L t a τ M y))
    (h6 : ∀ p : ∀ i, H i, (∀ i, p i ∈ A i) → (∀ i, i ∉ l → p i = 1) →
      ∃ e : ℂ, ∀ t a τ, F t a τ → ∀ M hM, ∀ β ∈ S t a, ∀ M' τ', Ok t a β M' → Ok' t a β τ' → ∀ y,
        w t β * q t a τ M hM y (p * b t β) = e * (u t * g t a β M' τ' y)) :
    ∃ c : ℂ, ∀ t a τ, F t a τ → ∀ M, Is t M → ∀ (Mβ : X t → V) (τβ : X t → Pd t),
      (∀ β ∈ S t a, Ok t a β (Mβ β) ∧ Ok' t a β (τβ β)) → ∀ y,
        L t a τ M y = c * (u t * ∑ β ∈ (fin t a).toFinset, g t a β (Mβ β) (τβ β) y) := by
  obtain ⟨c, hc⟩ := exists_mul_of_cellVan hV A B R K l hl hS ρ μ ρ' μ' hH
    (I := {x : (t : T) × (a : N) × (τ : Ta t) × (M : V) × (Mβ : X t → V) × (τβ : X t → Pd t) × Y t //
        F x.1 x.2.1 x.2.2.1 ∧ Is x.1 x.2.2.2.1 ∧
          ∀ β ∈ S x.1 x.2.1, Ok x.1 x.2.1 β (x.2.2.2.2.1 β) ∧ Ok' x.1 x.2.1 β (x.2.2.2.2.2.1 β)})
    (fun n => X n.1.1) (fun n => (fin n.1.1 n.1.2.1).toFinset) (fun n => b n.1.1) (fun n => w n.1.1)
    (fun n => q n.1.1 n.1.2.1 n.1.2.2.1 n.1.2.2.2.1 n.2.2.1 n.1.2.2.2.2.2.2)
    (fun n => L n.1.1 n.1.2.1 n.1.2.2.1 n.1.2.2.2.1 n.1.2.2.2.2.2.2)
    (fun n => u n.1.1 * ∑ β ∈ (fin n.1.1 n.1.2.1).toFinset,
      g n.1.1 n.1.2.1 β (n.1.2.2.2.2.1 β) (n.1.2.2.2.2.2.1 β) n.1.2.2.2.2.2.2)
    (fun n β _ => h1 _ β) (fun n β _ β' _ => h2 _ β β') (fun n => h3 _ _ _ n.2.1 _ _ _)
    (fun n h hh hq => by
      obtain ⟨β, hβ, hin⟩ := h4 _ _ _ n.2.1 _ n.2.2.1 _ h hh hq
      exact ⟨β, (fin _ _).mem_toFinset.mpr hβ, hin⟩)
    (fun n => h5 _ _ _ n.2.1 _ _ _)
    (fun p hp hp1 => by
      obtain ⟨e, he⟩ := h6 p hp hp1
      refine ⟨e, fun n => ?_⟩
      exact sum_eq_mul_mul (fin _ _) (fun β => w n.1.1 β * q n.1.1 n.1.2.1 n.1.2.2.1 n.1.2.2.2.1 n.2.2.1
          n.1.2.2.2.2.2.2 (p * b n.1.1 β))
        (fun β => g n.1.1 n.1.2.1 β (n.1.2.2.2.2.1 β) (n.1.2.2.2.2.2.1 β) n.1.2.2.2.2.2.2) e (u n.1.1)
        fun β hβ => he _ _ _ n.2.1 _ n.2.2.1 β hβ _ _ (n.2.2.2 β hβ).1 (n.2.2.2 β hβ).2 _)
  exact ⟨c, fun t a τ hF M hM Mβ τβ hok y => hc ⟨⟨t, a, τ, M, Mβ, τβ, y⟩, hF, hM, hok⟩⟩
end GlobalTheory.RowRealInt
