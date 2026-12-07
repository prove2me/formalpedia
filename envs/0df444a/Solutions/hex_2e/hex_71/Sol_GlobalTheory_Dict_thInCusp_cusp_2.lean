-- Prove2me | solution 2 for GlobalTheory.Dict.thInCusp_cusp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T21:32:03.523648+00:00
-- url     : https://prove2.me/submissions/e6752401-baa7-4c34-8186-6185bebd48b7

import Mathlib
import Definitions.hex_6f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsExpansionOfRowHighest
import Definitions.hex_6e.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsLetterRowWeightDictionary
import Definitions.hex_18.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ReadingEqThP
import Definitions.hex_8d.hex_46.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_UniformisationComponentLatticesMarkings
import Definitions.hex_a4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaRuleMemSec
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_73.hex_b3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnChartAsm
import Definitions.hex_7c.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThInCuspCusp
import Theorems.hex_87.hex_ed.Thm_Formalism_L2_PjFree_holCusp_mem_holSub
import Theorems.hex_e3.hex_5f.Thm_Formalism_L2_PjFree_mem_cusp
import Theorems.hex_87.hex_68.Thm_Formalism_L2_Pj_holCusp_mem_holSub
import Theorems.hex_aa.hex_20.Thm_Formalism_L2_Pj_mem_cusp
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_51.hex_a5.Thm_GlobalTheory_Dict_CuspAny_mem_SS_of_eq_thP
import Theorems.hex_3d.hex_35.Thm_GlobalTheory_Dict_CuspClass_mem_SS_of_eq_thP
import Theorems.hex_ec.hex_79.Thm_GlobalTheory_Dict_ThRead_reading_eq_thP
import Theorems.hex_54.hex_b1.Thm_GlobalTheory_Dict_exists_dic
import Theorems.hex_c7.hex_e9.Thm_GlobalTheory_Dict_nonempty_uw
import Theorems.hex_a7.hex_c4.Thm_GlobalTheory_Dict_uw_lattice
import Theorems.hex_04.hex_2b.Thm_GlobalTheory_abelianSchemeLaws_all
import Theorems.hex_94.hex_79.Thm_GlobalTheory_thetaRule_mem_sec
import Theorems.hex_5a.hex_0e.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimA_sympl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.Dict
namespace GlobalTheory.Dict
theorem _root_.solution : Formalism.MainNotions.ModuliIntegralCharts.H1.ChartIndepSt2 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Geo.Tor.Level H) (Xo : Moduli Dw l) (c : Coeff l) (r : ℕ) (U : ∀ σ : c.F →+* ℂ, Formalism.L2.PjFree.Unf Xo c σ r), 1 ≤ r → (∀ σ, Formalism.L2.PjFree.GoodEmb c σ → Formalism.L2.PjFree.IsUnf (U σ)) → ∀ [StarRing (𝓞 E)] (nab : NabV Xo c), IsNab Xo c nab → ThInCusp Xo c nab (Formalism.L2.PjFree.cusp Xo c U) := by
  intro hC E _ _ _ H Dw l Xo c r U hr hU _ nab hnab
  unfold Formalism.L2.Pj.ThInCusp
  intro a n hDom hLast f hf
  have hsec : f ∈ Formalism.L2.Pj.sec Xo c a n :=
    GlobalTheory.thetaRule_mem_sec GlobalTheory.abelianSchemeLaws_all.1 hC E H Dw l Xo c nab hnab a n f hf
  obtain ⟨xs, P, hP, hfP⟩ := hf
  rw [Formalism.L2.PjFree.mem_cusp]
  refine ⟨hsec, fun σ hσ => ?_⟩
  have hUσ := hU σ hσ
  obtain ⟨W⟩ := GlobalTheory.Dict.nonempty_uw hUσ
  have hU' := hUσ
  unfold Formalism.L2.PjFree.IsUnf at hU'
  obtain ⟨hrpq, hcomp, -, -, hsecU, -⟩ := hU'
  apply Formalism.L2.PjFree.holCusp_mem_holSub
  intro k
  obtain ⟨hp0, hΨ⟩ := hcomp k
  have hself := (GlobalTheory.Dict.uw_lattice E H Dw l Xo c σ r (U σ) hσ hUσ hr W k).2.1
  obtain ⟨Dc, hDce, hrow⟩ := GlobalTheory.Dict.exists_dic E H Dw l c σ r W.g n ((U σ).X k) a W.e hσ hrpq hp0 hΨ hself hDom
  obtain ⟨-, φ, hφ, hread⟩ := GlobalTheory.Dict.ThRead.reading_eq_thP hC E H Dw l Xo c σ r (U σ) hσ hUσ hr nab hnab n W k a hDom Dc hDce xs P hP f hfP
  have hHH : P ∈ HHa Dw.mult n c.F ComplexEmbedding.conjugate (Formalism.L2.Pj.InPsi H) (fun τ i => a (τ, i)) := by
    unfold Formalism.L2.Pj.harmA HaO at hP
    exact hP.1
  have hev : Even n := by
    unfold Dom at hDom
    exact hDom.2
  have hsecQ := hsecU a n hDom f hsec k
  have hw : wtOf ((U σ).X k) Dc.hr Dc.k Dc.k' n = Formalism.L2.PjFree.laU (U σ) a n k := by
    rw [Dc.wt_eq]
    rfl
  rw [← hw]
  refine GlobalTheory.Dict.CuspAny.mem_SS_of_eq_thP E r ((U σ).X k) W.g Dw.p Dc.hr Dc.bas Dc.idx n Dc.sympl hev Dc.k Dc.k' ?_ φ hφ _ (Dc.mem P hHH) _ hread ?_
  · rcases Nat.eq_zero_or_pos Dw.p with h0 | hpos
    · exact Or.inr h0
    · exact Or.inl (hrow hLast hpos)
  · intro ga hga x hx
    rw [hw]
    exact hsecQ.2.2 ga hga x hx
end GlobalTheory.Dict
