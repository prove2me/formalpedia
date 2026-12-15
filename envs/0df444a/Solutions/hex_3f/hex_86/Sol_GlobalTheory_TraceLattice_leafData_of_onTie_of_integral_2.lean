-- Prove2me | solution 2 for GlobalTheory.TraceLattice.leafData_of_onTie_of_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-15T22:26:32.262595+00:00
-- url     : https://prove2.me/submissions/d8619a5a-5077-468f-9887-1c0ea80ef199

import Mathlib
import Definitions.hex_ea.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ThetaSeriesTies
import Definitions.hex_29.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TwistTrivialOnRational
import Definitions.hex_25.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDetOfMemSt
import Definitions.hex_3a.hex_72.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WeightOnDatum
import Definitions.hex_5e.hex_76.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAlgebraMapOfSigRFixed
import Definitions.hex_fc.hex_be.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_OrientationExclusive
import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_d2.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LeafDataOfOnTieOfIntegral
import Theorems.hex_b6.hex_7a.Thm_GlobalTheory_TraceLattice_leafData_of_onTie
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_d1.hex_07.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpTieAlg_key
import Theorems.hex_3f.hex_bb.Thm_GlobalTheory_FormTies_shortTh_fg
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TraceLattice
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.EigenvalueLevelCeiling
open Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT
open GlobalTheory.FormTies GlobalTheory.OnTies
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {Bs : DefBase D.what₂.LL} {Df : DefSide Bs} {S : IndefData Df} {P : Type} [Group P] [Finite P] {oc : OnConst}
variable {hinj : Function.Injective D.what₂.OtoLL} {EX : ErrX D} {O : OnObj S P oc} {inc : P →* G} {U : Subgroup G}
  {ψ : U →* D.what₂.LLˣ}
namespace GlobalTheory.TraceLattice
theorem _root_.solution
    (H : AtPair S fun v => ∀ i, TiedAt A hinj EX O inc U ψ (fun B _ j X p ka wL wF nT => 0 < p ∧
      Formalism.MainNotions.Gaps.EtaleWeightGaps.LatAt B j ka ∧ WeightAlgebra.H2 X (scalOfP B hinj EX p ka wL wF nT) ka wL wF) v i) : LeafData O := by
  have key : ∀ v i, TiedAt A hinj EX O inc U ψ (fun B _ j X p ka wL wF nT => 0 < p ∧
      Formalism.MainNotions.Gaps.EtaleWeightGaps.LatAt B j ka ∧ WeightAlgebra.H2 X (scalOfP B hinj EX p ka wL wF nT) ka wL wF) v i →
      TiedAt A hinj EX O inc U ψ (fun _ _ _ X _ ka _ _ _ => ShortSpanFG X ka) v i := by
    rintro v i ⟨T, _, R, κ, v₀, h, fw, p, ι, wL, wF, nT, z, act, ℓ, ph, y, t, hT, hxi, hn, hl, hdet, hp, hL, hH⟩
    exact ⟨T, _, R, κ, v₀, h, fw, p, ι, wL, wF, nT, z, act, ℓ, ph, y, t, hT, hxi, hn, hl, hdet,
      shortTh_fg _ hinj EX hp _ _ _ _ hL hH⟩
  exact leafData_of_onTie fun w hw => ⟨fun i => key w i ((H w hw).1 i), fun i => key _ i ((H w hw).2 i)⟩
end GlobalTheory.TraceLattice
