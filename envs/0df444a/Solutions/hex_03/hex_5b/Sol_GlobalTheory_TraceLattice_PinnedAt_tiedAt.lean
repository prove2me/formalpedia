-- Prove2me | solution 1 for GlobalTheory.TraceLattice.PinnedAt.tiedAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T08:09:57.341979+00:00
-- url     : https://prove2.me/submissions/b8c4fb35-ad6b-4e23-8284-390db546b15d

import Mathlib
import Definitions.hex_ea.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ThetaSeriesTies
import Definitions.hex_29.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TwistTrivialOnRational
import Definitions.hex_25.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDetOfMemSt
import Definitions.hex_3a.hex_72.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WeightOnDatum
import Definitions.hex_5e.hex_76.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAlgebraMapOfSigRFixed
import Definitions.hex_fc.hex_be.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_OrientationExclusive
import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_d2.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LeafDataOfOnTieOfIntegral
import Theorems.hex_a3.hex_68.Thm_GlobalTheory_TraceLattice_detOneOn_of_pins
import Theorems.hex_43.hex_c4.Thm_GlobalTheory_TraceLattice_twistTrivial_of_runPin
import Theorems.hex_25.hex_b3.Thm_GlobalTheory_TraceLattice_kaR_lastPos
import Theorems.hex_c1.hex_cb.Thm_Formalism_MainNotions_DIV_Cons_kaWt_n
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act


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
variable {L : SizeData₂ D} {Pm : ParameterChoice' D L}
variable {Bs : DefBase D.what₂.LL} {Df : DefSide Bs} {S : IndefData Df} {P : Type} [Group P] [Finite P] {oc : OnConst}
variable {Tp : ParamsT D L Pm} {hK : DV.KapDef D} {hinj : Function.Injective D.what₂.OtoLL} {EX : ErrX D} {O : OnObj S P oc}
  {inc : P →* G} {U : Subgroup G} {ψ : U →* D.what₂.LLˣ}
namespace GlobalTheory.TraceLattice
namespace PinnedAt
theorem _root_.solution {Q v i} (H : PinnedAt A Tp hK hinj EX O inc U ψ Q v i) : TiedAt A hinj EX O inc U ψ Q v i := by
  obtain ⟨T, _, R, κ, v₀, h, fw, p, ι, wL, wF, nT, z, act, ℓ, ph, y, t, hT, hκ, hR, hℓ, hH, hU, hQ⟩ := H
  exact ⟨T, _, R, κ, v₀, h, fw, p, ι, wL, wF, nT, z, act, ℓ, ph, y, t, hT, twistTrivial_of_runPin hT hR,
    hκ ▸ kaWt_n _ _ _ _, hκ ▸ kaR_lastPos Tp hK (inR_succ ι), detOneOn_of_pins hT hℓ hH hU, hQ⟩
end PinnedAt
end GlobalTheory.TraceLattice
