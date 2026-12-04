-- Prove2me | solution 1 for GlobalTheory.FormInner.level_le_Umax
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T16:20:05.309995+00:00
-- url     : https://prove2.me/submissions/99b9626d-95da-4ae8-a23b-8c7bc4ae8310

import Mathlib
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_99.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWildInertiaCyclotomicElement
import Definitions.hex_3e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeDoubleCosetOperatorsStandardFacts
import Definitions.hex_a7.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemMaxCompactOfTrivOutsideLocalIntegral
import Definitions.hex_12.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankLeAleph0SmoothIrreducibleUnitaryAdelic
import Definitions.hex_9c.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DimPartsAtIffBadAndOff
import Definitions.hex_50.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSplitPlaceEqFixedTypePrimePlace
import Definitions.hex_a8.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EqOrIsConjPlaceOfOverSplitPlace
import Definitions.hex_3d.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSplitOfGPl
import Theorems.hex_7e.hex_c4.Thm_GlobalTheory_FormInner_le_Umax_of_prod
import Theorems.hex_c3.hex_99.Thm_GlobalTheory_FormInner_mem_Umax_of_para
import Theorems.hex_7b.hex_c8.Thm_GlobalTheory_FormInner_exists_split_of_gPl
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_8b.hex_7e.Thm_GlobalTheory_FormTies_ProductsShort_mem
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host NumberField IsDedekindDomain GlobalTheory.HeightCounting
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.FormInner
namespace GlobalTheory.FormInner
theorem _root_.solution {D : D7} {M : MtFam D} {tup : D.what₂.Tup → Fin D.R.m → HChar D.host.E}
    {Q : D.what₂.places.Pl → Finset (PlE D.host)} (h : MtInput D M tup Q) (w : D.what₂.places.Pl) (j : Fin D.R.m) :
    (M (D.what₂.muTw w) (j.1 + 1) (by omega) (by omega)).J ≤ Umax D.host.E D.R.nV := by
  refine le_Umax_of_prod (h.prod w j) fun v κ hκ hv => ?_
  by_cases hg : v ∈ Formalism.L2.gPl D
  · obtain ⟨k, u, s, rfl, hs⟩ := exists_split_of_gPl D v hg
    obtain ⟨ψ₀, ξ, -, -, hl⟩ := h.uni w j k u s hs
    exact mem_Umax_of_para s hv ((hl.mem κ hv).1 hκ).1
  by_cases hq : v ∈ qPl D (tup (D.what₂.muTw w) j)
  · obtain ⟨s, ξ, rfl, -, hl⟩ := h.para w j v hq
    exact mem_Umax_of_para s hv ((hl.mem κ hv).1 hκ)
  · refine (h.hyp w j κ fun u hu => hv u ?_).1.1 hκ
    rintro rfl
    exact hu fun h' => h'.elim hg hq
end GlobalTheory.FormInner
