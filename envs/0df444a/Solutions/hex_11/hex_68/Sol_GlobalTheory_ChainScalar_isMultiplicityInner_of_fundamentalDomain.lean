-- Prove2me | solution 1 for GlobalTheory.ChainScalar.isMultiplicityInner_of_fundamentalDomain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:57:31.381215+00:00
-- url     : https://prove2.me/submissions/87a321f4-72c5-405f-82bb-3f12da26eaef

import Mathlib
import Definitions.hex_5c.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_RealLowestKTypeCoeffSquareIntegrable
import Definitions.hex_01.hex_88.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MultiplicityInnerProductUnitTwistedRightTranslat
import Definitions.hex_66.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MultValueLeftContLevel
import Definitions.hex_1a.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormLevChiFlagLEqOne
import Definitions.hex_f8.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsCompactParahoricLevelAndContainsLifts
import Definitions.hex_49.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HaarMapMulRightOfMemCompactSubgroup
import Definitions.hex_28.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BlockDetSingleBlockSecondEqOneOfLe
import Definitions.hex_dc.hex_57.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocallyCompactSecondCountableBorelCountable
import Definitions.hex_73.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpqLocallyCompactGroup
import Definitions.hex_be.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffSetIntegralNat
import Definitions.hex_78.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicativeInnerProductModel
import Definitions.hex_7d.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelGroupActionOnAdelicFunctionsEqZeroOfNoLift
import Theorems.hex_7c.hex_d6.Thm_GlobalTheory_ChainScalar_topGroup
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_9e.hex_31.Thm_GlobalTheory_TwistAdelicTop_locallyCompact_secondCountable_borel_countable
import Theorems.hex_a8.hex_7c.Thm_GlobalTheory_mult_value_left_cont_level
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
open GlobalTheory.LiftRows
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ChainScalar
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar}
namespace GlobalTheory.ChainScalar
theorem _root_.solution (θ : InfFam D) (M : DSModel V S) {J χ} {μ : Measure (GA D V)} {𝓕 𝓕' : Set (GA D V)}
    (hμ : μ.IsHaarMeasure) (h : IsFundamentalDomain (GQ V) 𝓕 μ) (h' : IsFundamentalDomain (GQ V) 𝓕' μ)
    {T T' : MMap M} (hT : T ∈ Mult θ M J χ) (hT' : T' ∈ Mult θ M J χ) {c : ℂ} (hc : IsMultIP M μ 𝓕 T T' c) :
    IsMultIP M μ 𝓕' T T' c := by
  obtain ⟨hlc, hsc, hbo, hcount⟩ := GlobalTheory.TwistAdelicTop.locallyCompact_secondCountable_borel_countable V
  have htg := topGroup V
  intro v v'
  have hinv : ∀ (γ : GQ V) (g : GA D V), star (T v (γ • g)) * T' v' (γ • g) = star (T v g) * T' v' g := fun γ g => by
    show star (T v (γ.1 * g)) * T' v' (γ.1 * g) = _
    rw [(GlobalTheory.mult_value_left_cont_level θ M J χ T hT v).1 γ γ.2 g, (GlobalTheory.mult_value_left_cont_level θ M J χ T' hT' v').1 γ γ.2 g]
  exact ⟨(h.integrableOn_iff h' hinv).1 (hc v v').1, (h'.setIntegral_eq h hinv).trans (hc v v').2⟩
end GlobalTheory.ChainScalar
