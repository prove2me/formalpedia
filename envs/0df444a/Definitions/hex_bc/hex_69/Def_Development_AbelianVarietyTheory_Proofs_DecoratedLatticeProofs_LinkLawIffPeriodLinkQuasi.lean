-- Prove2me | Definitions.hex_bc.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LinkLawIffPeriodLinkQuasi
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LinkLawIffPeriodLinkQuasi
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-08T01:50:37.155923+00:00
-- url     : https://prove2.me/theorems/bc690e96-5e76-599d-ad98-d4a00a331eea
-- title:
--   Link Law Iff Period Link Quasi
-- statement:
--   Definitions and structural lemmas for Link Law Iff Period Link Quasi, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LinkLawIffPeriodLinkQuasi.lean

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_cd.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelEisenstein_QuasiFamilyPeriods
import Definitions.hex_bb.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilDatumThetaJointlyContinuousStatement
import Definitions.hex_04.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HermitianLinkMapAdditiveRationalEquivariantStatement
import Definitions.hex_50.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselLineLinkGramSimilitudeBijectiveStatement
import Definitions.hex_44.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_JacobiActionsMatchThroughLinkMapStatement
import Definitions.hex_61.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierJacobiKernelEqWeilRepresentationApplyStatement
import Definitions.hex_35.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousIntegralCompactAutomorphicQuotientParaStatement
import Definitions.hex_13.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilRepresentationRationalTranslateSubstitutionStatement
import Definitions.hex_ab.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SobolevBoundedThetaFormMatrixCoeffSmoothStatement
import Definitions.hex_d6.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierBesselThetaCharIntegrandLaws
import Definitions.hex_76.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierJacobiInvariantFunctionIntegrable
import Definitions.hex_01.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilOperatorOrthSummandSlicesSobolevBounded
import Definitions.hex_cb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsInfFamFamily
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_46.hex_d1.Thm_GlobalTheory_T_besselLineLink_gram_similitude_bijective
import Theorems.hex_0b.hex_c5.Thm_GlobalTheory_T_hermitianLinkMap_additive_rational_equivariant
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf
open scoped TensorProduct ENNReal NNReal ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.LinkCompare
open GlobalTheory.IndefiniteRowSideFullHecke.QuasiFamilyPeriods (conjTr JacobiConj PeriodsAgree PeriodLink PeriodLinkQuasi)
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {ρ : ℕ} {B : BesLev D ρ} {J : JacLev D ρ}
  {L' : HSp D} {ζ' : Fin L'.rank → D.host.E}
def kapHom (hL : IsLineVec L' ζ') (l : Link B L' ζ') (S : HSp D) : WO S L' →+ WO B.L S :=
  AddMonoidHom.mk' (l.κ S)
    (GlobalTheory.T.hermitianLinkMap_additive_rational_equivariant D B.L L' S l.τ 1 (GlobalTheory.T.besselLineLink_gram_similitude_bijective D ρ B L' ζ' hL l).1 (l.κ S) (fun _ => rfl)).1
def form (s : StepBF ψ B J) (φ : GA D B.A → ℂ) (F : WO B.V₀ J.W₀ → ℂ) : ℂ :=
  ∫ h₀ in B.vA.𝓕, φ h₀ * s.om₀ (B.o.emb (h₀, 1), 1) F 0 ∂B.vA.μ
def iota (hL : IsLineVec L' ζ') (l : Link B L' ζ') (S : HSp D) : WO S L' →+ WO B.V₀ S :=
  (B.o.resS S).symm.toAddMonoidHom.comp ((AddMonoidHom.inr _ _).comp (kapHom hL l S))
end GlobalTheory.LinkCompare
end


