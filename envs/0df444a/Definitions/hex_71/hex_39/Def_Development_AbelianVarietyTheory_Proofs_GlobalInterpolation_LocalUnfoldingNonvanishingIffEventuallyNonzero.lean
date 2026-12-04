-- Prove2me | Definitions.hex_71.hex_39.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LocalUnfoldingNonvanishingIffEventuallyNonzero
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LocalUnfoldingNonvanishingIffEventuallyNonzero
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T11:39:01.320774+00:00
-- url     : https://prove2.me/theorems/71390c34-2eca-533a-be65-3daeb09241fb
-- title:
--   Local Unfolding Nonvanishing Iff Eventually Nonzero
-- statement:
--   Definitions and structural lemmas for Local Unfolding Nonvanishing Iff Eventually Nonzero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LocalUnfoldingNonvanishingIffEventuallyNonzero.lean

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_a3.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SandwichNormalForm
import Definitions.hex_28.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SourceLatticeInvariance
import Definitions.hex_90.hex_5a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LatticeNormalFormUnipotent
import Definitions.hex_65.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalFormAtPrime
import Definitions.hex_14.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnipotentCharacterArgumentMulStabilizer
import Definitions.hex_cf.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TwistPrimeDatumIntegralSupportAndInvariantStatement
import Definitions.hex_86.hex_43.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LatticeSandwichOfLatticeNormalFormStatement
import Definitions.hex_25.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LatticeNormalFormCoordinatesStatement
import Definitions.hex_52.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsNormalFormLattice
import Definitions.hex_37.hex_81.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalFormBoundsUnfoldingStatement
import Definitions.hex_1f.hex_53.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeightedBoxSumAtPrimeEqOfBoundedSchwartzStatement
import Definitions.hex_4f.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LocalUnfoldingIntegrandBoundedSchwartzStatement
import Definitions.hex_c5.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SumCosetRepsNeZeroIffCommensurableStatement
import Definitions.hex_93.hex_40.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RationalFractionsRepresentPrimeNormQuotientStatement
import Definitions.hex_be.hex_97.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_VectorsLinearMapsBoundedDenominatorsAtPrimeStatement
import Definitions.hex_a7.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_BoxSumNeZeroInvariantAffineChangeStatement
import Definitions.hex_11.hex_88.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnfoldingAffineSpaceMemIffIntrinsicStatement
import Definitions.hex_a7.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnipotentRadicalsActAffineUnfoldingSpacesStatement
import Definitions.hex_48.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnfoldingCharacterArgumentCompUnipotentRadicalsStatement
import Definitions.hex_d1.hex_47.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnfoldingBoundedIntegralStatement
import Definitions.hex_a5.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ParahoricLeIntegralGlStatement
import Definitions.hex_c1.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelEqParahoricCategoryStatement
import Definitions.hex_1c.hex_02.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LocalCharacterNeZeroOfNeZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
namespace GlobalTheory.QNormal
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
section General
variable {E : Type} [Field E] [NumberField E] {K : Type} [Field K] {P : HeightOneSpectrum (𝓞 E)}
end General
section Chain
open IndefiniteRowSideFullHecke.SandwichNormalForm
variable {X : Fields} {Pr : Primes X} {R : Ranks}
def Between (j : ℕ) (P : HeightOneSpectrum (𝓞 X.E)) (h : AutY X R j) : Prop :=
  IntHom P h.symm.toLinearMap ∧ IntHom P (((qOf P : X.E) ^ j) • h.toLinearMap)
variable (Ch : Chars X Pr R.m) (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu))
def omScal (i : ℕ) (P : rowSG Pr sel mu) (hal : AutY X R i) (h : AutY X R (i + 1)) : X.K :=
  muAt Ch sel mu cst i P (LinearEquiv.det hal : X.Eˣ) * (muAt Ch sel mu cst i P (LinearEquiv.det h : X.Eˣ))⁻¹ *
    cst.sq P ^ (-(LocE.vP P.1 (qOf P.1) (LinearEquiv.det hal : X.Eˣ)) * (R.N (i + 1) + cOf R (i + 1) : ℕ)) *
    cst.sq P ^ (LocE.vP P.1 (qOf P.1) (LinearEquiv.det h : X.Eˣ) * (R.N i + cOf R i : ℕ))
variable {Ch sel mu cst}
variable {L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))} {G : ChGlob X R.m} {m2 : ℕ}
end Chain
end GlobalTheory.QNormal


