-- Prove2me | Definitions.hex_2e.hex_11.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KmapOfOkOfVecP
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KmapOfOkOfVecP
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T17:19:20.954694+00:00
-- url     : https://prove2.me/theorems/2e1126f6-5c6d-5403-ac10-c1a555423ad4
-- title:
--   Kmap Of Ok Of Vec P
-- statement:
--   Definitions and structural lemmas for Kmap Of Ok Of Vec P, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/KmapOfOkOfVecP.lean

import Mathlib
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_0d.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ExistsRecordDat
import Definitions.hex_bb.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ReferenceCharactersFactorTame
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_ea.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JetStepEqZeroExample
import Definitions.hex_50.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDivLatticeQuotient
import Definitions.hex_2e.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaSupportInDivLattice
import Definitions.hex_0b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsOfStarEq
import Definitions.hex_d6.hex_98.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertAtLeCongN
import Definitions.hex_46.hex_98.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SubDSharpInDeg
import Definitions.hex_bb.hex_98.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NotDvdDifferent
import Definitions.hex_93.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelIndexLocPNeZero
import Definitions.hex_0d.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AbsNormEqOfSplit
import Definitions.hex_bf.hex_54.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalisedFamilyLatticeHypAndSmooth
import Definitions.hex_13.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsPrimesOk
import Definitions.hex_5f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedCompAtDetIdl
import Definitions.hex_2e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevOkTwists
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TameCharacterValuesEqHeckeCharLocalValuesStatement
import Definitions.hex_77.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LocalCharEqHeckeCharLocalComponentOfValues
import Definitions.hex_83.hex_69.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IntAtOfLocTop
import Definitions.hex_83.hex_75.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_OrdSubEqOrdDet
import Definitions.hex_26.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TildeQDetPtEqChiId
import Theorems.hex_9c.hex_ba.Thm_Formalism_HC_Der_eta
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.LvT.Built.KMap
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem.Col2
open Formalism.L2.Forms (fnOf shiftOf)
open Formalism.L2.Host (HChar)
open GlobalTheory.GO.ChSrc (trueWt nuEnd sS sD polFn fnPol)
open GlobalTheory.IndefiniteRowSideFullHecke.IndexExponentDegree (InBox)
section Poly
variable {X : Fields} {R : Ranks}
end Poly
section Scalar
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ} {mu : Tup X.F X.E X.K S}
  {cst : LocCst X (rowSG Pr sel mu)} {σ : X.K →+* ℂ} {e : Fin R.m → X.Tau → ℚ} {m0 : Fin R.m → HChar X.E} {eta ξ : HChar X.E}
end Scalar
section General
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K)))
  (Tp : TopLev X Pr R (QE sel (mu : Chr X.F X.E X.K))) (A : Amb X) (u : Pr.Word)
def RhoIs (i : ℕ) (rho : Idx sel mu L i → PtAt R sel mu cst u i → ℂ) (rho' : Idx sel mu L (i + 1) → PtAt R sel mu cst u (i + 1) → ℂ) : Prop :=
  ∀ b p b' p', rho b p * rho' b' p' =
    A.σ₀ (muInvDet sel (rowSG Pr sel mu) (mUof Ch mu i) (muAtT Ch sel mu cst i) p.1.1.deco.1.N (frsF sel mu p.1.1) *
      (muInvDet sel (rowSG Pr sel mu) (mUof Ch mu i) (muAtT Ch sel mu cst i) p'.1.1.deco.1.N (frsF sel mu p'.1.1))⁻¹) *
        (A.chiF _ _ p.1.1.deco.1.N p'.1.1.deco.1.N)⁻¹
end General
section True
open GlobalTheory.Mem GlobalTheory.Mem.Chr
local instance starHost (B : Base) : StarRing B.host.E := B.fields.starE
variable {B : Base} {X : PreX B.toPre} (I : ColIn B X)
abbrev trueIn (a : I.ι) (u : B.Word) (Tp : TopLev B.fields (B.primes X) B.R (I.Q a)) : ChainIn B.fields.E B.fields.K B.fields.Tau B.R :=
  chainAt (Pr := B.primes X) I.sel (I.tup a) (I.cst a) (I.idx a) Tp u (fun i _ p => ((rhoAt I.SQ I.C (I.xi a) i p.1.1 : ℂˣ) : ℂ))
    (fun i _ p => ((rhoAt' I.SQ I.C (I.xi a) i p.1.1 : ℂˣ) : ℂ)) I.A.cD (thAt (Pr := B.primes X) I.Ch I.sel (I.tup a) (I.cst a) (I.idx a) I.A u)
def KmapIs {D : D7} {u : D.what₂.Word} (Y : Dat D u) (i : ℕ) (k : Y.Ker i) : Prop :=
  ∀ c c' F, Y.ch.C.Kmap i c c' (Y.ev i F) = Y.ev (i + 1) (k c.1 c'.1 ((Y.I.S i).rep c) ((Y.I.S (i + 1)).rep c') F)
end True
end GlobalTheory.LvT.Built.KMap


