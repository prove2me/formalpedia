-- Prove2me | Definitions.hex_d7.hex_29.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SatakeRigidity_ThetaOfCsdR
-- name    : Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SatakeRigidity_ThetaOfCsdR
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-05T20:54:35.903484+00:00
-- url     : https://prove2.me/theorems/d72992de-771e-5128-a1e5-9376ebe227dc
-- title:
--   Theta Of Csd R
-- statement:
--   Definitions and structural lemmas for Theta Of Csd R, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/SatakeRigidity/ThetaOfCsdR.lean

import Mathlib
import Definitions.hex_a8.hex_ee.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_GalStepOfHyp
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.Rg.Rs
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace PositivityTheory.Rg.BcB.F.Rig
def StrSat : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N a d : ℕ) (V : Submodule ℂ (Sm E N))
  (P : CuspSub E a) (σ : ∀ w : HeightOneSpectrum (𝓞 E), SmIrr (GL (Fin N) (w.adicCompletion E))), 1 ≤ N → IsDiscrete V →
  P.IsUnitary → IsNormalised P → AscEmb V P d → (∀ w, IsLocCompGL V w (σ w)) →
  ∀ ν : Fin d → Formalism.L2.Host.HChar E, (∀ k, (ν k).IsAbsPow (spehExp d k)) →
  ∀ᶠ w : HeightOneSpectrum (𝓞 E) in Filter.cofinite, ∃ b : Fin d → Multiset ℂˣ,
    (∀ k, (CG.mk (P.twist (ν k))).HasSat w (b k)) ∧ GlobalTheory.LGrp.IsSpherical (σ w).ρ (GlobalTheory.LFun.KGL w N) ∧
      GlobalTheory.LFun.HasSatGL w (σ w).ρ (∑ k, b k)
def ThetaOfCsdR : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (D : Datum E n), (pre D).Reg →
  (pre D).ThetaStable
def RStrings : Prop := RegPart → Strings
def RCuspCsd : Prop := GlobalTheory.Published.JacquetShalikaRigidity → StrSat → Strings → CuspCsd
def RTheta : Prop := StrSat → Strings → ThetaOfCsdR
def RSplit : Prop := WeightEx → StrSat → Strings → SplitSat
def RGal : Prop := GlobalTheory.Published.GaloisRepOfPolarizedPair → GlobalTheory.Published.LocalLanglandsGL → GlobalTheory.Published.JacquetShalikaRigidity →
  StrSat → Strings → CuspCsd → GalStep
def RLoc : Prop := GlobalTheory.Published.JacquetShalikaRigidity → StrSat → Strings → LocRigid
end PositivityTheory.Rg.BcB.F.Rig
end


