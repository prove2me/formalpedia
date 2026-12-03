-- Prove2me | Definitions.hex_38.hex_ee.Def_Formalism_LocalToGlobal_GlobalTheory_ArithP
-- name    : Formalism_LocalToGlobal_GlobalTheory_ArithP
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T05:37:16.083003+00:00
-- url     : https://prove2.me/theorems/38eecc90-8e5f-5826-81de-f8fadec4def7
-- title:
--   Arith P
-- statement:
--   Definitions and structural lemmas for Arith P, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/ArithP.lean

import Definitions.hex_9b.hex_3e.Def_Formalism_LocalToGlobal_GlobalTheory_IsResidueClassZero
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b8.hex_0e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SecondPropositionEveryLocalisation
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_bd.hex_02.Def_Formalism_LocalRingCardinality_MinkMEqMinkowskiNumber
import Definitions.hex_47.hex_6b.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_ChainLatticeSizesModelEventually
import Definitions.hex_4b.hex_9a.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_Minkowski
import Definitions.hex_d8.hex_ae.Def_Development_AutomorphicArithmetic_ConductorsKronecker_Imports
import Definitions.hex_a0.hex_41.Def_Development_AutomorphicArithmetic_ConductorsKronecker_kronecker
import Definitions.hex_ee.hex_30.Def_Development_AutomorphicArithmetic_ConductorsKronecker_InertiaD
import Definitions.hex_e5.hex_5a.Def_Development_AutomorphicArithmetic_ConductorsKronecker_IsInertIff
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Theorems.hex_ba.hex_f1.Thm_Formalism_BasicNotions_DGamMink_chTw
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_ca.hex_80.Thm_UpperTheory_GL_kronecker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV
namespace Formalism.L2.GlobalTheoryTheory.Arith
abbrev baseOf (D : D7) (L : SizeData₂ D) : Base :=
  { R := D.R, sc := L.sc, q := D.host.q, d := D.host.d, cls := D.host.cls, TT := D.host.TT, Sc := L.Sc, eta := L.etaSz }
abbrev insOf {D : D7} {L : SizeData₂ D} (X : G.Inst D L) : Ins (baseOf D L) :=
  { bs := X.bs, kapI := X.kapI, ep := X.ep }
section Rfl
variable {D : D7} {L : SizeData₂ D} (X : G.Inst D L) (K : G.Consts) (a b : G.HH D → ℤ) (p j : ℕ) (t0 : G.HH D)
end Rfl
section Host
open Formalism.LFunctionChainParameters Formalism.LFunctionChainParameters.LHost Formalism.MainNotions.UnusedSlot33.SlopeTestRemainingChoices
end Host
section Origins
variable {φ : Formalism.HC.Frame}
end Origins
namespace Loc
variable (B : Base) (I : Ins B) (K : G.Consts) (a b : B.H → ℤ) (h h' : B.H) (p : ℕ)
end Loc
section HRecord
open Formalism.LFunctionChainParameters Formalism.LFunctionChainParameters.LHost
end HRecord
abbrev datumOf (D : D7) (L : SizeData₂ D) (Del h0 : ℕ) : NumDatum where
  R := D.R
  sc := L.sc
  H := D.host.toHostAx
  g := D.host.g
  g_prime := D.host.g_prime
  TT := D.host.TT
  Del := Del
  h0 := h0
  hc := fun z => D.hc (tauPl D z)
structure InstanceCompatible {D : D7} {L : SizeData₂ D} (X : G.Inst D L) (K : G.Consts) (Ce : ℝ) (Del h0 : ℕ) : Prop where
  del : D.s.Del = (Del : ℚ)
  eta : L.etaSz = (D.R.m : ℝ) * (h0 : ℝ)
  bs : ∀ h t, X.bs h t = bsH h t
  ep : G.EpDef X Ce
  kap : G.KapIDef X K
  fills : ∀ j ∈ SizeData₂.lifts D, ∀ z, G.fill X (G.bL L) j z = wPl D j z
section Joint
variable {D : D7} {L : SizeData₂ D} (Del h0 : ℕ)
variable {Del h0} {X : G.Inst D L} {K : G.Consts} {Ce : ℝ}
end Joint
section Main
variable {D : D7} {L : SizeData₂ D} {Del h0 : ℕ} {X : G.Inst D L} {C : Cst}
abbrev mkB (D : D7) (L : SizeData₂ D) (S η : ℝ) : Base :=
  { R := D.R, sc := L.sc, q := D.host.q, d := D.host.d, cls := D.host.cls, TT := D.host.TT, Sc := S, eta := η }
variable (hT : InstanceCompatible X C.K C.Ce Del h0) (a b : G.HH D → ℤ) {p : ℕ} (hp : p.Prime)
include hT hp
end Main
section JointEstimate
variable {D : D7} {L : SizeData₂ D} {Del h0 : ℕ} {X : G.Inst D L} {C : Cst}
variable (hT : InstanceCompatible X C.K C.Ce Del h0) (w : D.what₂.places.Pl) (hF : G.ParametersFill X C.K w)
include hT hF
end JointEstimate
section DGamma
variable (N : NumDatum)
variable {D : D7} {L : SizeData₂ D} {Del h0 : ℕ}
end DGamma
section Admissible
variable {N : NumDatum} {Lv : Lev N}
end Admissible
section Twice
variable (N : NumDatum) (C : Cst)
end Twice
open Classical in

structure LevelCompatible {D : D7} {L : SizeData₂ D} {Del h0 : ℕ} (EX : ErrX D) (Lv : Lev (datumOf D L Del h0)) (sd : D.what₂.LL) :
    Prop where
  ws : Lv.Ws = Finset.univ.image (fun u : D.what₂.Word => (D.s.letter u : Code (datumOf D L Del h0)))
  T : ∀ u, Lv.T (D.s.letter u) = (D.mem u).A.T
  sdOk : SdOk (datumOf D L Del h0) sd
  piT : ∀ u τ, tauLL D τ (EX.piT u : D.host.E) = elt sd (Lv.piT (D.s.letter u))
  piG : ∀ i τ, tauPib EX i τ = eltBar sd (Lv.piG i)
  DGam : (D.mem D.u₀).C.DGam = Lv.DGam
section Drop
variable {D : D7} {L : SizeData₂ D} {Del h0 : ℕ} {X : G.Inst D L} {C : Cst} {EX : ErrX D}
  {Lv : Lev (datumOf D L Del h0)} {sd : D.what₂.LL}
def ordRec (D : D7) : Set ℕ :=
  {a | ∃ u μ i, i ≤ D.R.m ∧ ∃ c : (D.chTw u μ).cls i, a = Nat.card ((D.chTw u μ).stab i c)}
end Drop
section Places
variable {K : Type} [Field K] [NumberField K]
end Places
section Losses
variable {D : D7} {L : SizeData₂ D} {Del h0 : ℕ}
variable (hDel : D.s.Del = (Del : ℚ))
include hDel
end Losses
section Assembly
variable {D : D7} {L : SizeData₂ D} {Del h0 : ℕ} {X : G.Inst D L} {C : Cst} {EX : ErrX D}
  {Lv : Lev (datumOf D L Del h0)} {sd : D.what₂.LL}
end Assembly
section Support
variable {K : Type} [Field K] [NumberField K]
end Support
section Vanish
variable (N : NumDatum) (C : Cst) (Lv : Lev N)
section
variable {K : Type} [Field K] [NumberField K]
end
end Vanish
section Totals
variable {D : D7} {L : SizeData₂ D} {Del h0 : ℕ}
end Totals
section Family
variable {eps : ℝ} (Fm : FamP eps)
def cstOf : Cst := ⟨Fm.GK, Fm.cX.Ce, Fm.cX.err, Fm.Cr⟩
variable {x : ℝ} (hx : Fm.x1 < x) (i : Fm.Ix x)
structure NewTies (Del h0 : ℕ) (Lv : Lev (datumOf (Fm.D x i) (Fm.L x i) Del h0)) (sd : (Fm.D x i).what₂.LL) : Prop where
  del : (Fm.D x i).s.Del = (Del : ℚ)
  eta : (Fm.L x i).etaSz = ((Fm.D x i).R.m : ℝ) * (h0 : ℝ)
  bs : ∀ h t, (Fm.Gx x i).bs h t = bsH h t
  lev : LevelCompatible (Fm.ex x hx i).errX Lv sd
variable {Del h0 : ℕ} {Lv : Lev (datumOf (Fm.D x i) (Fm.L x i) Del h0)} {sd : (Fm.D x i).what₂.LL}
  (hN : NewTies Fm hx i Del h0 Lv sd)
include hN
end Family
section Model
open Formalism.LFunctionChainParameters Formalism.LFunctionChainParameters.LHost Formalism.LFunctionChainParameters.characterSumData Formalism.D5
variable (N : NumDatum)
variable {N}
end Model
section Reading
open Formalism.LFunctionChainParameters Formalism.LFunctionChainParameters.LHost Formalism.D5
variable {D : D7} (L : SizeData₂ D) (Del h0 : ℕ)
end Reading
end Formalism.L2.GlobalTheoryTheory.Arith
end


