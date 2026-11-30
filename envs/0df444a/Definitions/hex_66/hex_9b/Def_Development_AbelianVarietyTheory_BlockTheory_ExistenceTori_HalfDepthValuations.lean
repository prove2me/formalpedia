-- Prove2me | Definitions.hex_66.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_HalfDepthValuations
-- name    : Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_HalfDepthValuations
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T20:44:21.094178+00:00
-- url     : https://prove2.me/theorems/669bbe3c-b143-5972-8eb2-ba332da064ee
-- title:
--   Half Depth Valuations
-- statement:
--   Definitions and structural lemmas for Half Depth Valuations, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ExistenceTori/HalfDepthValuations.lean

import Mathlib
import Definitions.hex_d4.hex_85.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_SlopeTestRemainingChoices
import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_94.hex_f6.Def_Formalism_LocalToGlobal_ProjectiveLattices_HalfOneAddSqrtNegIsIntegral
import Definitions.hex_7c.hex_83.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthPins
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_2c.hex_03.Def_Formalism_SharpRestriction_Divisibility_AbelianOpenPart_OEOsInjective
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.HalfDepthValuations
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.MainNotions.DIV.Cons
variable {D : D7}
def halfE (Q : Par D) (i : Fin 2) : Ideal (𝓞 D.host.E) :=
  Q.l.Mb ⊔ Ideal.span {((D.host.g i : ℕ) : 𝓞 D.host.E)}
def halfK (Q : Par D) (i : Fin 2) : Ideal (𝓞 D.host.K) :=
  (halfE Q i).comap (algebraMap (𝓞 D.host.K) (𝓞 D.host.E))
def piGBar (X : ErrX D) (i : Fin 2) : 𝓞 D.host.E := barE D (X.piG i)
open Classical in

def piOf (Q : Par D) (X : ErrX D) (i : Fin 2) : 𝓞 D.host.E :=
  if piGBar X i ∈ halfE Q i then piGBar X i else X.piG i
open Classical in

def vdOf (D : D7) (p : ℕ) : ℝ :=
  if p ∈ D.host.small then D.host.vdH p
  else if p = D.host.q ∨ p = D.host.d then 1 / 2 else 0
def vdDiff (D : D7) (p : ℕ) : ℝ :=
  (padicValInt p (NumberField.discr D.host.E) : ℝ) / (Module.finrank ℚ D.host.E : ℝ)
def pageAt (D : D7) (T : ℕ) : DepPage where
  T := T
  g1 := D.host.g 0
  g2 := D.host.g 1
  q1 := D.host.q
  dd := D.host.d
  sm := D.host.small
  f := D.R.f
  r := D.R.r
  vd := vdOf D
def pageOf {L : SizeData₂ D} {P : ParameterChoice' D L} (PT : ParamsT D L P) : DepPage := pageAt D PT.TO
def depAt (Q : Par D) (X : ErrX D) (T : ℕ) (ka wL wF : ∀ j, WeightFamilies.Wt D j) : DepData D.host.E where
  Q := pageAt D T
  aL j := wtA (wL j)
  aF j := wtA (wF j)
  nW j := (wL j).n
  Dp j := ∑ τ, ∑ i, (ka j).aP τ i
  Dm j := ∑ τ, ∑ i, (ka j).aM τ i
  pi := piOf Q X
section Rec
variable {L : SizeData₂ D} {P : ParameterChoice' D L}
def depOf (Q : Par D) (X : ErrX D) (PT : ParamsT D L P) (hK : DV.KapDef D) : DepData D.host.E :=
  depAt Q X PT.TO (kaR PT hK) (lR PT hK) (fR PT hK)
def depCore (T : Core D) (X : ErrX D) (PT : ParamsT D L P) (hK : DV.KapDef D) : DepData D.host.E :=
  depOf T.Q X PT hK
end Rec
def Orient (Q : Par D) (X : ErrX D) : Prop := ∀ i, halfE Q i = Ideal.span {piGBar X i}
def OrientCore (T : Core D) (X : ErrX D) : Prop := Orient T.Q X
def PiGenSt (D : D7) : Prop :=
  ∀ (Q : Par D) (X : ErrX D), Q.PinHost → Q.PinLevel → ∀ i,
    Ideal.span {piOf Q X i} = halfE Q i ∧ (halfK Q i).IsMaximal ∧
      (halfK Q i).map (algebraMap (𝓞 D.host.K) (𝓞 D.host.E)) = halfE Q i ∧
      (X.piG i ∈ halfE Q i ↔ piGBar X i ∉ halfE Q i)
def PiHalfSt (D : D7) : Prop :=
  ∀ (Q : Par D) (X : ErrX D), Q.PinHost → Q.PinLevel →
    ∀ (T : ℕ) (ka wL wF : ∀ j, WeightFamilies.Wt D j), PiHalf Q.l (depAt Q X T ka wL wF)
def HalfCoreSt (D : D7) : Prop :=
  ∀ T : Core D, LawsM T → ∀ i, halfK T.Q i = (T.pb i).asIdeal
def VdSt (D : D7) : Prop := ∀ p : ℕ, p.Prime → vdOf D p = vdDiff D p
end GlobalTheory.IndefiniteRowSideFullHecke.HalfDepthValuations


