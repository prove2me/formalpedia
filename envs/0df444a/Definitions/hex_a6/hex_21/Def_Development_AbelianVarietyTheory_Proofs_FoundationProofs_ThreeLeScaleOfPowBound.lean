-- Prove2me | Definitions.hex_a6.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThreeLeScaleOfPowBound
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThreeLeScaleOfPowBound
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T21:48:51.804151+00:00
-- url     : https://prove2.me/theorems/a6210594-de0f-5297-b181-0ea24f97318f
-- title:
--   Three Le Scale Of Pow Bound
-- statement:
--   Definitions and structural lemmas for Three Le Scale Of Pow Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ThreeLeScaleOfPowBound.lean

import Mathlib
import Definitions.hex_97.hex_71.Def_Development_AutomorphicArithmetic_CMTraceForms_CmDatumSmallPrimesLogBoundsOfParams
import Definitions.hex_dd.hex_30.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ONPage
import Definitions.hex_5e.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Jets_NotRunTiesZeroSteps
import Definitions.hex_38.hex_65.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DegreeWeightKappaLePageBound
import Definitions.hex_02.hex_13.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RunWeightsSum
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi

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
namespace GlobalTheory.IndexAssembly
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree
open Formalism.L2.Indef.Tree.OnPage GlobalTheory.RunDepth
variable {D : D7} {L : SizeData₂ D} {Pm : ParameterChoice' D L}
def topDeg (Tp : ParamsT D L Pm) (hK : DV.KapDef D) : ℕ := (Finset.Icc 1 D.R.m).sup fun j => WeightAlgebra.DF (lR Tp hK j)
def SizeRows (Tp : ParamsT D L Pm) (hK : DV.KapDef D) : Prop :=
  L.etaSz * L.sc.b ^ ((4 : ℝ) / 5) ≤ L.sc.w'' D.R.n ∧ 11 ≤ L.sc.x ^ (L.sc.ez / 5) ∧
    2 * Real.pi * (Tp.nWn : ℝ) ≤ (topDeg Tp hK : ℝ) ^ 2 ∧ 10 ≤ Pm.CnW ∧
    L.sc.x ^ (-L.sc.eps) ≤ L.de2 ∧ L.de2 ≤ 1 / (4 * (D.host.Lw : ℝ)) ∧ (∀ i, (D.host.g i : ℝ) ≤ L.sc.b ^ 9) ∧
    Real.log ((D.host.q * D.host.d : ℕ) : ℝ) ≤ D.R.m ∧ (D.R.k : ℝ) * L.sc.b' ≤ L.sc.b ∧ (D.R.N D.R.m : ℝ) ≤ L.sc.X' ∧
    44 ≤ D.R.m ∧ 0 ≤ (D.R.n : ℝ)
def DomPlus (Tp : ParamsT D L Pm) (hK : DV.KapDef D) : Prop :=
  (∀ j, InR D j → WeightAlgebra.DomAt D L j Tp.nWn Tp.CP) ∧ SizeRows Tp hK
section Obj
variable {T : Core D} {EX : ErrX D} {Tp : ParamsT D L Pm} {hK : DV.KapDef D} [StarRing (𝓞 D.host.E)]
  {K : Type} [Field K] [NumberField K] [StarRing K] [Algebra (𝓞 T.Q.c.F) (𝓞 K)]
  [Algebra.IsIntegral (𝓞 T.Q.c.F) (𝓞 K)] [Algebra (𝓞 D.host.E) K]
  {Bs : DefBase K} {Df : DefSide Bs} {S : IndefData Df} {P : Type} [Group P] [Finite P] {c : OnConst}
variable (Tp hK) in

def NumTie (O : OnObj S P c) : Prop :=
  O.rr = (D.R.r : ℝ) ∧ O.T2 = D.host.T2.card ∧ O.Nc = budgetNc D.R L.sc.x L.sc.eps D.host.T2.card ∧
    O.DF = (topDeg Tp hK : ℝ) ∧ O.de2 = L.de2 ∧ O.pde = D.host.pde
variable {O : OnObj S P c} {ι : Bs.J → ℕ}
end Obj
end GlobalTheory.IndexAssembly


