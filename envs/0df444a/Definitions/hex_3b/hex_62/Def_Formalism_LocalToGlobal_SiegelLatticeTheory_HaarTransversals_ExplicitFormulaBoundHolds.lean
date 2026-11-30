-- Prove2me | Definitions.hex_3b.hex_62.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ExplicitFormulaBoundHolds
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ExplicitFormulaBoundHolds
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T16:04:25.933235+00:00
-- url     : https://prove2.me/theorems/3b622f74-c481-48e4-b55c-f648b54e6350
-- title:
--   Explicit Formula Bound Holds
-- statement:
--   Definitions and structural lemmas for Explicit Formula Bound Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/ExplicitFormulaBoundHolds.lean

import Definitions.hex_c6.hex_49.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures
import Definitions.hex_d2.hex_7a.Def_Formalism_FlagUnipotentLattices_FinalTr
import Definitions.hex_88.hex_1f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_FoldBound
import Definitions.hex_93.hex_c5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_GgExistsAddCharNeOne
import Definitions.hex_7d.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_RowsDef
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_64.hex_61.Thm_Formalism_MainNotions_OnePlaceEstimates_GapAndSizeRange_toC
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.SG.Count
open MeasureTheory NumberField
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma Formalism.MainNotions.LeviCoordinates Formalism.L2.SG
def toC (B : RowsAut) (b h : ℝ) : CData where
  I := B.I
  b := b
  lam := B.lam
  g := B.g
  g₀ := B.g₀
  e := B.e
  H := B.H
  σ := B.σ
  w := B.w
  Hs := B.Hs
  σs := B.σs
  tens := B.tens
  μf := B.μf
  fund := B.fund
  R := B.R
  Re := B.Re
  h := h
def eta (X : CData) (c : ℝ) : ℝ := Real.exp (-c * (X.I.n : ℝ) * (X.I.f : ℝ) * Real.log (X.I.n : ℝ))
def ProjCuspRows (B : RowsAut) (b h : ℝ) : Prop :=
  (toC B b h).ProjStep ∧ (toC B b h).CountedStep ∧ (toC B b h).CuspStep
section Lat
variable (I : AutInst)
def LatCount : Prop :=
  ∀ x y : I.GA, 0 < LitS.Size.tau1 I x → 0 < LitS.Size.tau1 I y →
    ∀ r : InfinitePlace I.F → ℝ, (∀ v, 0 ≤ r v) → ∀ S : Finset I.GFset,
      (∀ γ ∈ S, (x⁻¹ * (γ : I.GA) * y).2 ∈ I.Kset ∧ ∀ v, cartanDistance (I.ε v) ((x⁻¹ * (γ : I.GA) * y).1 v) ≤ r v) →
      (S.card : ℝ) ≤ (3 * Real.sqrt (I.n : ℝ) / (LitS.Size.tau1 I x * LitS.Size.tau1 I y)) ^ (2 * I.n ^ 2 * I.f) *
        Real.exp (2 * (I.n : ℝ) ^ 2 * ∑ v, r v)
def Om (r : InfinitePlace I.F → ℝ) (K' : Set I.Gf) : Set I.GA :=
  {ω | (∀ v, cartanDistance (I.ε v) (ω.1 v) ≤ r v) ∧ ω.2 ∈ K'}
def COm (r : InfinitePlace I.F → ℝ) : ℝ :=
  (3 * Real.sqrt (I.n : ℝ)) ^ (2 * I.n ^ 2 * I.f) * Real.exp (4 * (I.n : ℝ) ^ 2 * ∑ v, r v)
def MultBound : Prop :=
  ∀ r : InfinitePlace I.F → ℝ, (∀ v, 0 ≤ r v) → ∀ K' : Subgroup I.Gf, (K' : Set I.Gf) ⊆ I.Kset →
    ∀ x : I.GA, 0 < LitS.Size.tau1 I x →
      FoldBound.mult (rr_GF I) (Om I r (K' : Set I.Gf)) x ≤
        ENNReal.ofReal (COm I r / LitS.Size.tau1 I x ^ (4 * I.n ^ 2 * I.f))
def FoldReady : Prop :=
  LocallyCompactSpace I.GA ∧ SecondCountableTopology I.GA ∧ T2Space I.GA ∧ BorelSpace I.GA ∧
    DiscreteTopology (rr_GF I)
end Lat
section DistInv
open Matrix
end DistInv
theorem muA_isHaar (I : AutInst) (μf : Measure I.Gf) [SigmaFinite μf] [μf.IsHaarMeasure] :
    (I.muA μf).IsHaarMeasure := by
  haveI : ∀ v, (Formalism.REAL.muG (I.ε v)).IsHaarMeasure := fun v => by
    unfold Formalism.REAL.muG
    infer_instance
  haveI hpi : (Measure.pi fun v => Formalism.REAL.muG (I.ε v)).IsHaarMeasure := by
    infer_instance
  unfold AutInst.muA
  exact Measure.prod.instIsHaarMeasure _ _
def levelSubgroupOfCharacter {D : Formalism.BasicNotions.D7} (X : HidaSetting.HidaSetting D) (hG : X.LevelSubgroupCharacter) : Subgroup X.B.I.Gf where
  carrier := X.K2
  one_mem' := hG.1
  mul_mem' := fun ha hb => hG.2.1 _ ha _ hb
  inv_mem' := fun ha => hG.2.2.1 _ ha
end Formalism.L2.SG.Count


