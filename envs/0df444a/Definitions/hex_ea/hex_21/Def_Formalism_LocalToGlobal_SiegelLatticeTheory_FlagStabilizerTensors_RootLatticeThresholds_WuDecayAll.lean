-- Prove2me | Definitions.hex_ea.hex_21.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_WuDecayAll
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_WuDecayAll
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T11:18:30.326243+00:00
-- url     : https://prove2.me/theorems/ea214d37-ad39-51ba-b4ff-e72efbafa945
-- title:
--   Wu Decay All
-- statement:
--   Definitions and structural lemmas for Wu Decay All, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/WuDecayAll.lean

import Mathlib
import Definitions.hex_c0.hex_40.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ConcreteSettingExists
import Definitions.hex_b7.hex_dd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WuDecayPf
import Definitions.hex_67.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SettingBlocks
import Definitions.hex_93.hex_c5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_GgExistsAddCharNeOne
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_91.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_NumericSettingWithGapSatisfiable
import Definitions.hex_9e.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_TensInt
import Definitions.hex_74.hex_1b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHDef
import Definitions.hex_cc.hex_64.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LocWSOf
import Definitions.hex_3c.hex_6c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_QuotRaw
import Definitions.hex_c0.hex_08.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LintegralFinProd
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.WuDecay
open scoped InnerProductSpace ENNReal NNReal
open Matrix
set_option linter.unusedVariables false
namespace Formalism.L2.SG.Pf
def WuDecayOfGap : Prop :=
  ∀ D : D7, Formalism.L2.SG.ConcreteSettingExists.GapHyp D → ∀ X : HidaSetting D,
    WuDecay X ∧ Integrable X.ph (Formalism.L2.SG.ProjRows.muInf X.B.I)
end Formalism.L2.SG.Pf
namespace Formalism.L2.SG.Pf.WuDec
open Formalism.L2.SG.SplitPrimeNormLemmas Formalism.L2.SG.WuDecayPf
theorem dimS (D : D7) : 2 * D.R.rS + D.R.k + 1 = D.R.r := dimS_eq D.R
variable {D : D7} (X : HidaSetting D)
theorem hdim : X.B.I.n = 2 * D.R.rS + D.R.k + 1 := X.n_eq.trans (dimS D).symm
section InSGroup
variable {n r : ℕ} (e : Fin r → Fin n → ℂ) (z : Fin n → ℂ)
variable {e z}
end InSGroup
section Loc
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
def Sloc (v : InfinitePlace X.B.I.F) : Set (Formalism.REAL.UJ (X.B.I.ε v)) :=
  {s | InS (fun a => rv X.B.I v (X.eR a)) (rv X.B.I v (X.zR u)) (uMat s)}
def Nloc (v : InfinitePlace X.B.I.F) : Set (Formalism.REAL.UJ (X.B.I.ε v)) :=
  {s | InN (X.B.I.ε v) (fun a => rv X.B.I v (X.eR a)) (rv X.B.I v (X.zR u)) (uMat s)}
def Hloc (v : InfinitePlace X.B.I.F) : Set (Formalism.REAL.UJ (X.B.I.ε v)) :=
  {s | ∀ y ∈ Set.range X.eR ∪ Set.range X.fR ∪ {X.zR u}, uMat s *ᵥ rv X.B.I v y = rv X.B.I v y}
def nuLocX (v : InfinitePlace X.B.I.F) (x : Formalism.REAL.UJ (X.B.I.ε v)) : ℝ :=
  ⨅ t : Sloc X u v, opn (uMat ((t : Formalism.REAL.UJ (X.B.I.ε v)) * x))
end Loc
section Glob
open Classical
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
def single (v : InfinitePlace X.B.I.F) (s : Formalism.REAL.UJ (X.B.I.ε v)) : X.B.I.Ginf :=
  Function.update (1 : X.B.I.Ginf) v s
end Glob
section Steps
open Classical
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
def NHloc (v : InfinitePlace X.B.I.F) : Set (Formalism.REAL.UJ (X.B.I.ε v)) :=
  {s | ∃ m ∈ Nloc X u v, ∃ h ∈ Hloc X u v, s = m * h}
def QuotWit (μS νl : ∀ v, Measure (Formalism.REAL.UJ (X.B.I.ε v))) (C : ℝ≥0∞) : Prop :=
  C ≠ 0 ∧ C ≠ ⊤ ∧
    (∀ v, (SigmaFinite (μS v) ∧ μS v ≠ 0 ∧ μS v (NHloc X u v)ᶜ = 0 ∧
        ∀ s ∈ NHloc X u v, (μS v).map (fun x => s * x) = μS v) ∧
      ∀ F : Formalism.REAL.UJ (X.B.I.ε v) → ℝ≥0∞, Measurable F →
        ∫⁻ x, F x ∂(Formalism.REAL.muG (X.B.I.ε v)) = ∫⁻ x, (∫⁻ s, F (s * x) ∂(μS v)) ∂(νl v)) ∧
    ∀ F : ∀ v, Formalism.REAL.UJ (X.B.I.ε v) → ℝ≥0∞, (∀ v, Measurable (F v)) →
      (∀ v, ∀ m ∈ Nloc X u v, ∀ h ∈ Hloc X u v, ∀ x, F v (m * h * x) = F v x) →
      ∫⁻ x, ∏ v, F v (x v) ∂(X.nuQ u) = C * ∏ v, ∫⁻ y, F v y ∂(νl v)
def QuotProdX : Prop := ∃ μS νl C, QuotWit X u μS νl C
def LocDecayX (νl : ∀ v, Measure (Formalism.REAL.UJ (X.B.I.ε v))) : Prop :=
  ∀ v, (∫⁻ x, ‖X.Wloc u v x‖ₑ * ENNReal.ofReal (nuLocX X u v x ^ N1 X) ∂(νl v) < ⊤) ∧
    ∃ (α : Formalism.REAL.UJ (X.B.I.ε v) → ℂ) (Ω : Set (Formalism.REAL.UJ (X.B.I.ε v))) (a : ℝ), IsCompact Ω ∧ 1 ∈ Ω ∧
      Measurable α ∧ (∀ y, α y ≠ 0 → y ∈ Ω) ∧ (∀ y, ‖α y‖ ≤ a) ∧
      ∀ x, Integrable (fun g => α g • X.Wloc u v (x * g)) (Formalism.REAL.muG (X.B.I.ε v)) ∧
        ∫ g, α g • X.Wloc u v (x * g) ∂(Formalism.REAL.muG (X.B.I.ε v)) = X.Wloc u v x
end Steps
def QuotAll : Prop := ∀ (D : D7) (X : HidaSetting D) (u : D.what₂.Word), QuotProdX X u
def LocDecayStep : Prop :=
  ∀ (D : D7), Formalism.L2.SG.ConcreteSettingExists.GapHyp D → ∀ (X : HidaSetting D) (u : D.what₂.Word)
    (μS νl : ∀ v, Measure (Formalism.REAL.UJ (X.B.I.ε v))) (C : ℝ≥0∞), QuotWit X u μS νl C → LocDecayX X u νl
section Assembly
open Classical
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
def Fw (v : InfinitePlace X.B.I.F) (y : Formalism.REAL.UJ (X.B.I.ε v)) : ℝ≥0∞ :=
  ‖X.Wloc u v y‖ₑ * ENNReal.ofReal (nuLocX X u v y ^ N1 X)
end Assembly
section LocalL2Isometry
open Classical
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
end LocalL2Isometry
section LocEq
open Classical
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
def psiV (v : InfinitePlace X.B.I.F) (g : Matrix (Fin X.B.I.n) (Fin X.B.I.n) ℂ) : ℂ :=
  psiR (X.B.I.ε v) X.B.g (fun a => rv X.B.I v (X.eR a)) (fun a => rv X.B.I v (X.fR a)) (rv X.B.I v (X.zR u)) g
end LocEq
section LocCut
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
def LocReprodW (v : InfinitePlace X.B.I.F) (W : Formalism.REAL.UJ (X.B.I.ε v) → X.Vloc u v) : Prop :=
  ∀ x, Integrable (fun g => Formalism.L2.SG.ProjRows.phLoc (X.B.σ v) (X.B.w v) (X.dv v) g • W (x * g))
      (Formalism.REAL.muG (X.B.I.ε v)) ∧
    ∫ g, Formalism.L2.SG.ProjRows.phLoc (X.B.σ v) (X.B.w v) (X.dv v) g • W (x * g) ∂(Formalism.REAL.muG (X.B.I.ε v)) = W x
def LocEquivW (v : InfinitePlace X.B.I.F) (W : Formalism.REAL.UJ (X.B.I.ε v) → X.Vloc u v) : Prop :=
  ∀ m ∈ Nloc X u v, ∀ h ∈ Hloc X u v, ∀ x,
    W (m * h * x) = psiV X u v (uMat (m * h)) • X.piLoc u v (matW X.B.I (X.wfr u v) v (single X v h)) (W x)
def LocConcl (v : InfinitePlace X.B.I.F) (νv : Measure (Formalism.REAL.UJ (X.B.I.ε v))) (W : Formalism.REAL.UJ (X.B.I.ε v) → X.Vloc u v) : Prop :=
  (∫⁻ x, ‖W x‖ₑ * ENNReal.ofReal (nuLocX X u v x ^ N1 X) ∂νv < ⊤) ∧
    ∃ (α : Formalism.REAL.UJ (X.B.I.ε v) → ℂ) (Ω : Set (Formalism.REAL.UJ (X.B.I.ε v))) (a : ℝ), IsCompact Ω ∧ 1 ∈ Ω ∧
      Measurable α ∧ (∀ y, α y ≠ 0 → y ∈ Ω) ∧ (∀ y, ‖α y‖ ≤ a) ∧
      ∀ x, Integrable (fun g => α g • W (x * g)) (Formalism.REAL.muG (X.B.I.ε v)) ∧
        ∫ g, α g • W (x * g) ∂(Formalism.REAL.muG (X.B.I.ε v)) = W x
end LocCut
def LocReprodStep : Prop :=
  ∀ (D : D7), Formalism.L2.SG.ConcreteSettingExists.GapHyp D → ∀ (X : HidaSetting D) (u : D.what₂.Word)
    (μS νl : ∀ v, Measure (Formalism.REAL.UJ (X.B.I.ε v))) (C : ℝ≥0∞), QuotWit X u μS νl C →
      ∀ v, LocReprodW X u v (X.Wloc u v)
def LocUniqStep : Prop :=
  BesselNVGap → CoefWeightedLoc → WlocExists → Formalism.L2.SG.LocWSOf.BesselOfW → Formalism.L2.SG.LitS.BesselMultOne →
    ∀ (D : D7), Formalism.L2.SG.ConcreteSettingExists.GapHyp D → ∀ (X : HidaSetting D) (u : D.what₂.Word)
      (μS νl : ∀ v, Measure (Formalism.REAL.UJ (X.B.I.ε v))) (C : ℝ≥0∞), QuotWit X u μS νl C →
      ∀ v (W : Formalism.REAL.UJ (X.B.I.ε v) → X.Vloc u v), Continuous W → LocEquivW X u v W → LocReprodW X u v W →
        ∫⁻ y, ‖W y‖ₑ ^ 2 ∂(νl v) ≠ 0 → ∫⁻ y, ‖W y‖ₑ ^ 2 ∂(νl v) ≠ ⊤ → LocConcl X u v (νl v) W
section QuotInst
open Formalism.L2.SG.Pf.WFL
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
end QuotInst
section Tens2
variable {ι : Type} [Fintype ι] {V : ι → Type} [∀ v, NormedAddCommGroup (V v)] [∀ v, InnerProductSpace ℂ (V v)]
  {Vπ : Type} [NormedAddCommGroup Vπ] [InnerProductSpace ℂ Vπ] {tens : (∀ v, V v) → Vπ}
end Tens2
section Scalar
open Classical
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
abbrev Pv (v : InfinitePlace X.B.I.F) : Formalism.REAL.UJ (X.B.I.ε v) → ℂ :=
  Formalism.L2.SG.ProjRows.phLoc (X.B.σ v) (X.B.w v) (X.dv v)
def Gl (x : X.B.I.Ginf) (v : InfinitePlace X.B.I.F) (t : Formalism.REAL.UJ (X.B.I.ε v)) : X.Vloc u v :=
  Pv X v t • X.Wloc u v (x v * t)
end Scalar
def LocScalarStep : Prop :=
  ∀ (D : D7), Formalism.L2.SG.ConcreteSettingExists.GapHyp D → ∀ (X : HidaSetting D) (u : D.what₂.Word)
    (μS νl : ∀ v, Measure (Formalism.REAL.UJ (X.B.I.ε v))) (C : ℝ≥0∞), QuotWit X u μS νl C →
      ∀ (v : InfinitePlace X.B.I.F) (c : ℂ), c ≠ 0 →
        (∀ xv : Formalism.REAL.UJ (X.B.I.ε v),
          Integrable (fun g => Pv X v g • X.Wloc u v (xv * g)) (Formalism.REAL.muG (X.B.I.ε v)) ∧
          ∫ g, Pv X v g • X.Wloc u v (xv * g) ∂(Formalism.REAL.muG (X.B.I.ε v)) = c • X.Wloc u v xv) → c = 1
end Formalism.L2.SG.Pf.WuDec
namespace Formalism.L2.SG.Pf
open Formalism.L2.SG.SplitPrimeNormLemmas Formalism.L2.SG.Pf.WuDec
end Formalism.L2.SG.Pf


