-- Prove2me | Definitions.hex_65.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_GrpDens
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_GrpDens
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T02:26:47.552494+00:00
-- url     : https://prove2.me/theorems/65c6c018-bdbc-5abb-a811-bb215f5c94f2
-- title:
--   Grp Dens
-- statement:
--   Definitions and structural lemmas for Grp Dens, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/GrpDens.lean

import Mathlib
import Definitions.hex_ad.hex_82.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_GrpInj
import Definitions.hex_8e.hex_31.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_JacOneOfCharts
import Definitions.hex_4a.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PiDens
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.AprimeInfW
open MeasureTheory Topology Filter Metric Set Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
  Formalism.L2.SG.Sub Formalism.L2.SG.TypedSets Formalism.L2.SG.Pf.NcReal
open scoped TensorProduct Matrix
def phi0 {D : D7} (X : HidaSetting D) {ι η : Type}
    (L : EuclideanSpace ℝ ι →ₗ[ℝ] (NumberField.InfinitePlace X.B.I.F → Matrix (Fin X.B.I.n) (Fin X.B.I.n) ℂ))
    (L₁ : EuclideanSpace ℝ η →ₗ[ℝ] (NumberField.InfinitePlace X.B.I.F → Matrix (Fin X.B.I.n) (Fin X.B.I.n) ℂ))
    (p : EuclideanSpace ℝ ι × EuclideanSpace ℝ η) : X.B.I.Ginf :=
  (fun v => expU (X.B.I.ε v) (L p.1 v)) * (fun v => expU (X.B.I.ε v) (L₁ p.2 v))
def GinfDens : Prop := ∀ {D : D7} (X : HidaSetting D) (u' : D.what₂.Word) hb c S {ι η : Type} [Fintype ι] [Fintype η] L L₁,
    @StdCtx D X u' hb c S ι η _ _ L L₁ → ∃ r : ℝ, 0 < r ∧ ∃ d : EuclideanSpace ℝ ι × EuclideanSpace ℝ η → ℝ,
      ContinuousAt d 0 ∧ d 0 = Formalism.MainNotions.S.AutInst.gaugeU X.B.I ∧
      ∀ A ⊆ ball (0 : EuclideanSpace ℝ ι × EuclideanSpace ℝ η) r, MeasurableSet A →
        MeasurableSet (phi0 X L L₁ '' A) ∧
        Formalism.L2.SG.ProjRows.muInf X.B.I (phi0 X L L₁ '' A) = ∫⁻ p in A, ENNReal.ofReal (d p)
def PlaceCharts : Prop := ∀ {D : D7} (X : HidaSetting D) (u' : D.what₂.Word) hb c S {ι η : Type} [Fintype ι] [Fintype η]
    L L₁, @StdCtx D X u' hb c S ι η _ _ L L₁ →
    ∃ (α β : NumberField.InfinitePlace X.B.I.F → Type) (_ : ∀ v, Fintype (α v)) (_ : ∀ v, Fintype (β v))
      (Φ : ∀ v, EuclideanSpace ℝ (α v) × EuclideanSpace ℝ (β v) → Formalism.REAL.UJ (X.B.I.ε v))
      (Dv : ∀ v, EuclideanSpace ℝ (α v) × EuclideanSpace ℝ (β v) → ℝ)
      (U : ∀ v, Set (EuclideanSpace ℝ (α v) × EuclideanSpace ℝ (β v)))
      (T : (EuclideanSpace ℝ ι × EuclideanSpace ℝ η) ≃ᵐ (∀ v, EuclideanSpace ℝ (α v) × EuclideanSpace ℝ (β v)))
      (r : ℝ),
      (∀ v, MeasurableSet (U v)) ∧ (∀ v, Continuous (Φ v)) ∧ (∀ v, Set.InjOn (Φ v) (U v)) ∧
      (∀ v, Measurable (Dv v)) ∧ (∀ v z, 0 ≤ Dv v z) ∧
      (∀ v, ∀ A ⊆ U v, MeasurableSet A →
        Formalism.REAL.muG (X.B.I.ε v) (Φ v '' A) = ∫⁻ z in A, ENNReal.ofReal (Dv v z)) ∧
      MeasurePreserving T volume (Measure.pi fun v => volume) ∧ Continuous T ∧ 0 < r ∧
      (∀ p ∈ ball (0 : EuclideanSpace ℝ ι × EuclideanSpace ℝ η) r, T p ∈ Set.univ.pi U) ∧
      (∀ p ∈ ball (0 : EuclideanSpace ℝ ι × EuclideanSpace ℝ η) r, phi0 X L L₁ p = fun v => Φ v (T p v)) ∧
      ContinuousAt (fun z : ∀ v, EuclideanSpace ℝ (α v) × EuclideanSpace ℝ (β v) => ∏ v, Dv v (z v)) (T 0) ∧
      ∏ v, Dv v (T 0 v) = Formalism.MainNotions.S.AutInst.gaugeU X.B.I
end PI.AprimeInfW


