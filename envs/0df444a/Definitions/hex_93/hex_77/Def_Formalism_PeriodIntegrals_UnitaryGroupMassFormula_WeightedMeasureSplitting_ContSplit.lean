-- Prove2me | Definitions.hex_93.hex_77.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedMeasureSplitting_ContSplit
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedMeasureSplitting_ContSplit
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T12:26:38.469503+00:00
-- url     : https://prove2.me/theorems/9377c42b-7175-4056-8552-0e8617ae1e4c
-- title:
--   Cont Split
-- statement:
--   Definitions and structural lemmas for Cont Split, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WeightedMeasureSplitting/ContSplit.lean

import Mathlib
import Definitions.hex_99.hex_31.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_MeasCore
import Definitions.hex_c0.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedMeasureSplitting_T2SpaceGeneralLinearGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.UnitaryGroupMassFormula.MeasWCore
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures NumberField IsDedekindDomain MeasureTheory
open scoped TensorProduct
def SplitH : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (r : ℕ) (P : Frame E n r) (T : F),
    IsCMExt F E σ → IsHermND σ J → P.IsStd σ J T →
    ∃ e : (Hsub (Ainf F) σ J P × Hsub (Af F) σ J P) ≃ₜ* Hsub (AF F) σ J P,
      ∀ p, splitA σ J (e p : HA (AF F) σ J) = ((p.1 : HA (Ainf F) σ J), (p.2 : HA (Af F) σ J))
def SplitN : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (r : ℕ) (P : Frame E n r) (T : F),
    IsCMExt F E σ → IsHermND σ J → P.IsStd σ J T →
    ∃ e : (Nsub (Ainf F) σ J P × Nsub (Af F) σ J P) ≃ₜ* Nsub (AF F) σ J P,
      ∀ p, splitA σ J (e p : HA (AF F) σ J) = ((p.1 : HA (Ainf F) σ J), (p.2 : HA (Af F) σ J))
def ContSplit : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsCMExt F E σ → Continuous (splitA σ J)
def SProd : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (r : ℕ) (P : Frame E n r) (T : F),
    IsCMExt F E σ → IsHermND σ J → P.IsStd σ J T →
    ∀ (μNf : Measure (Nsub (Af F) σ J P)) (μHf : Measure (Hsub (Af F) σ J P)),
      μNf.IsHaarMeasure → μHf.IsHaarMeasure →
      ∃ μSf : Measure (Ssub (Af F) σ J P), μSf.IsHaarMeasure ∧
        amb μSf = ((amb μNf).prod (amb μHf)).map (fun p => p.1 * p.2)
end PI.UnitaryGroupMassFormula.MeasWCore


