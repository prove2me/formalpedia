-- Prove2me | Definitions.hex_6a.hex_04.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_NuNeSt
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_NuNeSt
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T13:27:51.391468+00:00
-- url     : https://prove2.me/theorems/6a04b481-6baf-4d98-8365-003103c42914
-- title:
--   Nu Ne St
-- statement:
--   Definitions and structural lemmas for Nu Ne St, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerOrbitVolume/NuNeSt.lean

import Mathlib
import Definitions.hex_76.hex_6d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_FibInfEx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.VolStabSW
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField IsDedekindDomain MeasureTheory PI.VolFromSW
open scoped TensorProduct ENNReal
def ThetaFin : Prop := InCtx fun F E _ _ _ _ _ σ M J a X0 _hT =>
  ∀ μ, IsHaarH F E σ M J μ → ∀ 𝓕, IsFDH F E σ M J μ 𝓕 →
    ∀ φ : (Fin a → Fin M → AF F ⊗[F] E) → ℝ, (∀ X, 0 ≤ φ X) → IsAdm F E (fun X => (φ X : ℂ)) →
      ∫⁻ h in 𝓕, ∑' X : {X : Fin a → Fin M → E | gramE σ J X = gramE σ J X0},
        ENNReal.ofReal (φ (h⁻¹ • ratTup (AF F) (X : Fin a → Fin M → E))) ∂μ < ⊤
def LamEx : Prop := InCtx fun F E _ _ _ _ _ σ M J a X0 _hT =>
  ∀ μ, IsHaarH F E σ M J μ → ∃ (lam : Measure (Fin a → Fin M → AF F ⊗[F] E))
    (μ'' : Measure (stabT (AF F) σ J X0)), μ''.IsHaarMeasure ∧ IsCompatT F E σ M J X0 μ μ'' lam ∧
      ∀ K : Set (Fin a → Fin M → AF F ⊗[F] E), IsCompact K → lam K < ⊤
def FinVolStab : Prop := InCtx fun F E _ _ _ _ _ σ M J _a X0 _hT =>
  ∀ μ'' : Measure (stabT (AF F) σ J X0), μ''.IsHaarMeasure →
    ∀ 𝓕'' : Set (stabT (AF F) σ J X0),
      IsFundamentalDomain (ratIn F E σ M J (stabT (AF F) σ J X0)) 𝓕'' μ'' → μ'' 𝓕'' < ⊤
def InvStab : Prop := InCtx fun F E _ _ _ _ _ σ _M J _a X0 _hT =>
  ∀ μ'' : Measure (stabT (AF F) σ J X0), μ''.IsHaarMeasure → μ''.IsInvInvariant
def AdmCpt : Prop := InCtx fun F E _ _ _ _ _ _σ M _J a _X0 _hT =>
  ∀ φ : (Fin a → Fin M → AF F ⊗[F] E) → ℝ, (∀ X, 0 ≤ φ X) → IsAdm F E (fun X => (φ X : ℂ)) →
    ∃ K : Set (Fin a → Fin M → AF F ⊗[F] E), IsCompact K ∧ ∃ C : ℝ, ∀ X, φ X ≤ C ∧ (X ∉ K → φ X = 0)
end PI.VolStabSW


