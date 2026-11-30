-- Prove2me | Definitions.hex_74.hex_3c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_LGDefs
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_LGDefs
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T12:28:57.619351+00:00
-- url     : https://prove2.me/theorems/743cd6de-d398-5109-a43b-437533e14c59
-- title:
--   LGDefs
-- statement:
--   Definitions and structural lemmas for LGDefs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountNonIntegrality/LGDefs.lean

import Mathlib
import Definitions.hex_34.hex_96.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_RingInverseMulEquiv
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
namespace PI.CntNotIntW
open NumberField IsDedekindDomain Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Classical ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def TrDual : Prop :=
  ∀ (D : Formalism.BasicNotions.D7) (δ : ∀ p : PlF D, (D.s.atP p).Fp) (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep),
    (∀ p, Agree δ M p) → ∀ (p : PlF D), ∀ c ∈ 𝒪[(D.s.atP p).Fp],
      haveI : Fact (Loc.resChar p).Prime := (D.s.atP p).ellPrime
      ‖Algebra.trace ℚ_[Loc.resChar p] (D.s.atP p).Fp (c * (δ p)⁻¹)‖ ≤ 1
def DualApprox : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p : HeightOneSpectrum (𝓞 K)) [Fact (Loc.resChar p).Prime]
    (Fp : Type) [Field Fp] [ValuativeRel Fp] [TopologicalSpace Fp] [IsNonarchimedeanLocalField Fp]
    [Algebra ℚ_[Loc.resChar p] Fp], Continuous (algebraMap ℚ_[Loc.resChar p] Fp) →
    FiniteDimensional ℚ_[Loc.resChar p] Fp → ∀ (ι : K →+* Fp), DenseRange ι →
    (∀ x y : K, (ι x ≤ᵥ ι y) ↔ p.valuation K x ≤ p.valuation K y) →
    ∀ z : Fp, (∀ c ∈ 𝒪[Fp], ‖Algebra.trace ℚ_[Loc.resChar p] Fp (c * z)‖ ≤ 1) →
    ∀ k : ℕ, ∃ t : K, (∀ a : 𝓞 K, ∃ n : ℤ, Algebra.trace ℚ K (t * a) = n) ∧
      ∃ μ ∈ 𝒪[Fp], ι t = z + ((Loc.resChar p : ℕ) : Fp) ^ k * μ
def LocDiff : Prop :=
  ∀ (D : Formalism.BasicNotions.D7) (δ : ∀ p : PlF D, (D.s.atP p).Fp) (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep),
    (∀ p, Agree δ M p) → ∀ (p : PlF D), ∃ t : D.host.F,
      (∀ a : 𝓞 D.host.F, ∃ n : ℤ, Algebra.trace ℚ D.host.F (t * a) = n) ∧
      δ p * (D.s.atP p).ιF t ≠ 0 ∧ δ p * (D.s.atP p).ιF t ∈ 𝒪[(D.s.atP p).Fp] ∧ (δ p * (D.s.atP p).ιF t)⁻¹ ∈ 𝒪[(D.s.atP p).Fp]
def PowSmall : Prop :=
  ∀ (Fp : Type) [Field Fp] [ValuativeRel Fp] [TopologicalSpace Fp] [IsNonarchimedeanLocalField Fp] (x y : Fp),
    valuation Fp y < 1 → ∃ k : ℕ, valuation Fp (y ^ k * x) < 1
def DualPow : Prop :=
  ∀ (D : Formalism.BasicNotions.D7) (t : D.host.F), (∀ a : 𝓞 D.host.F, ∃ n : ℤ, Algebra.trace ℚ D.host.F (t * a) = n) →
    ∀ m : ℕ, ((t : D.host.E) ^ m) ∈
      ((ddS D) ^ (-(m : ℤ)) : FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E)
end PI.CntNotIntW


