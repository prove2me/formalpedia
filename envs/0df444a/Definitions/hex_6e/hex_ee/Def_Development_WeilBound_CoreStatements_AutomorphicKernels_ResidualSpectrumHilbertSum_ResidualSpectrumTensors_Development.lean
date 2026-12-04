-- Prove2me | Definitions.hex_6e.hex_ee.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_ResidualSpectrumHilbertSum_ResidualSpectrumTensors_Development
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_ResidualSpectrumHilbertSum_ResidualSpectrumTensors_Development
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T16:20:00.707667+00:00
-- url     : https://prove2.me/theorems/6eeee20e-b33e-52b8-814e-d9793af47684
-- title:
--   Development
-- statement:
--   Definitions and structural lemmas for Development, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/ResidualSpectrumHilbertSum/ResidualSpectrumTensors/Development.lean

import Mathlib
import Definitions.hex_c1.hex_f6.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ResidualSpectrumHilbertSum_504027dc9ffc046e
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
open NumberField IsDedekindDomain MeasureTheory Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CuspRep.CuspidalL2GL
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace PositivityTheory.RSHS
variable (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (N : ℕ)
def Clause1 : Prop :=
  ∃ J : (a : ℕ) → CuspSub E a → ℕ → Submodule ℂ (Sm E N),
    (∀ (a d : ℕ) (π : CuspSub E a), d * a = N → π.IsUnitary → IsNormalised π →
      IsDiscrete (J a π d) ∧ IsSpehOf (J a π d) π d) ∧
    ∀ (μ : Measure (GA E N)) [μ.IsHaarMeasure] (V : Submodule ℂ (Sm E N)), IsDiscrete V →
      classes V μ ≤ (classes (⨆ (a : ℕ) (d : ℕ) (π : CuspSub E a)
        (_ : d * a = N ∧ π.IsUnitary ∧ IsNormalised π), J a π d) μ).topologicalClosure
def Clause2 : Prop :=
  ∀ V V' : Submodule ℂ (Sm E N), IsDiscrete V → IsDiscrete V' → ∀ (a d : ℕ) (π : CuspSub E a),
    π.IsUnitary → IsNormalised π → IsSpehOf V π d → IsSpehOf V' π d → IsIsoGL V V'
def Clause3 : Prop :=
  ∀ V : Submodule ℂ (Sm E N), IsDiscrete V → ∀ (a d : ℕ) (π : CuspSub E a),
    π.IsUnitary → IsNormalised π → IsSpehOf V π d → ∀ w σ σ', π.IsLocComp w σ → IsLocCompGL V w σ' →
      GlobalTheory.LocGL.IsSpeh (GlobalTheory.LocGL.IrrGL.of σ.ρ σ.smooth σ.irred) d σ'.ρ
def Core : Prop :=
  ∃ J : (a : ℕ) → CuspSub E a → ℕ → Submodule ℂ (Sm E N),
    (∀ (a d : ℕ) (π : CuspSub E a), d * a = N → 2 ≤ d → π.IsUnitary → IsNormalised π →
      IsDiscrete (J a π d) ∧ IsSpehOf (J a π d) π d) ∧
    ∀ (μ : Measure (GA E N)) [μ.IsHaarMeasure] (V : Submodule ℂ (Sm E N)), IsDiscrete V →
      classes V μ ≤ (classes ((⨆ (π : CuspSub E N) (_ : π.IsUnitary ∧ IsNormalised π), π.V) ⊔
        ⨆ (a : ℕ) (d : ℕ) (π : CuspSub E a)
          (_ : d * a = N ∧ 2 ≤ d ∧ π.IsUnitary ∧ IsNormalised π), J a π d) μ).topologicalClosure
def CuspDiscrete : Prop :=
  ∀ π : CuspSub E N, π.IsUnitary → IsNormalised π → IsDiscrete π.V
end PositivityTheory.RSHS
end


