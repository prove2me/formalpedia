-- Prove2me | Definitions.hex_1c.hex_6c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DepthZeroCuspidal_IsLevelOne
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_DepthZeroCuspidal_IsLevelOne
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T05:59:18.004112+00:00
-- url     : https://prove2.me/theorems/1c6ca521-6142-568a-b02f-02747eebc08d
-- title:
--   Is Level One
-- statement:
--   Definitions and structural lemmas for Is Level One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/DepthZeroCuspidal/IsLevelOne.lean

import Mathlib
import Definitions.hex_bd.hex_2c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroCuspidalLL_1bce63c678141676
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_6f.hex_96.Thm_GlobalTheory_SmGL_isSmoothChar_of_isUnram

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.Whittaker
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace PositivityTheory.LocalParametersCuspidal.DepthZeroGlueing
section Local
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
def IsLevelOne (ψ : AddChar k Circle) : Prop := ∃ c : kˣ, HasConductor ψ c ∧ ord k c = 1
def PTau {m : ℕ} (ψ' : AddChar k Circle) (τ : IrrRep (GL (Fin m) k)) : Prop :=
  (∃ ω : kˣ →* ℂˣ, HasCentralChar τ.ρ ω) ∧
    ∃ v' ∈ fixed τ.ρ (KOne k (Fin m)), ∃ l' : Module.Dual ℂ τ.V, IsFunctional ψ' τ.ρ l' ∧ l' v' ≠ 0
end Local
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
def unrPar (a : Weil h →* (w.adicCompletion E)ˣ) (ha : IsLocalArtin h a)
    (μ : {μ : (w.adicCompletion E)ˣ →* ℂˣ // IsUnram μ}) : WD h :=
  WD.lpOfChar h (μ.1.comp a) (ha.smooth (isSmoothChar_of_isUnram μ.2))
end PositivityTheory.LocalParametersCuspidal.DepthZeroGlueing
end


