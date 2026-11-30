-- Prove2me | Definitions.hex_6a.hex_f2.Def_Formalism_LocalRingCardinality_DataBu
-- name    : Formalism_LocalRingCardinality_DataBu
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T13:17:17.340598+00:00
-- url     : https://prove2.me/theorems/6af2bf9d-1b50-51a1-aef7-97d40d740502
-- title:
--   Data Bu
-- statement:
--   Definitions and structural lemmas for Data Bu, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataBu.lean

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.BasicNotions
namespace Rows.Data
variable {R : Ranks} (D : Rows.Data R)
def iotaQ (μ : D.Tup) : D.Qsp μ →ₗ[ℂ] D.EE := (D.iota μ).domRestrict (D.Qsp μ)
theorem iotaQ_inj (μ : D.Tup) : Function.Injective (D.iotaQ μ) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  have hxQ : (x : D.Amb μ) ∈ D.V0 μ ⊓ (D.Usp μ)ᗮ := x.2
  have hU : (x : D.Amb μ) ∈ D.Usp μ := ⟨hxQ.1, hx⟩
  have h0 : inner ℂ (x : D.Amb μ) (x : D.Amb μ) = 0 := Submodule.inner_right_of_mem_orthogonal hU hxQ.2
  exact Subtype.ext (inner_self_eq_zero.mp h0)
def sec (μ : D.Tup) : D.EE →ₗ[ℂ] D.Amb μ :=
  (D.Qsp μ).subtype ∘ₗ (LinearEquiv.ofInjective (D.iotaQ μ) (D.iotaQ_inj μ)).symm.toLinearMap ∘ₗ
    ((LinearMap.range (D.iotaQ μ)).orthogonalProjectionOnto : D.EE →L[ℂ] LinearMap.range (D.iotaQ μ)).toLinearMap
end Rows.Data
def Rows.BuDefQ {R : Ranks} (D : Rows.Data R) : Prop :=
  ∀ u (φ : D.Mu u) (x : D.EE), D.Bu u φ x = D.perCol u D.mu0 φ (D.sec D.mu0 x)
def Rows.PerKillsU {R : Ranks} (D : Rows.Data R) : Prop :=
  ∀ u (φ : D.Mu u), ∀ F ∈ D.Usp D.mu0, D.perCol u D.mu0 φ F = 0
def Rows.PeriodIdentityOnDegreeZero {R : Ranks} (D : Rows.Data R) : Prop :=
  ∀ u (φ : D.Mu u), ∀ F ∈ D.V0 D.mu0, D.perCol u D.mu0 φ F = D.Bu u φ (D.iota D.mu0 F)
end Formalism.BasicNotions
end


