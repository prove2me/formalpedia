-- Prove2me | Definitions.hex_6b.hex_2e.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnipotentBounds_UnipBLeDerUnipOne
-- name    : Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnipotentBounds_UnipBLeDerUnipOne
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T07:33:22.7049+00:00
-- url     : https://prove2.me/theorems/6b2e47e3-e83f-5705-b8a3-89950e6d6532
-- title:
--   Unip BLe Der Unip One
-- statement:
--   Definitions and structural lemmas for Unip BLe Der Unip One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnipotentBounds/UnipBLeDerUnipOne.lean

import Definitions.hex_e6.hex_ed.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_StepForm
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir GlobalTheory.LocGL
namespace PositivityTheory.RgUd.Form.Asm
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
def stab {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) (v : V) : Subgroup G where
  carrier := {g | ρ g v = v}
  mul_mem' {a b} ha hb := by
    show ρ (a * b) v = v
    rw [map_mul, Module.End.mul_apply, hb, ha]
  one_mem' := by show ρ 1 v = v; rw [map_one, Module.End.one_apply]
  inv_mem' {a} ha := by
    show ρ a⁻¹ v = v
    conv_lhs => rw [← ha]
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
section Desc
variable (ψ : AddChar k Circle) {N : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  (π : Representation ℂ (GL (Fin N) k) V)
def Lvl (m : ℕ) (hm : m + 1 ≤ N) (B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) : Prop :=
  IsPsd B ∧ Kills ψ π (m + 1) B ∧ MirEq π m hm ((N : ℝ) - m - 1) B ∧
    (∀ v, B v v = 0 → v ∈ twKer π (unipB k (Fin N)) (whitChar ψ N)) ∧
    ∀ m₂ : ℕ, m + 1 ≤ m₂ → m₂ < N → ∀ z : kˣ, nabs k z < 1 → ∀ v,
      Summable fun i : ℕ => (nabs k z ^ (i * m₂ * (N - m₂ - 1)))⁻¹ *
        (B (π (aDiag k N m₂ (z ^ i)) v) (π (aDiag k N m₂ (z ^ i)) v)).re
variable (hψc : Continuous ψ) (hψ1 : ψ ≠ 1)
include hψc hψ1
end Desc
end PositivityTheory.RgUd.Form.Asm


