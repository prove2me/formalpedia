-- Prove2me | Definitions.hex_09.hex_0f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PIndMapA
-- name    : Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PIndMapA
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T09:33:39.883313+00:00
-- url     : https://prove2.me/theorems/090fa37e-843e-57f7-ab5c-029a437d59a2
-- title:
--   PInd Map A
-- statement:
--   Definitions and structural lemmas for PInd Map A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PIndMapA.lean

import Definitions.hex_c4.hex_66.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_TwistedSlicesSquareIntegrable
import Definitions.hex_59.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqOfIsLocCompGL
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
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin
open scoped ContDiff
namespace PositivityTheory.Rg.Rs.InducedTensorMap
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {r s : ℕ}
def cf (a : ℕ) (k : Kinf E a) (g : GL (Fin a) (Af E)) : GA E a := infGL E a (Unitary.toUnits k) * finGL E a g
theorem exists_extOp {a : ℕ} (f : Sm E a →ₗ[ℂ] Sm E a) :
    ∃ T : Module.End ℂ (GA E a → ℂ), ∀ ψ : Sm E a, T ψ.1 = (f ψ).1 := by
  obtain ⟨T, hT⟩ := LinearMap.exists_extend ((Sm E a).subtype ∘ₗ f)
  exact ⟨T, fun ψ => LinearMap.congr_fun hT ψ⟩
def extOp {a : ℕ} (f : Sm E a →ₗ[ℂ] Sm E a) : Module.End ℂ (GA E a → ℂ) := (exists_extOp f).choose
def tensOp (f₁ : Sm E r →ₗ[ℂ] Sm E r) (f₂ : Sm E s →ₗ[ℂ] Sm E s) : Module.End ℂ (GA E r × GA E s → ℂ) where
  toFun F m := extOp f₂ (fun b => extOp f₁ (fun a => F (a, b)) m.1) m.2
  map_add' F G := by
    funext m
    have e : (fun b => extOp f₁ (fun a => (F + G) (a, b)) m.1) =
        (fun b => extOp f₁ (fun a => F (a, b)) m.1) + fun b => extOp f₁ (fun a => G (a, b)) m.1 :=
      funext fun b => congrFun (map_add (extOp f₁) (fun a => F (a, b)) fun a => G (a, b)) m.1
    rw [e, map_add]
    rfl
  map_smul' c F := by
    funext m
    have e : (fun b => extOp f₁ (fun a => (c • F) (a, b)) m.1) = c • fun b => extOp f₁ (fun a => F (a, b)) m.1 :=
      funext fun b => congrFun (map_smul (extOp f₁) c fun a => F (a, b)) m.1
    rw [e, map_smul]
    rfl
end PositivityTheory.Rg.Rs.InducedTensorMap
end


