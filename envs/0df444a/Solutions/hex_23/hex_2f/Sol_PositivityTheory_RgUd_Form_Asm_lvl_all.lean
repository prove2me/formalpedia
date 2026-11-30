-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.Asm.lvl_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:06:21.700456+00:00
-- url     : https://prove2.me/submissions/9d277fb3-a067-4b7c-995f-38c1436c6f11

import Definitions.hex_e6.hex_ed.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_StepForm
import Definitions.hex_6b.hex_2e.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnipotentBounds_UnipBLeDerUnipOne
import Theorems.hex_0d.hex_85.Thm_PositivityTheory_RgUd_Form_Asm_lvl_top
import Theorems.hex_0a.hex_6a.Thm_PositivityTheory_RgUd_Form_Asm_lvl_step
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
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.Asm
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable (ψ : AddChar k Circle) {N : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  (π : Representation ℂ (GL (Fin N) k) V)
variable (hψc : Continuous ψ) (hψ1 : ψ ≠ 1)
include hψc hψ1
namespace PositivityTheory.RgUd.Form.Asm
theorem _root_.solution (hS : StepForm k) (hsm : IsSmooth π) (B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ)
    (hh : ∀ v w, B w v = starRingEnd ℂ (B v w)) (hp : ∀ v, v ≠ 0 → 0 < (B v v).re)
    (hi : ∀ g v w, B (π g v) (π g w) = B v w) :
    ∀ d m (hm : m + 1 ≤ N), m + 1 + d = N → ∃ B', Lvl ψ π m hm B' := by
  intro d
  induction d with
  | zero => exact fun m hm hd => ⟨B, lvl_top ψ π B hh hp hi m hm (by omega)⟩
  | succ d ih =>
    intro m hm hd
    obtain ⟨B₁, hB₁⟩ := ih (m + 1) (by omega) (by omega)
    exact lvl_step ψ π hψc hψ1 hS hsm m (by omega) B₁ hB₁
end PositivityTheory.RgUd.Form.Asm
