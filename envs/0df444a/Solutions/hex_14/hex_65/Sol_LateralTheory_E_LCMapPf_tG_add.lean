-- Prove2me | solution 1 for LateralTheory.E.LCMapPf.tG_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:03:03.87269+00:00
-- url     : https://prove2.me/submissions/2d131c4b-0734-4b26-b28d-9a3c46f8f46c

import Definitions.hex_83.hex_53.Def_Development_EtaleCohomology_EtaleSheaves_LocallyConstantH0
import Definitions.hex_15.hex_24.Def_Development_EtaleCohomology_EtaleSheaves_LCMapPf
import Theorems.hex_8d.hex_8b.Thm_LateralTheory_E_LCMapPf_res_add
import Theorems.hex_c5.hex_eb.Thm_LateralTheory_E_LCMapPf_tG_spec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E1Cut LateralTheory.E.LocallyConstantH0
open LateralTheory LateralTheory.E LateralTheory.E.LCMapPf
namespace LateralTheory.E.LCMapPf
theorem _root_.solution (hG : LCGlue) (hS : LCSep) {q : ℕ} (i : ℤ) {B : Type} [CommRing B] (ζ : Prim q B)
    (φ ψ : LocallyConstant (PrimeSpectrum B) (ZMod q)) : tG hG i ζ (φ + ψ) = tG hG i ζ φ + tG hG i ζ ψ := by
  let χ : LocallyConstant (PrimeSpectrum B) (ZMod q × ZMod q) :=
    ⟨fun x => (φ x, ψ x), IsLocallyConstant.comp₂ φ.2 ψ.2 Prod.mk⟩
  refine hS (ZMod q) (tw q i) B _ χ _ _ ?_
  intro V g c hc
  have h1 : ∀ v : V, φ (g.base v) = c.1 := fun v => congrArg Prod.fst (hc v)
  have h2 : ∀ v : V, ψ (g.base v) = c.2 := fun v => congrArg Prod.snd (hc v)
  have h3 : ∀ v : V, (φ + ψ) (g.base v) = c.1 + c.2 := fun v => by
    show φ (g.base v) + ψ (g.base v) = _
    rw [h1, h2]
  rw [tG_spec hG i ζ _ V g _ h3, res_add, tG_spec hG i ζ _ V g _ h1, tG_spec hG i ζ _ V g _ h2, ← res_add]
  congr 1
  unfold sG
  rw [← add_smul]
  rfl
end LateralTheory.E.LCMapPf
