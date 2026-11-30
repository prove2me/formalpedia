-- Prove2me | solution 1 for LateralTheory.E.LCMapPf.LCMap_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:07:18.235039+00:00
-- url     : https://prove2.me/submissions/17696567-51c5-4421-bc55-4eabdadfe664

import Definitions.hex_83.hex_53.Def_Development_EtaleCohomology_EtaleSheaves_LocallyConstantH0
import Definitions.hex_15.hex_24.Def_Development_EtaleCohomology_EtaleSheaves_LCMapPf
import Theorems.hex_e7.hex_57.Thm_LateralTheory_E_LCMapPf_nsmul_val
import Theorems.hex_fc.hex_9c.Thm_LateralTheory_E_LCMapPf_res_smul
import Theorems.hex_1d.hex_33.Thm_LateralTheory_E_LCMapPf_res_comp
import Theorems.hex_07.hex_b5.Thm_LateralTheory_E_LCMapPf_res_id
import Theorems.hex_c5.hex_eb.Thm_LateralTheory_E_LCMapPf_tG_spec
import Theorems.hex_14.hex_65.Thm_LateralTheory_E_LCMapPf_tG_add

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
theorem _root_.solution (hT : TwNat) (hS : LCSep) (hG : LCGlue) : LCMap := by
  intro q _ i
  refine ⟨fun B _ ζ => AddMonoidHom.mk' (tG hG i ζ) (tG_add hG hS i ζ), ?_, ?_⟩
  · intro B C _ _ f ζ φ
    change Sec.res _ (tG hG i ζ φ) = tG hG i (ζ.map f) (lcMap f φ)
    refine hS (ZMod q) (tw q i) C _ (lcMap f φ) _ _ ?_
    intro V g c hc
    have hc' : ∀ v : V, φ ((g ≫ Spec.map (CommRingCat.ofHom f)).base v) = c := fun v => by
      exact hc v
    rw [← res_comp, tG_spec hG i ζ φ V _ c hc', tG_spec hG i (ζ.map f) _ V g c hc]
    unfold sG
    rw [res_smul, res_smul, hT, hT]
    have hP : Prim.map (g ≫ Spec.map (CommRingCat.ofHom f)).appTop.hom (gam ζ) = Prim.map g.appTop.hom (gam (ζ.map f)) := by
      apply Subtype.ext
      change (g ≫ Spec.map (CommRingCat.ofHom f)).appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom ζ.1) =
        g.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of C)).inv.hom (f ζ.1))
      have hn := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom f)
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
      congr 1
      rw [← CommRingCat.comp_apply, ← hn]
      rfl
    rw [hP]
  · intro B _ ζ c
    change tG hG i ζ _ = _
    have h := tG_spec hG i ζ (LocallyConstant.const _ c) _ (𝟙 _) c (fun v => rfl)
    rw [res_id, res_id] at h
    rw [h, nsmul_val]
    rfl
end LateralTheory.E.LCMapPf
