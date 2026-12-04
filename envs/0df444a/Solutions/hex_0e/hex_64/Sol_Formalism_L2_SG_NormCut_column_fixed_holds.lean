-- Prove2me | solution 1 for Formalism.L2.SG.NormCut.column_fixed_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:46:50.507152+00:00
-- url     : https://prove2.me/submissions/810ac318-ee71-4b34-87f1-90081998698d

import Mathlib
import Definitions.hex_ff.hex_d7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermOpStmt
import Definitions.hex_d6.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ChiNCut
import Theorems.hex_5f.hex_6b.Thm_Formalism_L2_SG_NormCut_fmat_mul
import Theorems.hex_d7.hex_e1.Thm_Formalism_L2_SG_NormCut_fixes_mul
import Theorems.hex_6e.hex_29.Thm_Formalism_L2_SG_NormCut_fixes_inv
import Theorems.hex_1b.hex_45.Thm_Formalism_L2_SG_NormCut_congG_of_Kset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open scoped Classical ComplexConjugate
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Matrix Formalism.L2.SG.TermOp Formalism.L2.SG.HidaSetting
namespace Formalism.L2.SG.NormCut
section ChiN
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
variable {u : D.what₂.Word} {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
variable {X}
end ChiN
section ColFixPf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
private theorem congG_fmat_mulVec_of_fixed_of_inAt_sub {k : X.B.I.Gf} (hk : k ∈ X.B.I.Kset) {F v : VA X.B.I}
    (hF : X.B.I.fmat k *ᵥ F = F) (hv : InAt X.B.I X.B.g X.B.g (v - F)) :
    CongG X (X.B.I.fmat k *ᵥ v) v := by
  have h1 := congG_of_Kset X hk hv
  have e : X.B.I.fmat k *ᵥ v - v = X.B.I.fmat k *ᵥ (v - F) - (v - F) := by
    rw [Matrix.mulVec_sub, hF]
    abel
  show InAt X.B.I X.B.g X.B.g (X.B.I.fmat k *ᵥ v - v)
  rw [e]
  exact h1
private theorem inAt_neg' {x : VA X.B.I} (h : InAt X.B.I X.B.g X.B.g x) :
    InAt X.B.I X.B.g X.B.g (-x) := by
  obtain ⟨c, hc, hx⟩ := h
  refine ⟨c, hc, ?_⟩
  rw [smul_neg]
  exact neg_mem hx
end ColFixPf
section ChiNFinal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} {u u' : D.what₂.Word}
  {F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)} {F0' : FlagG (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)}
  {what₂ rows' : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
end ChiNFinal
end Formalism.L2.SG.NormCut
end
end

set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Matrix Formalism.L2.SG.TermOp Formalism.L2.SG.HidaSetting
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NormCut
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
namespace Formalism.L2.SG.NormCut
theorem _root_.solution (u : D.what₂.Word) : ColFix X u := by
  intro h h' hk
  have hm : ((h : X.B.I.Gf)⁻¹ * (h' : X.B.I.Gf)) ∈ Formalism.L2.SG.PoincareInHH.PoincareSetting.Hfin X u :=
    Subgroup.mul_mem _ (Subgroup.inv_mem _ h.2) h'.2
  have hfix : ∀ y ∈ Formalism.L2.SG.PoincareInHH.PoincareSetting.fixSet X u,
      X.B.I.fmat ((h : X.B.I.Gf)⁻¹ * (h' : X.B.I.Gf)) *ᵥ incl X.B.I y = incl X.B.I y := hm
  have hk_eq : ((h : X.B.I.Gf) * X.xu u)⁻¹ * ((h' : X.B.I.Gf) * X.xu u) =
      (X.xu u)⁻¹ * ((h : X.B.I.Gf)⁻¹ * (h' : X.B.I.Gf)) * X.xu u := by group
  have hfixes : ∀ y ∈ Formalism.L2.SG.PoincareInHH.PoincareSetting.fixSet X u,
      X.B.I.fmat (X.xu u) *ᵥ incl X.B.I y = incl X.B.I y →
      X.B.I.fmat (((h : X.B.I.Gf) * X.xu u)⁻¹ * ((h' : X.B.I.Gf) * X.xu u)) *ᵥ incl X.B.I y =
        incl X.B.I y := by
    intro y hy hxu
    rw [hk_eq]
    exact fixes_mul X (fixes_mul X (fixes_inv X hxu) (hfix y hy)) hxu
  refine ⟨fun a => ?_, fun a => ?_⟩
  · exact congG_fmat_mulVec_of_fixed_of_inAt_sub X hk
      (hfixes (crdOf X.B.I X.ιE X.bas (X.fY a)) (Or.inl (Or.inr ⟨a, rfl⟩)) (X.xu_fix u a).2)
      (X.basisApprox a).2
  · unfold Formalism.L2.SG.HidaSetting.nxt
    split_ifs with hlt
    · exact congG_fmat_mulVec_of_fixed_of_inAt_sub X hk
        (hfixes (crdOf X.B.I X.ιE X.bas (X.eX ⟨a.1 + 1, hlt⟩)) (Or.inl (Or.inl ⟨_, rfl⟩))
          (X.xu_fix u _).1)
        (X.basisApprox _).1
    · have hz := inAt_neg' X (X.xu_z u)
      rw [neg_sub] at hz
      refine congG_fmat_mulVec_of_fixed_of_inAt_sub X hk ?_ hz
      have e1 : ((h : X.B.I.Gf) * X.xu u)⁻¹ * ((h' : X.B.I.Gf) * X.xu u) * (X.xu u)⁻¹ =
          (X.xu u)⁻¹ * ((h : X.B.I.Gf)⁻¹ * (h' : X.B.I.Gf)) := by group
      rw [Matrix.mulVec_mulVec, ← fmat_mul X, e1, fmat_mul X, ← Matrix.mulVec_mulVec,
        hfix (crdOf X.B.I X.ιE X.bas (X.zu u)) (Or.inr rfl)]
end Formalism.L2.SG.NormCut
