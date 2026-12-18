-- Prove2me | solution 1 for ProperEqExtensive.Sec21.nfProper_isNash
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T12:30:30.151902+00:00
-- url     : https://prove2.me/submissions/ddb96d09-173a-4f05-ad91-4f42d826e2ea

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq
import Theorems.hex_8d.hex_1d.Thm_ProperEqExtensive_Sec2_properEq_imp_perfectEq
import Theorems.hex_ad.hex_30.Thm_ProperEqExtensive_Sec2_perfectEq_imp_nash
import Theorems.hex_95.hex_0c.Thm_ProperEqExtensive_Sec21_nash_iff_expect

namespace ProperEqExtensive.Sec21

open ProperEqExtensive NFGame Classical

theorem nfProper_isNash' (Γ : EFG) (x : Γ.Profile) (h : Γ.IsNFProperEqPoint x) :
    ∀ (i : Fin Γ.n) (s : ↥((Γ.T i).pure)),
      Γ.U i (Function.update x i (s : Fin (Γ.T i).m → ℝ)) ≤ Γ.U i x := by
  obtain ⟨π, hπ, hx⟩ := h
  have hN := ProperEqExtensive.Sec2.perfectEq_imp_nash _ _ (ProperEqExtensive.Sec2.properEq_imp_perfectEq _ _ hπ)
  have hxe : x = fun j => Γ.toVGame.expect π j := funext hx
  subst hxe
  exact (nash_iff_expect Γ π hN.1).1 hN

end ProperEqExtensive.Sec21

open ProperEqExtensive NFGame Classical in
theorem solution (Γ : EFG) (x : Γ.Profile) (h : Γ.IsNFProperEqPoint x) :
    ∀ (i : Fin Γ.n) (s : ↥((Γ.T i).pure)),
      Γ.U i (Function.update x i (s : Fin (Γ.T i).m → ℝ)) ≤ Γ.U i x :=
  ProperEqExtensive.Sec21.nfProper_isNash' Γ x h
