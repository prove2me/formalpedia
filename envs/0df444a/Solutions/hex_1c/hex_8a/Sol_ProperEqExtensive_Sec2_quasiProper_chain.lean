-- Prove2me | solution 1 for ProperEqExtensive.Sec2.quasiProper_chain
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T22:00:19.691278+00:00
-- url     : https://prove2.me/submissions/87ce6164-8b61-4e19-aa8e-85cf0e759fa8

import Mathlib
import Definitions.hex_40.hex_0e.Def_ProperEqExtensive_QuasiProper
import Definitions.hex_df.hex_11.Def_ProperEqExtensive_QPE
import Theorems.hex_2e.hex_43.Thm_ProperEqExtensive_theorem_4_2

namespace ProperEqExtensive.Sec2

open ProperEqExtensive

lemma seqBR_qpropBR (T : TFDP) (u : Fin T.m → ℝ) (ε : ℝ) (x : Fin T.m → ℝ)
    (h : T.IsSeqProperBR u ε x) : T.IsQuasiProperBR u ε x :=
  ⟨h.1, h.2.1, fun _ a _ a' _ hlt => h.2.2 a a' hlt⟩

lemma qpropBR_qpBR (T : TFDP) (u : Fin T.m → ℝ) (ε : ℝ) (hε : 0 ≤ ε) (x : Fin T.m → ℝ)
    (h : T.IsQuasiProperBR u ε x) : T.IsQuasiPerfectBR u ε x := by
  obtain ⟨hx, hpos, hc⟩ := h
  refine ⟨hx, hpos, fun j a ha a' ha' hlt => ?_⟩
  have h2 : x a' ≤ x (T.parent j) := by
    rw [hx.2.1 j]
    exact Finset.single_le_sum (fun i _ => hx.2.2 i) ha'
  calc x a ≤ ε * x a' := hc j a ha a' ha' hlt
    _ ≤ ε * x (T.parent j) := mul_le_mul_of_nonneg_left h2 hε

theorem quasiProper_chain' (Γ : EFG) (x : Γ.Profile) :
    (Γ.IsNFProperEqPoint x → Γ.IsQuasiProperEq x) ∧
      (Γ.IsQuasiProperEq x → Γ.IsQuasiPerfectEq x) := by
  constructor
  · intro h
    obtain ⟨xt, εt, hpos, hε, hx, hseq⟩ := (theorem_4_2.2 Γ x).2 h
    exact ⟨xt, εt, hpos, hε, hx, fun t i => seqBR_qpropBR _ _ _ _ (hseq t i)⟩
  · rintro ⟨xt, εt, hpos, hε, hx, hq⟩
    exact ⟨xt, εt, hpos, hε, hx, fun t i => qpropBR_qpBR _ _ _ (hpos t).le _ (hq t i)⟩

end ProperEqExtensive.Sec2

open ProperEqExtensive in
theorem solution (Γ : EFG) (x : Γ.Profile) :
    (Γ.IsNFProperEqPoint x → Γ.IsQuasiProperEq x) ∧
      (Γ.IsQuasiProperEq x → Γ.IsQuasiPerfectEq x) :=
  ProperEqExtensive.Sec2.quasiProper_chain' Γ x
