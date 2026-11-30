-- Prove2me | solution 1 for Formalism.MainNotions.PDVS.stmt3c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:34:24.360256+00:00
-- url     : https://prove2.me/submissions/6f996985-da07-4efa-a9a5-d62cd4b520ea

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_d3.hex_01.Def_Formalism_SharpRestriction_Divisibility_ZetaProductPairs
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_80.hex_99.Def_Formalism_SharpRestriction_Divisibility_FunctionModelRallisFromInputs
import Theorems.hex_06.hex_90.Thm_Formalism_MainNotions_PDVS_IsChain_link
import Theorems.hex_1c.hex_9a.Thm_Formalism_MainNotions_PDVS_pet_zero_left
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.PDVS
open Formalism.BasicNotions MeasureTheory
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [instance] Loc2.gaGrp Loc2.msQ
open NumberField IsDedekindDomain
variable {D : D7} {X : ThetaX D}
namespace Formalism.MainNotions.PDVS
theorem _root_.solution (R : Loc3 D X) : DefiniteChainFromRallis D X R := by
  intro hp3 hcu hw hg hh hi P hP
  obtain ⟨⟨μ, hμ, hAux⟩, π0, h0⟩ := hg P hP
  have step : ∀ (j : ℕ) (π : Submodule ℂ (X.AF (X.Xs P.t j))), j < D.R.m → IsChain X P μ j π →
      ∃ π' : Submodule ℂ (X.AF (X.Xs P.t (j + 1))), IsLink X P (j + 1) π' ∧ SumLifts X P μ j π π' := by
    intro j π hj hc
    obtain ⟨p, S, f₁, f₂, φ₁, φ₂, g, -, hf₂, hD, hL, hne, S', hS', hsph⟩ := hh P hP μ hμ hAux j hj π hc
    have hj1 : j + 1 ≤ D.R.m := hj
    have hR : Range3 (X.Xs P.t j) (X.Xs P.t (j + 1)) (P.t + 1) := by
      unfold Range3
      refine ⟨?_, ?_, by omega, Or.inl (hw P.t (j + 1) hj1)⟩
      · rw [X.Xs_rank P.t j hj.le]
        have hk := D.R.m_add_three_le_k
        exact le_trans (by omega) (Nat.le_add_right D.R.k _)
      · rw [X.Xs_rank P.t (j + 1) hj1, X.Xs_rank P.t j hj.le]
        ring
    obtain ⟨c, hc0, hcid⟩ := hp3 _ _ _ hR
    have hcusp : X.cusp (X.Xs P.t (j + 1)) = ⊤ :=
      hcu _ (X.40 P.t (j + 1) hj1).1 (X.40 P.t (j + 1) hj1).2
    let G₁ : X.cusp (X.Xs P.t (j + 1)) :=
      ⟨lift3 R _ _ (μ (j + 1)) (μ (j + 1)) f₁ φ₁, by rw [hcusp]; exact Submodule.mem_top⟩
    have hV : V3 R _ _ (μ (j + 1)) (μ (j + 1)) (P.t + 1) p :=
      fun hpos _ => absurd (hw P.t (j + 1) hj1) (Nat.pos_iff_ne_zero.mp hpos)
    have key := hcid (μ (j + 1)) (μ (j + 1)) (hAux j hj).2 p S f₁ f₂ φ₁ φ₂ g hV hD hL G₁ rfl
    have hlift : lift3 R _ _ (μ (j + 1)) (μ (j + 1)) f₂ φ₂ ≠ 0 := by
      intro hz
      rw [hz, pet_zero_left] at key
      have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc0.ne'
      exact hne ((mul_eq_zero.mp key.symm).resolve_left hc')
    have hD' := hD
    obtain ⟨-, hg₂, -⟩ := hD'
    obtain ⟨hfa, hka⟩ := R.sc_good _ _ _ _ φ₂ hg₂
    exact hi P hP μ hμ hAux j hj π (IsChain.link hc)
      ⟨R.sc _ _ _ _ φ₂, cfc R _ _ _ _ f₂, S', hS', hfa, hka, hf₂, hlift, hsph⟩
  classical
  let nx : ∀ j, Submodule ℂ (X.AF (X.Xs P.t j)) → Submodule ℂ (X.AF (X.Xs P.t (j + 1))) :=
    fun j π => if h : j < D.R.m ∧ IsChain X P μ j π then Classical.choose (step j π h.1 h.2) else ⊥
  let sq : ∀ j, Submodule ℂ (X.AF (X.Xs P.t j)) := fun j =>
    Nat.rec (motive := fun j => Submodule ℂ (X.AF (X.Xs P.t j))) π0 (fun j π => nx j π) j
  have hnext : ∀ j (h : j < D.R.m ∧ IsChain X P μ j (sq j)),
      sq (j + 1) = Classical.choose (step j (sq j) h.1 h.2) := by
    intro j h
    show nx j (sq j) = _
    exact dif_pos h
  have hsq : ∀ j, j ≤ D.R.m → IsChain X P μ j (sq j) := by
    intro j
    induction j with
    | zero => intro _; exact h0
    | succ n ih =>
      intro hn
      have hc : IsChain X P μ n (sq n) := ih (by omega)
      have hn' : n < D.R.m ∧ IsChain X P μ n (sq n) := ⟨by omega, hc⟩
      have hs := Classical.choose_spec (step n (sq n) hn'.1 hn'.2)
      rw [hnext n hn']
      exact And.intro hs.1 ⟨sq n, hc, hs.2⟩
  have hsum : ∀ j, j < D.R.m → SumLifts X P μ j (sq j) (sq (j + 1)) := by
    intro j hj
    have hn' : j < D.R.m ∧ IsChain X P μ j (sq j) := ⟨hj, hsq j hj.le⟩
    rw [hnext j hn']
    exact (Classical.choose_spec (step j (sq j) hn'.1 hn'.2)).2
  refine ⟨μ, sq, hμ, fun j hj => ?_, fun j hj => hsum j hj⟩
  obtain ⟨h1, h2, h3, -⟩ := IsChain.link (hsq j hj)
  exact ⟨h1, h2, h3⟩
end Formalism.MainNotions.PDVS
