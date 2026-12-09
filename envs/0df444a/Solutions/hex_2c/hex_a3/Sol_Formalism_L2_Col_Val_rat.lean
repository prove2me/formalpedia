-- Prove2me | solution 1 for Formalism.L2.Col.Val.rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T00:01:16.391927+00:00
-- url     : https://prove2.me/submissions/5431cd1d-7c28-47c1-b417-4ea306887358

import Definitions.hex_56.hex_9d.Def_Formalism_LocalToGlobal_Columns_TiedVal
import Definitions.hex_73.hex_9a.Def_Formalism_LocalToGlobal_Columns_TiedValRat
import Theorems.hex_25.hex_6a.Thm_Formalism_L2_Col_RatSpanG_shW
import Theorems.hex_fc.hex_56.Thm_Formalism_L2_Col_roundEv_exists_emb_iff
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_c5.hex_6e.Thm_Formalism_MainNotions_G_EpDef_lt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct Pointwise
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Λ : ∀ j, LevFam X.E X.K (R.N j) Pr.vGs)
  (hX : X.Ok) (σ₀ : X.K →+* ℂ) (hσ : ∀ x : X.K, σ₀ (star x) = starRingEnd ℂ (σ₀ x)) (u : Pr.Word) (i : ℕ)
include hX
namespace Formalism.L2.Col
namespace Val
theorem _root_.solution (Q : ValCrd W Λ σ₀ u i) : Val.Rat W Λ σ₀ hσ u i Q := by
  obtain ⟨⟨J, f, bad, emb, lat, l0, rfl, rfl, rfl, rfl, rfl, rfl⟩, lt, rfl⟩ := Q
  intro φ
  have h := roundEv_exists_emb_iff σ₀ hσ (W.lamTrue u i) (fun d : DecoSet X.E (R.N i) (Pr.vT u) Pr.vGs => d.1.Lsh) (Λ i)
    (stepOk W Λ hX u i) φ
  have e : RatSpanG σ₀ (W.lamTrue u i) = RatSpanG σ₀ (W.lamN u i) := by
    rw [lamTrue_eq_shW]
    exact RatSpanG_shW σ₀ _ _
  rw [e] at h
  refine h.trans (and_congr_right fun _ => forall_congr' fun c => ?_)
  constructor
  · rintro ⟨P, hP, hv⟩
    exact ⟨P, hP, fun z => congrFun hv z⟩
  · rintro ⟨P, hP, hv⟩
    exact ⟨P, hP, funext hv⟩
end Val
end Formalism.L2.Col
