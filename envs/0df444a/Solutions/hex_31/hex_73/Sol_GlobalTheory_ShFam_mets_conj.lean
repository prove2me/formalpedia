-- Prove2me | solution 1 for GlobalTheory.ShFam.mets_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:14:59.980158+00:00
-- url     : https://prove2.me/submissions/729d6265-686a-41ad-9bc7-4e714e4ed29d

import Mathlib
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Definitions.hex_21.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MetricConjugationSymmetry
import Theorems.hex_84.hex_8a.Thm_GlobalTheory_ShFam_ConjMet_r_conj
import Theorems.hex_81.hex_29.Thm_GlobalTheory_ShFam_ConjMet_embOf_conj
import Theorems.hex_f1.hex_9e.Thm_GlobalTheory_ShFam_ConjMet_down_conj
import Theorems.hex_10.hex_93.Thm_GlobalTheory_ShFam_ConjMet_met_h_conj
import Theorems.hex_2e.hex_6c.Thm_GlobalTheory_ShFam_ConjMet_eigMet_conj
import Theorems.hex_a1.hex_64.Thm_GlobalTheory_ShFam_ConjMet_eigMetAt_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.GradedNorm GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open GlobalTheory.ShFam.ConjMet
namespace GlobalTheory.ShFam
theorem _root_.solution : ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (s : FinalTheorems S κ) (x : ToroidalCompactificationData s) (Φ : s.Flag) (k : s.Comp) (σ σ' : D.what₂.LL →+* ℂ) (n : Pad.Letter S.Dw → ℤ) (p : Pts (Φ.C k).Y σ) (p' : Pts (Φ.C k).Y σ') (a : (Φ.C k).Y.Fnˣ), p'.1 = spMap (starRingEnd ℂ) ≫ p.1 → p ∈ Var.eqnSet σ (divOf (Φ.C k) n) a → (∀ R, Var.Met.h (metsOf x Φ k R σ' n) a p' = Var.Met.h (metsOf x Φ k R σ n) a p) ∧ Var.Met.h (refMet x Φ k σ' n) a p' = Var.Met.h (refMet x Φ k σ n) a p ∧ rFlag x Φ k σ' p' = rFlag x Φ k σ p := by
  intro D A N j S κ s x Φ k σ σ' n p p' a e' ha
  have hσ := embOf_conj (Y := Φ.C k) e'
  have hd := down_conj (Y := Φ.C k) e'
  exact ⟨fun R => met_h_conj e' (fun g g' τ hg => eigMetAt_conj x hσ hd hg τ R) n ha,
    met_h_conj e' (fun g g' τ hg => eigMet_conj x hd hg τ) n ha, r_conj x hσ hd⟩
end GlobalTheory.ShFam
