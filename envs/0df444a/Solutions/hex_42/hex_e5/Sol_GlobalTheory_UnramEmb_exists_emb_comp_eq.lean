-- Prove2me | solution 1 for GlobalTheory.UnramEmb.exists_emb_comp_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T07:00:50.426593+00:00
-- url     : https://prove2.me/submissions/595d301f-b994-491f-8a2b-17ba061d67fb

import Mathlib
import Definitions.hex_33.hex_a2.Def_Formalism_SharpRestriction_Divisibility_WeightThresholdDefs
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_d4.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPlTieOfInertCore
import Definitions.hex_2f.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEmbCompEq
import Theorems.hex_0e.hex_15.Thm_GlobalTheory_UnramEmb_nonempty_emb
import Theorems.hex_e8.hex_8a.Thm_Formalism_BasicNotions_factEmb
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.DegreeFormula NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.UnramEmb
namespace GlobalTheory.UnramEmb
theorem _root_.solution (D : D7) (p : ℕ) [Fact p.Prime] (h : UnramE D p) (jc : KW p →+* ℂ)
    (g : D.R.GG) : ∃ τ : Emb D p, jc.comp τ = D.host.emb g := by
  obtain ⟨τ₀⟩ := nonempty_emb D.host.E p (fun hd => h (Int.natCast_dvd.1 hd))
  obtain ⟨g₀, hg₀⟩ := (factEmb D.R D.host).1.2 (jc.comp τ₀)
  refine ⟨τ₀.comp (D.host.sigmaOf (g₀⁻¹ * g) : D.host.E →+* D.host.E), ?_⟩
  rw [← RingHom.comp_assoc, ← hg₀]
  refine RingHom.ext fun x => ?_
  show D.host.φ₀ (D.host.sigmaOf g₀ (D.host.sigmaOf (g₀⁻¹ * g) x)) = D.host.φ₀ (D.host.sigmaOf g x)
  have : D.host.sigmaOf (g₀ * (g₀⁻¹ * g)) = D.host.sigmaOf g₀ * D.host.sigmaOf (g₀⁻¹ * g) :=
    map_mul (D.host.gal).symm _ _
  rw [mul_inv_cancel_left] at this
  rw [this]; rfl
end GlobalTheory.UnramEmb
