-- Prove2me | solution 1 for GlobalTheory.T.exists_polarized_fibres_of_signature
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T14:05:53.458398+00:00
-- url     : https://prove2.me/submissions/27a41caf-03f9-49a5-a742-99bf2d669d09

import Mathlib
import Definitions.hex_94.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolarizedFibresOfSignature
import Definitions.hex_7b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfRingHom
import Definitions.hex_2f.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolarizedFibresOfSignatureStatement
import Theorems.hex_3b.hex_40.Thm_GlobalTheory_BdDim_CxField_exists_field_of_signature
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.BdDim GlobalTheory.SiegelTor GlobalTheory.ZM GlobalTheory.CM GlobalTheory.Models
open scoped CategoryTheory.Obj
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (_ : Level H) (R : Type) [CommRing R] (σ : R →+* ℂ) (Q : PAT H (Sp R)) (ρ : ℂ) (p q : ℕ), ρ ^ 2 = -(H.d : ℂ) → (∀ τ : 𝓞 E →+* ℂ, (τ H.rt = ρ → LieMult Q.t.act (spMap σ) τ p) ∧ (τ H.rt ≠ ρ → LieMult Q.t.act (spMap σ) τ q)) → ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (ι : K →+* ℂ) (P₀ : Out.PolAV (Sp K)) (P₁ : Out.PolAV (Sp ℂ)) (φ : P₁.A.left ⟶ Q.pol.A.left) (φ₀ : P₁.A.left ⟶ P₀.A.left), TrLe K (Module.finrank ℚ E / 2 * p * q) ∧ IsPolFibre σ Q.pol P₁ φ ∧ IsPolFibre ι P₀ P₁ φ₀ := by
  first | exact @GlobalTheory.BdDim.CxField.exists_field_of_signature | exact GlobalTheory.BdDim.CxField.exists_field_of_signature | (intros; apply GlobalTheory.BdDim.CxField.exists_field_of_signature <;> assumption)
end _root_.GlobalTheory.T
