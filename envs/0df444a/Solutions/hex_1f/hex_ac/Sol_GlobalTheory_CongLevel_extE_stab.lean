-- Prove2me | solution 1 for GlobalTheory.CongLevel.extE_stab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T20:43:52.144518+00:00
-- url     : https://prove2.me/submissions/eaf4cbdf-5380-4e70-ac25-18eee96f1e22

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_0a.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemParahoricOfTrivialReduction
import Theorems.hex_54.hex_f4.Thm_GlobalTheory_CongLevel_extE_inv
import Theorems.hex_e9.hex_a6.Thm_GlobalTheory_CongLevel_extE_maps

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.CongLevel
variable {E : Type} [Field E] [NumberField E] [StarRing E] (P : HeightOneSpectrum (𝓞 E)) (q : ℕ)
namespace GlobalTheory.CongLevel
theorem _root_.solution {n : ℕ} (c : ℕ) (ex : ℕ → ℕ) (κ : Sp E n ≃ₗ[E] Sp E n) (hκ : κ ∈ GLint E n P) :
    extE c κ ∈ stabL E (n + c) (LocE.lamY P q n c ex) := by
  intro v
  refine ⟨fun hv => ?_, extE_maps P q c ex κ hκ v⟩
  have h := extE_maps P q c ex κ⁻¹ (inv_mem hκ) _ hv
  rw [← extE_inv] at h
  rwa [show (extE c κ)⁻¹ (extE c κ v) = v from LinearEquiv.symm_apply_apply _ v] at h
end GlobalTheory.CongLevel
