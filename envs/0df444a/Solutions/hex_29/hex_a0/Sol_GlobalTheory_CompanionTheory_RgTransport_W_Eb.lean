-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgTransport.W_Eb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:35:25.155135+00:00
-- url     : https://prove2.me/submissions/2ae7064c-fda4-46c2-811e-61b7aa0b90e6

import Mathlib
import Definitions.hex_61.hex_c2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HasCharSub
import Definitions.hex_f3.hex_5f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_QuantumDeterminantAntiHomomorphismStatement
import Definitions.hex_87.hex_8a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviSubspaceInvariantUnderBlocksStatement
import Definitions.hex_92.hex_9c.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_QuantumDeterminantBlockEigenvalueStatement
import Definitions.hex_b8.hex_1d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_TensorQuotientQuantumDeterminantEigenStatement
import Definitions.hex_1b.hex_4b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_JacquetTransport
import Theorems.hex_0c.hex_92.Thm_GlobalTheory_CompanionTheory_RgTransport_grad_shift
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_d8.hex_93.Thm_GlobalTheory_LGrp_IsRatIn_shift


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgTransport
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.J Formalism.REAL ReciprocityTheory.ChartRestriction.DS GlobalTheory.SmGL
variable {n : ℕ}
variable {X : GMod n} {A : Matrix (Fin n) (Fin n) ℂ}
namespace GlobalTheory.CompanionTheory.RgTransport
theorem _root_.solution (F : Filt X A) (B : GradBasis A) (p q : Fin n) {φ : Module.Dual ℂ X.V} (hφ : φ ∈ W F) :
    (Eb X B p q).dualMap φ ∈ W F := by
  obtain ⟨s, hs⟩ := hφ
  refine ⟨s - ((dI (bl B p) - dI (bl B q) : ℤ) : ℝ), fun u hu => ?_⟩
  have h := F.shift _ _ (grad_shift B p q) _ u hu
  rw [sub_add_cancel] at h
  exact hs _ h
end GlobalTheory.CompanionTheory.RgTransport
