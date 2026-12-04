-- Prove2me | solution 1 for Formalism.L2.Ker.jetK_spec_deg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:15:16.414524+00:00
-- url     : https://prove2.me/submissions/d8cb14e5-0c30-4eb8-8790-fc1cf8c16f49

import Mathlib
import Definitions.hex_bb.hex_6a.Def_Formalism_LocalToGlobal_KernelLattices_RatKDeg
import Definitions.hex_d9.hex_02.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_JetsRationalOfKernelRationality
import Definitions.hex_30.hex_6d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ColInst
import Definitions.hex_c2.hex_33.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_RatKDeg
import Theorems.hex_dd.hex_a3.Thm_Formalism_L2_Ker_desc_map
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H Formalism.MainNotions
variable {X : Fields} (A : Amb X) {a b : ℕ} (Sall SB : Finset (HeightOneSpectrum (𝓞 X.E))) (D : ℕ)
namespace Formalism.L2.Ker
theorem _root_.solution (dg : X.Tau → ℕ) (hrat : A.JetsRatDeg a b Sall D dg) (N : Submodule (𝓞 X.E) (Sp X.E a)) (N' : Submodule (𝓞 X.E) (Sp X.E b)) (c : ℕ)
    (x : HomE X.E a b) (hR : InRange Sall D c N N' x) (m : DVar X.Tau a b →₀ ℕ) (hm : ∀ τ, degAt m τ = dg τ) :
    A.σ₀ (A.jetK Sall N N' c x m) = (A.chiF a b N N')⁻¹ * jetC A.cD (A.thInd Sall N N' c x) m := by
  obtain ⟨k, hk⟩ := hrat N N' c x hR m hm
  unfold Amb.jetK
  rw [← hk, desc_map]
end Formalism.L2.Ker
