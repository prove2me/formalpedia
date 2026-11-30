-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Rec.gh_local_global
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:31:25.054864+00:00
-- url     : https://prove2.me/submissions/6d25e57f-fa15-42cc-8c74-615fea0d009d

import Definitions.hex_5b.hex_fd.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_BoundedHalfModels_EqOffBound
import Definitions.hex_fc.hex_59.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_BoundedHalfModels_AdicBoxOpenness_SqPowMulInvDivPowEqProdPow
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Rec
open IsDedekindDomain
variable {R : Type} [CommRing R] [IsDedekindDomain R] {K : Type} [Field K] [Algebra R K] [IsFractionRing R K]
  {m n : Type}
namespace Formalism.L2.PairingIndexBounds.Rec
theorem _root_.solution {M : Type} [AddCommGroup M] [Module R M] (N : Submodule R M) {s B : R}
    (h : IsCoprime s B) {w : M} (hs : s • w ∈ N) (hB : B • w ∈ N) : w ∈ N := by
  obtain ⟨p, q, hpq⟩ := h
  have : w = p • (s • w) + q • (B • w) := by rw [smul_smul, smul_smul, ← add_smul, hpq, one_smul]
  rw [this]; exact add_mem (N.smul_mem p hs) (N.smul_mem q hB)
end Formalism.L2.PairingIndexBounds.Rec
