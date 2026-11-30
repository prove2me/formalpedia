-- Prove2me | Definitions.hex_aa.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemUnramifiedOfFrobeniusIterateFixedFil
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemUnramifiedOfFrobeniusIterateFixedFil
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T13:59:26.11401+00:00
-- url     : https://prove2.me/theorems/aa296675-89b4-4a87-aba1-3660ffa36b63
-- title:
--   Mem Unramified Of Frobenius Iterate Fixed Fil
-- statement:
--   Definitions and structural lemmas for Mem Unramified Of Frobenius Iterate Fixed Fil, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemUnramifiedOfFrobeniusIterateFixedFil.lean

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
noncomputable section
namespace GlobalTheory.CrisPerFix
variable {l : ℕ} [Fact l.Prime]
def maxUnramifiedFrobenius (P : LocPrime l) (K : FinExt l) : ↥(K0 K) ≃ₐ[ℚ_[l]] ↥(K0 K) :=
  AlgEquiv.ofBijective (P.PD K).σ (P.PD K).σ_bij
end GlobalTheory.CrisPerFix


