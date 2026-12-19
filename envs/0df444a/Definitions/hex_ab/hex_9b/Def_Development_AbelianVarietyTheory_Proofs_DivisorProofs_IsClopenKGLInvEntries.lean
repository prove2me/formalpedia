-- Prove2me | Definitions.hex_ab.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClopenKGLInvEntries
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClopenKGLInvEntries
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-19T00:35:16.99922+00:00
-- url     : https://prove2.me/theorems/ab9b6499-29f7-56dd-9b28-e171fd3102c4
-- title:
--   Is Clopen KGLInv Entries
-- statement:
--   Definitions and structural lemmas for Is Clopen KGLInv Entries, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsClopenKGLInvEntries.lean

import Mathlib
import Definitions.hex_39.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LocPoly
import Definitions.hex_8d.hex_c6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SmoothRepresentationsGL_ExistsCombComb
import Definitions.hex_af.hex_10.Def_GroundTheory_AutomorphicForms_MacdonaldWhittakerHecke
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix GroundTheory.Automorphic UpperTheory.V.Af
open GlobalTheory.CuspRep (GA Af Ad pFin pLoc)
namespace GlobalTheory.HenQ.Basic
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
abbrev locAt (w : HeightOneSpectrum (𝓞 K)) (g : GA K n) : GL (Fin n) (w.adicCompletion K) :=
  GeneralLinearGroup.map (pLoc K w) (gFin g)
end GlobalTheory.HenQ.Basic


