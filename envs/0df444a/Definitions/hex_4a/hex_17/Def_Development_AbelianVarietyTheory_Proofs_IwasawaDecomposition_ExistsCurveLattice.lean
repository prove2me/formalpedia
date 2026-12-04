-- Prove2me | Definitions.hex_4a.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCurveLattice
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCurveLattice
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T06:57:26.242139+00:00
-- url     : https://prove2.me/theorems/4a17ee2c-7a42-53a6-9242-79b6ddbb43f3
-- title:
--   Exists Curve Lattice
-- statement:
--   Definitions and structural lemmas for Exists Curve Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCurveLattice.lean

import Mathlib
import Definitions.hex_79.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsIntegralHalf
import Definitions.hex_ca.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeInvariantsPeriodPairDictionary
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker GlobalTheory.Mem GlobalTheory.Mem.Col2 Matrix
open scoped BigOperators
noncomputable section
namespace GlobalTheory.Mem.Col2.CurveLat
variable {R : Ranks} (H : Host R)
def embO : 𝓞 H.K →+* ℂ := (H.φ₀.comp H.K.val.toRingHom).comp (algebraMap (𝓞 H.K) H.K)
end GlobalTheory.Mem.Col2.CurveLat
namespace GlobalTheory.Mem.Col2
open CurveLat
end GlobalTheory.Mem.Col2
end


