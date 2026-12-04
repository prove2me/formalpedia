-- Prove2me | Definitions.hex_a2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftWeightParamEqInfinitesimalCharacterOfHalfInt
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftWeightParamEqInfinitesimalCharacterOfHalfInt
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T00:49:16.499035+00:00
-- url     : https://prove2.me/theorems/a2141ab6-6be5-5f94-bb24-8a082e2ef6c2
-- title:
--   Lift Weight Param Eq Infinitesimal Character Of Half Int
-- statement:
--   Definitions and structural lemmas for Lift Weight Param Eq Infinitesimal Character Of Half Int, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LiftWeightParamEqInfinitesimalCharacterOfHalfInt.lean

import Mathlib
import Definitions.hex_60.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IncludeLInjective
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
namespace GlobalTheory.WtComb
end GlobalTheory.WtComb
namespace GlobalTheory.WtComb
def qv (R : Ranks) (h : HCParam R) (j : Fin R.m) : Multiset ℚ :=
  (Finset.univ.val.map fun i : Fin (R.k - 1) => h.v i) + (Finset.univ.val.map fun i : Fin R.m => -h.b i) +
  ((Multiset.range R.t).map fun c : ℕ => -h.e j + ((R.t : ℚ) - 1 - 2 * c) / 2)
end GlobalTheory.WtComb
namespace GlobalTheory.WtComb
end GlobalTheory.WtComb


