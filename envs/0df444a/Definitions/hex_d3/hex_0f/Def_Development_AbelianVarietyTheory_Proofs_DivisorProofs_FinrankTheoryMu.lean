-- Prove2me | Definitions.hex_d3.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankTheoryMu
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankTheoryMu
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T04:31:09.120986+00:00
-- url     : https://prove2.me/theorems/d30feb7c-1b58-5bc7-b87e-055ef83829a8
-- title:
--   Finrank Theory Mu
-- statement:
--   Definitions and structural lemmas for Finrank Theory Mu, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankTheoryMu.lean

import Mathlib
import Definitions.hex_37.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RedSurjective
import Definitions.hex_02.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConnectedDieudonneFunctorQuasiLogarithmsStatement
import Definitions.hex_31.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleDieudonneBaseByCartierDualityStatement
import Definitions.hex_a8.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDieudonneFunctorGluedConnectedEtaleStatement
import Definitions.hex_fb.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsVerschiebungOfDieudonneFunctorBaseStatement
import Theorems.hex_a7.hex_5b.Thm_GlobalTheory_ArcPull_IsFibreIso_base
import Theorems.hex_ee.hex_02.Thm_GlobalTheory_T_exists_connected_dieudonne_functor_quasiLogarithms
import Theorems.hex_58.hex_41.Thm_GlobalTheory_T_exists_dieudonneFunctor_glued_connected_etale
import Theorems.hex_6a.hex_9e.Thm_GlobalTheory_T_exists_etaleDieudonneBase_by_cartierDuality
import Theorems.hex_73.hex_e0.Thm_GlobalTheory_T_exists_verschiebung_of_dieudonneFunctorBase
import Theorems.hex_1a.hex_f9.Thm_GlobalTheory_ZJ_TestNorm_IsLift_base

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
namespace GlobalTheory.Dieu
def theory (p : ℕ) [Fact p.Prime] : Theory p :=
  let Bc := (GlobalTheory.T.exists_connected_dieudonne_functor_quasiLogarithms p).choose
  let Be := (GlobalTheory.T.exists_etaleDieudonneBase_by_cartierDuality p Bc).choose
  let hB := GlobalTheory.T.exists_dieudonneFunctor_glued_connected_etale p Bc Be (GlobalTheory.T.exists_connected_dieudonne_functor_quasiLogarithms p).choose_spec (GlobalTheory.T.exists_etaleDieudonneBase_by_cartierDuality p Bc).choose_spec
  let hV := GlobalTheory.T.exists_verschiebung_of_dieudonneFunctorBase p hB.choose
  { base := hB.choose, katz := hB.choose_spec.1, etDual := hB.choose_spec.2, V := hV.choose,
    F_V := hV.choose_spec.1, V_F := hV.choose_spec.2 }
end GlobalTheory.Dieu


