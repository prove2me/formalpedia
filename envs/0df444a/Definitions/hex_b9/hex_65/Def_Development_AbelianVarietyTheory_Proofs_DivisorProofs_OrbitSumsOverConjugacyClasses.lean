-- Prove2me | Definitions.hex_b9.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitSumsOverConjugacyClasses
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitSumsOverConjugacyClasses
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T18:45:56.012129+00:00
-- url     : https://prove2.me/theorems/b965b973-0aca-5aaf-be82-626ae0af5068
-- title:
--   Orbit Sums Over Conjugacy Classes
-- statement:
--   Definitions and structural lemmas for Orbit Sums Over Conjugacy Classes, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrbitSumsOverConjugacyClasses.lean

import Mathlib
import Definitions.hex_32.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumOrbitsEqFinsumConjClasses
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MulAction
namespace GlobalTheory.OrbitUnfold
section Restrict
variable {G Y Y' : Type} [Group G] [MulAction G Y] [MulAction G Y']
end Restrict
section Stab
variable {Γ Y : Type} [Group Γ] [MulAction Γ Y]
def finiteStabilizerSubMulAction (Γ Y : Type) [Group Γ] [MulAction Γ Y] : SubMulAction Γ Y where
  carrier := {y | (stabilizer Γ y : Set Γ).Finite}
  smul_mem' η y hy := by
    show (stabilizer Γ (η • y) : Set Γ).Finite
    rw [stabilizer_smul_eq_stabilizer_map_conj, Subgroup.coe_map]
    exact Set.Finite.image _ hy
end Stab
end GlobalTheory.OrbitUnfold


