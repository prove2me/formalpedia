-- Prove2me | solution 1 for GlobalTheory.MemLoc.Model.exists_zeta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T08:09:38.972455+00:00
-- url     : https://prove2.me/submissions/b42b1386-e4d9-4a8d-b66f-a76c232b1c4e

import Mathlib
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_0c.hex_90.Def_ReciprocityTheory_DualLattices_ExistsPrimitiveRoot
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_16.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CanonicalAcrisToBdRPlusUniqueEquivariantApproxStatement
import Definitions.hex_4e.hex_4f.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMaps
import Definitions.hex_65.hex_fa.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMapsLoc
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_fb.hex_d5.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisIncl
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_24.hex_73.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsLogAExtends
import Theorems.hex_da.hex_5e.Thm_ReciprocityTheory_PGsh_exists_root


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.Model
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped Formalism.Per
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.MemLoc.Model
theorem _root_.solution (l : ℕ) [Fact l.Prime] :
    ∃ ζ : ℕ → Om l, ζ 0 = 1 ∧ (∀ m, ζ (m + 1) ^ l = ζ m) ∧ ζ 1 ≠ 1 := by
  have hl : l.Prime := Fact.out
  have : NeZero ((l : ℕ) : Om l) := ⟨Nat.cast_ne_zero.2 hl.ne_zero⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic l (Om l))
    (ne_of_gt (Polynomial.degree_cyclotomic_pos l (Om l) hl.pos))
  have hzp : IsPrimitiveRoot z l := Polynomial.isRoot_cyclotomic_iff.1 hz
  choose r hr using fun x : Om l => IsAlgClosed.exists_pow_nat_eq x hl.pos
  refine ⟨fun n => Nat.casesOn n 1 (fun m => r^[m] z), rfl, ?_, hzp.ne_one hl.one_lt⟩
  intro n
  cases n with
  | zero => exact hzp.pow_eq_one
  | succ m =>
    show (r^[m + 1] z) ^ l = r^[m] z
    rw [Function.iterate_succ_apply', hr]
end GlobalTheory.MemLoc.Model
