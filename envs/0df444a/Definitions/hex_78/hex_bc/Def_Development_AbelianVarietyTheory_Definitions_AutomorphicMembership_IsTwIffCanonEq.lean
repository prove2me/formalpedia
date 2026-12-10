-- Prove2me | Definitions.hex_78.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTwIffCanonEq
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTwIffCanonEq
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T06:31:13.426922+00:00
-- url     : https://prove2.me/theorems/78bc4083-e032-50f1-9420-99568e90fc23
-- title:
--   Is Tw Iff Canon Eq
-- statement:
--   Definitions and structural lemmas for Is Tw Iff Canon Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/IsTwIffCanonEq.lean

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_e7.hex_93.Def_Formalism_LocalToGlobal_Columns_KOneCharacterTrivialNearOne
import Definitions.hex_7a.hex_06.Def_Formalism_LocalToGlobal_Columns_UnfoldingNonvanishingDoubleCosetHolds
import Definitions.hex_13.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsPrimesOk
import Definitions.hex_b1.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TameHeckeCharLocalEqInvTypeCharacter
import Definitions.hex_09.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotMemVGsOfMemQE
import Theorems.hex_f0.hex_1d.Thm_Formalism_BranchingDeterminantCap_VacLev_sharp
import Theorems.hex_17.hex_4f.Thm_Formalism_EigenvalueLevelCeiling_idxFull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Mem.Col2.TC
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV
variable {B : Base} {X : PreX B.toPre} (I : TC B X)
def IsTw : Prop := ∀ a, I.cst a = twCst I.Ch I.sel (I.tup a) I.glob ∧
  I.idx a = twIdx I.Ch I.sel (I.tup a) (I.cst a) (B.R.m - 2)
@[reducible] def canon : TC B X :=
  { I with
    cst := fun a => twCst I.Ch I.sel (I.tup a) I.glob
    idx := fun a => twIdx I.Ch I.sel (I.tup a) (twCst I.Ch I.sel (I.tup a) I.glob) (B.R.m - 2) }
abbrev idxFull (a : I.ι) : ChIdx B.fields (B.primes X) B.R (I.Q a) :=
  (I.idx a).withTop (B.R.m - 2) (twLt I.Ch) (twTt I.sel (I.tup a))
def Deep : Prop := ∀ a (P : rowSG (B.primes X) I.sel (I.tup a)), P.1 ∉ (B.primes X).vGs → 2 * B.R.m ≤ (I.cst a).D P
variable {I}
theorem IsTw.cst_eq (h : I.IsTw) (a : I.ι) : I.cst a = twCst I.Ch I.sel (I.tup a) I.glob := (h a).1
example (h : I.IsTw) (a : I.ι) : (I.cst a).sharp = true ∧ (I.cst a).M = B.R.m := by
  rw [h.cst_eq a]; exact ⟨rfl, rfl⟩
example (a : I.ι) (h : (I.cst a).sharp = false) : ¬ I.IsTw := fun ht => by
  rw [ht.cst_eq a] at h; exact Bool.noConfusion h
example : I.canon.C = I.C ∧ I.canon.xi = I.xi ∧ I.canon.glob = I.glob := ⟨rfl, rfl, rfl⟩
end GlobalTheory.Mem.Col2.TC
end


