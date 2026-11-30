-- Prove2me | Definitions.hex_cb.hex_77.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PIndExt
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PIndExt
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T14:27:29.743797+00:00
-- url     : https://prove2.me/theorems/cb77f9d8-1bad-5cd2-8962-e924bdb31e99
-- title:
--   PInd Ext
-- statement:
--   Definitions and structural lemmas for PInd Ext, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PIndExt.lean

import Definitions.hex_8c.hex_dd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_TensorProductVectors
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Theorems.hex_f4.hex_90.Thm_GlobalTheory_SmGL_MultiIrr_exists_parab_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open scoped TensorProduct Pointwise
namespace UpperTheory.TNZ
namespace P_indExt
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
section Ext
variable {n : ℕ} (G : Grp k n) {X : Fin G.s → Type} [∀ a, AddCommGroup (X a)] [∀ a, Module ℂ (X a)]
  (σ : ∀ a, Representation ℂ (GL (Fin (G.d a)) k) (X a))
def extFun (φ : ↥(KO k (Fin n)) → ℂ) (v : ⨂[ℂ] a, X a) (x : GL (Fin n) k) : ⨂[ℂ] a, X a :=
  (deltaHalf k (fun a => Fin (G.d a)) (leviProj k G.e (MultiIrr.exists_parab_mul G.e x).choose) : ℂ) •
    piTensor σ (leviProj k G.e (MultiIrr.exists_parab_mul G.e x).choose)
      (φ ⟨(MultiIrr.exists_parab_mul G.e x).choose_spec.choose,
        (MultiIrr.exists_parab_mul G.e x).choose_spec.choose_spec.1⟩ • v)
variable {G σ}
end Ext
end P_indExt
end UpperTheory.TNZ


