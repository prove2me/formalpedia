-- Prove2me | Definitions.hex_9b.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHasLocalSmall
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHasLocalSmall
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T12:51:24.658133+00:00
-- url     : https://prove2.me/theorems/9b046a30-8667-598a-96ff-7b4da31d6197
-- title:
--   Exists Has Local Small
-- statement:
--   Definitions and structural lemmas for Exists Has Local Small, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHasLocalSmall.lean

import Mathlib
import Definitions.hex_3e.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsNotRelZero
import Definitions.hex_70.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationLeOneOfMem
import Definitions.hex_b4.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnderMemAndPlaceAboveEqOfMem
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField MeasureTheory Matrix
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
namespace GlobalTheory.FunObj.LocTensor
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames Formalism.L2.DIV ValuativeRel GlobalTheory.PlaceModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
variable {D : D7}
def sbSpace {m n : ℕ} (e : AE D) (Λ : AddSubgroup (Mx D m n)) : Submodule ℂ (Mx D m n → ℂ) where
  carrier := {Φ | IsSBHalf e Λ Φ}
  zero_mem' := ⟨fun _ h => absurd rfl h, 1, one_pos, fun _ _ _ _ => rfl, fun _ h => absurd rfl h⟩
  smul_mem' c Φ := by
    rintro ⟨h1, k, hk, h2, h3⟩
    exact ⟨fun t ht => h1 t (right_ne_zero_of_mul ht), k, hk, fun u hu hu' t => congrArg (c * ·) (h2 u hu hu' t),
      fun t ht => h3 t (right_ne_zero_of_mul ht)⟩
  add_mem' := by
    rintro Φ Φ' ⟨h1, k, hk, h2, h3⟩ ⟨h1', k', hk', h2', h3'⟩
    have hh : ∀ (l : ℕ) (u : Mx D m n), IsHalf e u → IsHalf e (l • u) := fun l u hu i j => by
      rw [Matrix.smul_apply, nsmul_eq_mul, mul_left_comm, hu]
    have ho : ∀ t, (Φ + Φ') t ≠ 0 → Φ t ≠ 0 ∨ Φ' t ≠ 0 := fun t ht => by
      by_contra! h
      exact ht (by rw [Pi.add_apply, h.1, h.2, add_zero])
    refine ⟨fun t ht => (ho t ht).elim (h1 t) (h1' t), k * k', mul_pos hk hk', fun u hu hu' t => ?_, fun t ht => ?_⟩
    · rw [Pi.add_apply, Pi.add_apply, ← h2 _ (nsmul_mem hu k') (hh _ _ hu') t, ← h2' _ (nsmul_mem hu k) (hh _ _ hu') t,
        smul_smul, smul_smul, mul_comm k' k]
    · rcases ho t ht with h | h
      · rw [mul_comm, mul_smul]; exact nsmul_mem (h3 t h) _
      · rw [mul_smul]; exact nsmul_mem (h3' t h) _
variable {S T : HSp D} {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)}
  {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
def locM {a b : ℕ} (β : GL (Fin a) (Formalism.IndefR.Lev.EAf D)) (β' : GL (Fin b) (Formalism.IndefR.Lev.EAf D)) (w : Pl D.host.E)
    (x : Mx D a b) : Matrix (Fin a) (Fin b) (Kw w) :=
  ((loc w β)⁻¹).val * (x.map fun z => cpt w (toEAf D z)) * (loc w β').val
variable {T₀ : Type} {L : LevCh D T₀} {sc : Consts} {G : GridData L sc}
variable {W : G.Weil} (B : Frames G) (ρ : RealMatch W) (t : T₀) (i j : Fin D.R.m) {μ₀ : T₀}
end GlobalTheory.FunObj.LocTensor
end


