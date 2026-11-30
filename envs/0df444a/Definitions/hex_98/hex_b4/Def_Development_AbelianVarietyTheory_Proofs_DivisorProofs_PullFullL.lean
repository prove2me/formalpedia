-- Prove2me | Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFullL
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFullL
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T12:53:46.418126+00:00
-- url     : https://prove2.me/theorems/98b47c0d-31a8-56c4-956b-d129029501b9
-- title:
--   Pull Full L
-- statement:
--   Definitions and structural lemmas for Pull Full L, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullFullL.lean

import Mathlib
import Definitions.hex_b4.hex_10.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTorsionFormPoint_049da9a0b6d9fde7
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
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
namespace GlobalTheory.TorsionForm.OneVec
open GlobalTheory.TorsionForm
def basePart {m g : ℕ} (U : Finset (Fin (m + g))) : Finset (Fin m) :=
  Finset.univ.filter fun i => Fin.castAdd g i ∈ U
def fibrePart {m g : ℕ} (U : Finset (Fin (m + g))) : Finset (Fin g) :=
  Finset.univ.filter fun c => Fin.natAdd m c ∈ U
def pullBase {n : ℕ} (a : Fin n → ℂ) (y : Ext (n + n)) : Ext (1 + 1) := fun S =>
  if S = ∅ then y ∅
  else if S = {Fin.castAdd 1 (0 : Fin 1)} then ∑ i, a i * y {i.castAdd n}
  else if S = {Fin.natAdd 1 (0 : Fin 1)} then ∑ k, star (a k) * y {k.natAdd n}
  else ∑ i, ∑ k, a i * star (a k) * y {i.castAdd n, k.natAdd n}
def pullBaseL {n : ℕ} (a : Fin n → ℂ) : Ext (n + n) →L[ℂ] Ext (1 + 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := pullBase a
      map_add' := fun x y => by
        funext S
        simp only [pullBase, Pi.add_apply]
        split_ifs <;> simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        funext S
        simp only [pullBase, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp [Finset.mul_sum] <;> refine Finset.sum_congr rfl fun _ _ => ?_ <;>
          try (refine Finset.sum_congr rfl fun _ _ => ?_)
        all_goals ring }
def pullFull {n g : ℕ} (a : Fin n → ℂ) (x : Ext (n + n + g)) : Ext (1 + 1 + g) := fun U =>
  pullBase a (fun S => x (join S (fibrePart U))) (basePart U)
def pullFullL {n g : ℕ} (a : Fin n → ℂ) : Ext (n + n + g) →L[ℂ] Ext (1 + 1 + g) :=
  LinearMap.toContinuousLinearMap
    { toFun := pullFull a
      map_add' := fun x y => by
        funext U
        have := (pullBaseL a).map_add (fun S => x (join S (fibrePart U)))
          (fun S => y (join S (fibrePart U)))
        exact congrFun this (basePart U)
      map_smul' := fun c x => by
        funext U
        have := (pullBaseL a).map_smul c (fun S => x (join S (fibrePart U)))
        exact congrFun this (basePart U) }
def wedgeL {m : ℕ} (i : Fin m) : Ext m →L[ℂ] Ext m :=
  LinearMap.toContinuousLinearMap
    { toFun := wedge i
      map_add' := fun x y => by funext S; simp only [wedge, Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun c x => by
        funext S; simp only [wedge, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
def lamL {g : ℕ} (S : Finset (Fin (1 + 1))) : Ext (1 + 1 + g) →L[ℂ] Ext (1 + 1 + g) :=
  (if Fin.castAdd 1 (0 : Fin 1) ∈ S then wedgeL (dt g (0 : Fin 1)) else ContinuousLinearMap.id ℂ _).comp
    (if Fin.natAdd 1 (0 : Fin 1) ∈ S then wedgeL (dtb g (0 : Fin 1)) else ContinuousLinearMap.id ℂ _)
def rhoL {n g : ℕ} (S : Finset (Fin (1 + 1))) : Ext (1 + 1 + g) →L[ℂ] Ext (n + n + g) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w U => if basePart U = ∅ then w (join S (fibrePart U)) else 0
      map_add' := fun x y => by funext U; simp only [Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun c x => by funext U; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp }
def pullOp {n g : ℕ} (a : Fin n → ℂ) (K : Ext (n + n + g) →L[ℂ] Ext (n + n + g)) :
    Ext (1 + 1 + g) →L[ℂ] Ext (1 + 1 + g) :=
  ∑ S : Finset (Fin (1 + 1)), (lamL S).comp ((pullFullL a).comp (K.comp (rhoL S)))
end GlobalTheory.TorsionForm.OneVec


