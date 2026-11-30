-- Prove2me | Definitions.hex_bd.hex_2d.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_UZGen
-- name    : Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_UZGen
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T14:06:46.436277+00:00
-- url     : https://prove2.me/theorems/bd2d7320-aae3-5690-bc41-a618b1b57beb
-- title:
--   UZGen
-- statement:
--   Definitions and structural lemmas for UZGen, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/UZGen.lean

import Mathlib
import Definitions.hex_fb.hex_c6.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerAdditivityDegreeZero
import Definitions.hex_49.hex_ea.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleGr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.V.Pf.V2.Calc
open IsLocalRing Filter
section
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
def GMod.quotsMk : (ts : List (Deg k × R)) → (F : GMod B R k) → F.M →ₗ[R] (F.quots ts).M
  | [], _ => LinearMap.id
  | (_, s) :: ts, F =>
      (GMod.quotsMk ts (F.quot s)).comp (LinearMap.range (LinearMap.lsmul R F.M s)).mkQ
def GMod.quot0Equiv (F : GMod B R k) (hF : DirectSum.IsInternal F.gr) (β : B) (m : Deg k) :
    (F.gr m ⧸ LinearMap.range (LinearMap.lsmul B (F.gr m) β)) ≃ₗ[B]
      (F.quot (algebraMap B R β)).gr m := by
  classical
  let N : Submodule R F.M := LinearMap.range (LinearMap.lsmul R F.M (algebraMap B R β))
  let f : F.gr m →ₗ[B] (F.gr m).map (N.mkQ.restrictScalars B) :=
    (N.mkQ.restrictScalars B).submoduleMap (F.gr m)
  have hf : Function.Surjective f := LinearMap.submoduleMap_surjective _ _
  have hk : LinearMap.range (LinearMap.lsmul B (F.gr m) β) = LinearMap.ker f := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      rw [LinearMap.mem_ker]
      apply Subtype.ext
      show N.mkQ ((β • y : F.gr m) : F.M) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨(y : F.M), by simp⟩
    · intro hx
      rw [LinearMap.mem_ker] at hx
      have hx1 : N.mkQ (x : F.M) = 0 := congrArg Subtype.val hx
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx1
      obtain ⟨y, hy⟩ := hx1
      obtain ⟨Y, rfl⟩ := hF.2 y
      have hy' : β • DirectSum.coeLinearMap F.gr Y = (x : F.M) := by
        rw [← hy]
        show _ = algebraMap B R β • (DirectSum.coeAddMonoidHom F.gr Y : F.M)
        rw [algebraMap_smul]
        rfl
      have h2 : DirectSum.coeLinearMap F.gr (β • Y) =
          DirectSum.coeLinearMap F.gr (DirectSum.lof B (Deg k) (fun i => F.gr i) m x) := by
        rw [map_smul, hy', DirectSum.coeLinearMap_lof]
      have h3 : β • Y = DirectSum.lof B (Deg k) (fun i => F.gr i) m x := hF.1 h2
      refine ⟨Y m, ?_⟩
      have h4 : (β • Y) m = (DirectSum.lof B (Deg k) (fun i => F.gr i) m x) m := by rw [h3]
      rw [DirectSum.lof_apply, DirectSum.smul_apply] at h4
      exact h4
  exact (Submodule.quotEquivOfEq _ _ hk).trans (f.quotKerEquivOfSurjective hf)
def GMod.ann0Equiv (F : GMod B R k) (β : B) (m : Deg k) :
    LinearMap.ker (LinearMap.lsmul B (F.gr m) β) ≃ₗ[B] (F.ann (algebraMap B R β) 0).gr m where
  toFun x := ⟨⟨(x.1 : F.M), by
      have := x.2
      rw [LinearMap.mem_ker] at this ⊢
      show algebraMap B R β • (x.1 : F.M) = 0
      rw [algebraMap_smul]
      exact congrArg Subtype.val this⟩, by
      show (x.1 : F.M) ∈ F.gr (m - 0)
      rw [sub_zero]
      exact x.1.2⟩
  invFun y := ⟨⟨(y.1.1 : F.M), by
      have : (y.1.1 : F.M) ∈ F.gr (m - 0) := y.2
      rwa [sub_zero] at this⟩, by
      have := y.1.2
      rw [LinearMap.mem_ker] at this ⊢
      apply Subtype.ext
      show β • (y.1.1 : F.M) = 0
      rw [← algebraMap_smul R β (y.1.1 : F.M)]
      exact this⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
end
end Formalism.MainNotions.V.Pf.V2.Calc


