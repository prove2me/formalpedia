-- Prove2me | Definitions.hex_94.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompPowPts
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompPowPts
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T22:38:29.808489+00:00
-- url     : https://prove2.me/theorems/94785fcd-87eb-46f3-a94b-a3e1e0a0e31c
-- title:
--   Comp Pow Pts
-- statement:
--   Definitions and structural lemmas for Comp Pow Pts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompPowPts.lean

import Mathlib
import Definitions.hex_4b.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToRepFam
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.UPel.HT
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {p : ℕ} [Fact p.Prime] {D : Datum p} {R : Type} [CommRing R]
theorem Obj.eta_zero {b : Base D R} {N : ℕ} {S : Scheme.{0}} {s : S ⟶ Sp R} (o : Obj b N s) : o.eta 0 = 1 := by
  have h := o.eta_add 0 0
  rw [add_zero] at h
  exact left_eq_mul.mp h |>.symm ▸ rfl
theorem Obj.eta_nsmul {b : Base D R} {N : ℕ} {S : Scheme.{0}} {s : S ⟶ Sp R} (o : Obj b N s) (k : ℕ) (y : D.La) :
    o.eta (k • y) = o.eta y ^ k := by
  induction k with
  | zero => rw [zero_smul, pow_zero, o.eta_zero]
  | succ k ih => rw [succ_nsmul, o.eta_add, ih, pow_succ]
theorem comp_pow_pts {S : Scheme.{0}} {A T T' : Over S} [GrpObj A] (f : T' ⟶ T) (e : T ⟶ A) (k : ℕ) :
    f ≫ e ^ k = (f ≫ e) ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, comp_one]
  | succ k ih => rw [pow_succ, pow_succ, comp_mul, ih]
def Obj.lower {b : Base D R} {N M₁ : ℕ} {S : Scheme.{0}} {s : S ⟶ Sp R} (hN : 0 < N) (hM : 0 < M₁)
    (hc : (N * M₁).Coprime p) (o : Obj b (N * M₁) s) : Obj b N s :=
  { o with
    eta := fun y => o.eta (M₁ • y)
    eta_add := fun x y => by rw [smul_add]; exact o.eta_add _ _
    eta_lin := fun c x => by rw [smul_comm]; exact o.eta_lin _ _
    eta_ker := fun x => by rw [smul_smul, Nat.mul_comm M₁ N]; exact o.eta_ker x
    geom := fun k _ _ x β hx => by
      obtain ⟨I, hI⟩ := o.geom k x β hx
      refine ⟨I, fun y => ?_⟩
      rw [o.eta_nsmul, comp_pow_pts, hI, I.tower N M₁ hN hM hc] }
def ObjMap.lower {b : Base D R} {N M₁ : ℕ} {S S' : Scheme.{0}} {s : S ⟶ Sp R} {s' : S' ⟶ Sp R}
    (hN : 0 < N) (hM : 0 < M₁) (hc : (N * M₁).Coprime p) {o' : Obj b (N * M₁) s'} {o : Obj b (N * M₁) s}
    {f : S' ⟶ S} (m : ObjMap o' o f) : ObjMap (o'.lower hN hM hc) (o.lower hN hM hc) f :=
  { m with eta := fun y => m.eta (M₁ • y) }
end GlobalTheory.UPel.HT


