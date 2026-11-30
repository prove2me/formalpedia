-- Prove2me | Definitions.hex_b7.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelPosOfCoprime
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelPosOfCoprime
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T22:35:58.76113+00:00
-- url     : https://prove2.me/theorems/b791ec30-d76d-5e2f-a032-a3b00d1ed89b
-- title:
--   Level Pos Of Coprime
-- statement:
--   Definitions and structural lemmas for Level Pos Of Coprime, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelPosOfCoprime.lean

import Mathlib
import Definitions.hex_02.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCompactOfMEqOne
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
variable {p : ℕ} [Fact p.Prime] {D : Datum p} {R : Type} [CommRing R] {S : Scheme.{0}}
theorem TateIsoO.ev_nsmul {k : Type} [Field k] {Q : Type} [Group Q] {act : D.O → Q → Q}
    {e : ℕ → Q → Q → kˣ → Prop} (I : TateIsoO D k Q act e) (n m : ℕ) (x : D.La) :
    I.ev n (m • x) = I.ev n x ^ m := by
  let f : D.La →+ Additive Q := AddMonoidHom.mk' (fun x => Additive.ofMul (I.ev n x)) fun x y => by
    simp [I.add]
  exact congrArg Additive.toMul (map_nsmul f m x)
theorem levelPos_of_coprime {N' : ℕ} (hc : N'.Coprime p) : 0 < N' := by
  rcases Nat.eq_zero_or_pos N' with h | h
  · subst h
    exact absurd ((Nat.coprime_zero_left p).1 hc) (Fact.out : p.Prime).one_lt.ne'
  · exact h
def Obj.forget {b : Base D R} {N' : ℕ} {s : S ⟶ Sp R} (o : Obj b N' s) (N : ℕ) (hd : N ∣ N')
    (hc : N'.Coprime p) : Obj b N s where
  A := o.A
  ab := o.ab
  act := o.act
  P := o.P
  isLB := o.isLB
  rig₁ := o.rig₁
  rig₂ := o.rig₂
  symm := o.symm
  ample := o.ample
  kerP := o.kerP
  rosati := o.rosati
  lie := o.lie
  lieRank := o.lieRank
  eta y := o.eta ((N' / N) • y)
  eta_add x y := by rw [smul_add, o.eta_add]
  eta_lin c x := by rw [smul_comm, o.eta_lin]
  eta_ker x := by rw [smul_smul, Nat.div_mul_cancel hd, o.eta_ker]
  geom k _ _ x β h := by
    obtain ⟨I, hI⟩ := o.geom k x β h
    have hN' := levelPos_of_coprime hc
    have hN : 0 < N := Nat.pos_of_dvd_of_pos hd hN'
    have hk : 0 < N' / N := Nat.div_pos (Nat.le_of_dvd hN' hd) hN
    refine ⟨I, fun y => ?_⟩
    rw [hI, I.ev_nsmul]
    have := I.tower N (N' / N) hN hk (by rw [Nat.mul_div_cancel' hd]; exact hc) y
    rwa [Nat.mul_div_cancel' hd] at this
def IsLift {b : Base D R} {N : ℕ} {s : S ⟶ Sp R} (o : Obj b N s) (N' : ℕ) (T : Over S)
    (lv : D.La → (T ⟶ o.A)) : Prop :=
  (∀ x y, lv (x + y) = lv x * lv y) ∧
  (∀ x, lv (N' • x) = 1) ∧
  (∀ (c : D.O) x, lv (c • x) = lv x ≫ o.act.act c) ∧
  (∀ x, lv ((N' / N) • x) = toUnit T ≫ o.eta x) ∧
  ∀ (k : Type) [Field k] [IsAlgClosed k] (x : Sp k ⟶ T.left),
    ∃ I : TateIsoO D k (Over.mk (x ≫ T.hom) ⟶ o.A) (fun c g => g ≫ o.act.act c)
        (fun n g g' z => Out.WeilIs o.A (o.P.pull (lift (𝟙 o.A) (𝟙 o.A)).left) n g g' (unitOn z)),
      ∀ y, (Over.homMk x rfl : Over.mk (x ≫ T.hom) ⟶ T) ≫ lv y = I.ev N' y
end GlobalTheory.UPel.HT


