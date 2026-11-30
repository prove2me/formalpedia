-- Prove2me | solution 1 for PositivityTheory.Xgn.TestGroupPoint.cubN_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T03:36:14.994233+00:00
-- url     : https://prove2.me/submissions/cd893ecb-d5bd-44bf-87e4-a18633c22ec9

import Mathlib
import Definitions.hex_72.hex_1c.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_WeilfunCore
import Definitions.hex_24.hex_ad.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_CubNMulOfPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace PositivityTheory.Xgn.TestGroupPoint
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor PositivityTheory.HtPt.Weilfun
section Alg
variable {A U : Type} [CommGroup A] [CommGroup U] {θ : A → A → A → U}
private theorem cubN_succ_chow_mahler_families (k : ℕ) (a m x : A) :
    cubN θ (k + 1) a m x = cubN θ k a m x * θ (a * m ^ k) m x := by
  simp only [cubN, Finset.prod_range_succ]
private theorem cubN_eq_theta_pow_mul_cubN_one (h : IsCub θ) (k : ℕ) (a x z : A) :
    cubN θ k a x z = θ a (x ^ k) z * cubN θ k 1 x z := by
  induction k with
  | zero =>
    have e : θ a 1 z = 1 := by rw [h.s01, h.face]
    simp [cubN, e]
  | succ k ih =>
    rw [cubN_succ_chow_mahler_families k a, cubN_succ_chow_mahler_families k 1, ih, _root_.one_mul]
    have c := h.coc a (x ^ k) x z
    rw [← pow_succ] at c
    calc θ a (x ^ k) z * cubN θ k 1 x z * θ (a * x ^ k) x z
        = cubN θ k 1 x z * (θ (a * x ^ k) x z * θ a (x ^ k) z) := by ac_rfl
      _ = cubN θ k 1 x z * (θ a (x ^ (k + 1)) z * θ (x ^ k) x z) := by rw [c]
      _ = _ := by ac_rfl
private theorem theta_pow_mul_prod_range_eq_prod (h : IsCub θ) (a x y : A) (M : ℕ) :
    θ a x (y ^ M) * ∏ j ∈ Finset.range M, θ (y ^ j) x y = ∏ j ∈ Finset.range M, θ (a * y ^ j) x y := by
  induction M with
  | zero =>
    rw [pow_zero, Finset.prod_range_zero, Finset.prod_range_zero, _root_.mul_one, h.s12, h.s01, h.face]
  | succ M ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, ← ih]
    have c := h.coc a (y ^ M) y x
    rw [← pow_succ, h.s12 (a * y ^ M) y x, h.s12 a (y ^ M) x, h.s12 a (y ^ (M + 1)) x,
      h.s12 (y ^ M) y x] at c
    calc θ a x (y ^ (M + 1)) * ((∏ j ∈ Finset.range M, θ (y ^ j) x y) * θ (y ^ M) x y)
        = (∏ j ∈ Finset.range M, θ (y ^ j) x y) * (θ a x (y ^ (M + 1)) * θ (y ^ M) x y) := by ac_rfl
      _ = (∏ j ∈ Finset.range M, θ (y ^ j) x y) * (θ (a * y ^ M) x y * θ a x (y ^ M)) := by rw [c]
      _ = _ := by ac_rfl
end Alg
attribute [local instance] Over.cartesianMonoidalCategory
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G] {L : RigLB G}
end PositivityTheory.Xgn.TestGroupPoint
end
end

set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TestGroupPoint
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor PositivityTheory.HtPt.Weilfun
variable {A U : Type} [CommGroup A] [CommGroup U] {θ : A → A → A → U}
namespace PositivityTheory.Xgn.TestGroupPoint
theorem _root_.solution (h : IsCub θ) (N M : ℕ) {x : A} (hx : x ^ N = 1) (y : A) :
    cubN θ N 1 x (y ^ M) * cubN θ M 1 y x ^ N = cubN θ N 1 x y ^ M := by
  have hD : cubN θ M 1 y x = ∏ j ∈ Finset.range M, θ (y ^ j) x y := by
    unfold cubN
    exact Finset.prod_congr rfl fun j _ => by rw [_root_.one_mul, h.s12]
  have hC : cubN θ N 1 x (y ^ M) * cubN θ M 1 y x ^ N =
      ∏ i ∈ Finset.range N, ∏ j ∈ Finset.range M, θ (x ^ i * y ^ j) x y := by
    rw [hD, show (∏ j ∈ Finset.range M, θ (y ^ j) x y) ^ N =
        ∏ _i ∈ Finset.range N, ∏ j ∈ Finset.range M, θ (y ^ j) x y by
      rw [Finset.prod_const, Finset.card_range]]
    unfold cubN
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [_root_.one_mul, theta_pow_mul_prod_range_eq_prod h]
  rw [hC, Finset.prod_comm,
    show cubN θ N 1 x y ^ M = ∏ _j ∈ Finset.range M, cubN θ N 1 x y by
      rw [Finset.prod_const, Finset.card_range]]
  refine Finset.prod_congr rfl fun j _ => ?_
  have e := cubN_eq_theta_pow_mul_cubN_one h N (y ^ j) x y
  rw [hx, h.s01 (y ^ j) 1 y, h.face, _root_.one_mul] at e
  rw [← e]
  unfold cubN
  exact Finset.prod_congr rfl fun i _ => by rw [mul_comm]
end PositivityTheory.Xgn.TestGroupPoint
