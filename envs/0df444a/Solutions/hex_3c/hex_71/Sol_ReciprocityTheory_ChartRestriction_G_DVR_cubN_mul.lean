-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.DVR.cubN_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T08:05:12.310309+00:00
-- url     : https://prove2.me/submissions/b37aa655-35d0-48eb-aa57-36373944c062

import Definitions.hex_32.hex_09.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_XValuePf
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_fe.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullFEPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.DVR
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace ReciprocityTheory.ChartRestriction.G.DVR
theorem _root_.solution {A U : Type} [CommGroup A] [CommGroup U] {θ : A → A → A → U} (h : IsCub θ) (k n : ℕ) (b m x : A) :
    cubN θ (k * n) b m x = cubN θ k b (m ^ n) x * cubN θ n 1 m x ^ k := by
  have L : ∀ (c : A) (n : ℕ), ∏ l ∈ Finset.range n, θ (c * m ^ l) m x =
      θ c (m ^ n) x * ∏ l ∈ Finset.range n, θ (m ^ l) m x := by
    intro c n
    induction n with
    | zero => simp [h.s01 c 1 x, h.face]
    | succ n ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ, ih, pow_succ]
      have e := h.coc c (m ^ n) m x
      calc θ c (m ^ n) x * (∏ l ∈ Finset.range n, θ (m ^ l) m x) * θ (c * m ^ n) m x
          = (∏ l ∈ Finset.range n, θ (m ^ l) m x) * (θ (c * m ^ n) m x * θ c (m ^ n) x) := by
            first | ac_rfl | simp only [_root_.mul_comm, _root_.mul_left_comm, _root_.mul_assoc]
        _ = (∏ l ∈ Finset.range n, θ (m ^ l) m x) * (θ c (m ^ n * m) x * θ (m ^ n) m x) := by rw [e]
        _ = θ c (m ^ n * m) x * ((∏ l ∈ Finset.range n, θ (m ^ l) m x) * θ (m ^ n) m x) := by
            first | ac_rfl | simp only [_root_.mul_comm, _root_.mul_left_comm, _root_.mul_assoc]
  unfold cubN
  try simp only [_root_.one_mul]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Finset.prod_range_add, ih, Finset.prod_range_succ]
    have e2 : ∏ l ∈ Finset.range n, θ (b * m ^ (k * n + l)) m x =
        ∏ l ∈ Finset.range n, θ (b * (m ^ n) ^ k * m ^ l) m x := by
      refine Finset.prod_congr rfl fun l _ => ?_
      rw [pow_add, ← pow_mul, _root_.mul_comm n k, _root_.mul_assoc]
    simp only [e2]
    rw [L (b * (m ^ n) ^ k) n, pow_succ]
    first | ac_rfl | simp only [_root_.mul_comm, _root_.mul_left_comm, _root_.mul_assoc] | simp only [_root_.one_mul, _root_.mul_comm, _root_.mul_left_comm, _root_.mul_assoc]
end ReciprocityTheory.ChartRestriction.G.DVR
