-- Prove2me | solution 1 for PositivityTheory.Xgn.TestLeafLattice.sub_mem_of_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:32:05.122315+00:00
-- url     : https://prove2.me/submissions/d5e20914-8df8-40ab-b94e-bd4361db3361

import Mathlib
import Definitions.hex_5e.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FromNAdd
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
import Definitions.hex_67.hex_03.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SymplecticPeriodMatrixIntegrality
import Definitions.hex_79.hex_36.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PolarisedAugmentationTheorem
import Definitions.hex_59.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsAddEquiv
import Definitions.hex_fd.hex_06.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_TestLeafLattice
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TestLeafLattice
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
namespace PositivityTheory.Xgn.TestLeafLattice
theorem _root_.solution {R : Type} [CommRing R] {p : ℕ} (hp : p.Prime) {n : ℕ} (hn : n ≠ 0) {x y z : R}
    (hx : x ^ p ^ n = x) (hy : y ^ p ^ n = y) (hz : z ^ p ^ n = z)
    (h : ∀ m, IsUnit (1 - (z - x - y) ^ (m + 1))) : z - x - y ∈ Ideal.span {(p : R)} := by
  obtain ⟨d, hd⟩ : ∃ d, d = z - x - y := ⟨_, rfl⟩
  rw [← hd] at h ⊢
  have hz' : z = (x + y) + d := by rw [hd]; ring
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq hp (x + y) d n
  obtain ⟨s, hs⟩ := exists_add_pow_prime_pow_eq hp x y n
  rw [← hz', hz, hs, hx, hy] at hr
  obtain ⟨m, hm⟩ : ∃ m, p ^ n = m + 2 := by
    have := Nat.one_lt_pow hn hp.one_lt
    exact ⟨p ^ n - 2, by omega⟩
  have h1 : d * (1 - d ^ (m + 1)) ∈ Ideal.span {(p : R)} := by
    rw [Ideal.mem_span_singleton']
    refine ⟨x * y * s + (x + y) * d * r, ?_⟩
    rw [hm] at hr
    linear_combination -hd - hr
  exact (Ideal.mul_unit_mem_iff_mem _ (h m)).1 h1
end PositivityTheory.Xgn.TestLeafLattice
