-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.InvDer.JetCmp.jet_cmp_ring
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:43:27.960404+00:00
-- url     : https://prove2.me/submissions/4dcd8d3b-6586-44e7-81ce-9f94f1d9e4b3

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_7c.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SpecMapCompAppLE
import Definitions.hex_08.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SectionRatioOverlap
import Theorems.hex_48.hex_80.Thm_GlobalTheory_CompanionTheory_Ar_InvDer_JetCmp_iter_sum
import Theorems.hex_ba.hex_96.Thm_GlobalTheory_CompanionTheory_Ar_InvDer_JetCmp_iter_const_mul
import Theorems.hex_f5.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_InvDer_jet_mul_of_vanish
import Theorems.hex_d5.hex_30.Thm_GlobalTheory_CompanionTheory_Ar_InvDer_jet_vanish_of_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
open GlobalTheory.CompanionTheory.Ar.InvDer
open scoped Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.InvDer GlobalTheory.CompanionTheory.Ar.InvDer.JetCmp
namespace GlobalTheory.CompanionTheory.Ar.InvDer.JetCmp
theorem _root_.solution {B K : Type} [CommRing B] [Field K] (D : B →+ B)
    (hD : ∀ a b, D (a * b) = a * D b + b * D a) (e : B →+* K) (r : ℕ) (c a a' : Fin r → B) (u : B)
    (hc : ∀ j g, D (c j * g) = c j * D g) (hu : e u ≠ 0) (ha : ∀ j, a j = u * a' j) (i : ℕ)
    (h : ∀ k < i, ∑ j, e (c j) * e (D^[k] (a j)) = 0) :
    ∑ j, e (c j) * e (D^[i] (a j)) = e u * ∑ j, e (c j) * e (D^[i] (a' j)) := by
  have hval : ∀ (b : Fin r → B) (k : ℕ), e (D^[k] (∑ j, c j * b j)) = ∑ j, e (c j) * e (D^[k] (b j)) := by
    intro b k
    rw [iter_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [iter_const_mul D (c j) (hc j), map_mul]
  have hΦ : ∑ j, c j * a j = u * ∑ j, c j * a' j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ha j]; ring
  have h1 : ∀ k < i, e (D^[k] (u * ∑ j, c j * a' j)) = 0 := by
    intro k hk
    rw [← hΦ, hval]; exact h k hk
  have h2 := jet_vanish_of_mul D hD e u _ hu i h1
  have h3 := jet_mul_of_vanish D hD e i u _ h2
  rw [← hΦ, hval, hval] at h3
  exact h3
end GlobalTheory.CompanionTheory.Ar.InvDer.JetCmp
