-- Prove2me | solution 1 for GlobalTheory.ZH.TestSpan.bdd_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:39:13.360231+00:00
-- url     : https://prove2.me/submissions/284bb016-183a-4994-baa8-cf80826d3662

import Mathlib
import Definitions.hex_28.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBasisLatticeNear
import Definitions.hex_9b.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AddHomExtSingle
import Definitions.hex_72.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAdaptedBasisTestLattice
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_28.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NormMulLeOfIrreducible
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.TestSpan
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω}
variable {p : ℕ} [Fact p.Prime] (y₀ : S.R →+* PadicAlgCl p)
namespace GlobalTheory.ZH.TestSpan
theorem _root_.solution (φ : o →+* OO p) (hφ : ∀ a, (φ a : PadicAlgCl p) = y₀ (algebraMap o S.R a))
    (hev : ∀ a h : S.Gam, ∃ e : ℕ, ∀ i, ∑ n, algebraMap o Ω (S.ρ a n i) * S.ev h n =
      algebraMap o Ω (S.ζ ^ e) * S.ev (h + S.r • a) i)
    (H : AddSubgroup S.Gam) (δ : ℝ) (hδ : 0 ≤ δ) (h : S.Gam) (hh : h ∈ H) (e : S.J → PadicAlgCl p)
    (he : e ∈ bdd y₀ H δ hδ) : (((S.ρ h).map φ).map (OO p).subtype).mulVec e ∈ bdd y₀ H δ hδ := by
  intro a ha
  obtain ⟨k, hk⟩ := hev h a
  have h1 : ∀ i, ∑ n, (φ (S.ρ h n i) : PadicAlgCl p) * y₀ ⟨S.ev a n, S.ev_mem a n⟩ =
      (φ (S.ζ ^ k) : PadicAlgCl p) * y₀ ⟨S.ev (a + S.r • h) i, S.ev_mem _ i⟩ := fun i => by
    simp only [hφ, ← map_mul, ← map_sum]
    congr 1
    apply Subtype.ext
    simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul]
    exact hk i
  have h2 : (((S.ρ h).map φ).map (OO p).subtype).mulVec e ⬝ᵥ (fun i => y₀ ⟨S.ev a i, S.ev_mem a i⟩) =
      (φ (S.ζ ^ k) • e) ⬝ᵥ (fun i => y₀ ⟨S.ev (a + S.r • h) i, S.ev_mem _ i⟩) := by
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ = ((φ (S.ζ ^ k) : PadicAlgCl p) * e i) * _
    rw [mul_right_comm, ← h1 i, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    change (φ (S.ρ h n i) : PadicAlgCl p) * e i * _ = _
    ring
  rw [h2]
  exact (bdd y₀ H δ hδ).smul_mem _ he _ (H.add_mem ha (H.nsmul_mem hh _))
end GlobalTheory.ZH.TestSpan
