-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MixZ.PtLenProof.isClosed_singleton_of_dim_closure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:28:31.055795+00:00
-- url     : https://prove2.me/submissions/0f1d9462-2462-4c55-b228-fb27308413b0

import Mathlib
import Definitions.hex_fa.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothHermCombLine
import Definitions.hex_f6.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ResidueFieldMapPtCoordSndM
import Definitions.hex_62.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MultiprojectivePrimeEqPointIdeal
import Definitions.hex_fd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FiniteResidueFieldOfIsClosedOfLocallyOfFiniteTyp
import Definitions.hex_19.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageInverse
import Definitions.hex_20.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PointIdealMultiprojectivePrime
import Definitions.hex_6d.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MixedPointLengthFormula
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.ProjSpace GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt
open GroundTheory.Arith.SchemeCoh GroundTheory.Arith.SchemeCoh.ProjSpace
open ReciprocityTheory.ChartRestriction.G.Geo (MRing IsMultiHomog geoNum charOf mCoordIdeal mConeMap)
open GlobalTheory.CompanionTheory.MPDict
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MixZ GlobalTheory.CompanionTheory.MixZ.PtLenProof
namespace GlobalTheory.CompanionTheory.MixZ.PtLenProof
theorem _root_.solution {Y : Type*} [TopologicalSpace Y] [T0Space Y] (z : Y)
    (h : topologicalKrullDim (closure ({z} : Set Y)) = (0 : ℕ)) : IsClosed ({z} : Set Y) := by
  by_contra hne
  have hne' : closure ({z} : Set Y) ≠ {z} := fun e => hne (e ▸ isClosed_closure)
  obtain ⟨y, hy, hyz⟩ : ∃ y ∈ closure ({z} : Set Y), y ≠ z := by
    by_contra hall
    push_neg at hall
    exact hne' (Set.Subset.antisymm (fun y hy => hall y hy) subset_closure)
  let T := closure ({z} : Set Y)
  let z' : T := ⟨z, subset_closure rfl⟩
  let y' : T := ⟨y, hy⟩
  have hzy : z' ⤳ y' := (subtype_specializes_iff _ _).2 (specializes_iff_mem_closure.2 hy)
  let A : IrreducibleCloseds T := ⟨closure {y'}, isIrreducible_singleton.closure, isClosed_closure⟩
  let B : IrreducibleCloseds T := ⟨closure {z'}, isIrreducible_singleton.closure, isClosed_closure⟩
  have hAB : A < B := by
    refine lt_of_le_of_ne (fun w hw => ?_) fun e => hyz ?_
    · exact closure_minimal (Set.singleton_subset_iff.2 (specializes_iff_mem_closure.1 hzy)) isClosed_closure hw
    · have h1 : z' ∈ closure ({y'} : Set T) := by
        have : (B : Set T) = A := congrArg (fun C : IrreducibleCloseds T => (C : Set T)) e.symm
        have h2 : z' ∈ (B : Set T) := subset_closure rfl
        rwa [this] at h2
      have h3 : y' ⤳ z' := specializes_iff_mem_closure.2 h1
      exact congrArg Subtype.val (h3.antisymm hzy).eq
  have h0 : Order.krullDim (IrreducibleCloseds T) ≤ 0 := by
    have : topologicalKrullDim T = Order.krullDim (IrreducibleCloseds T) := rfl
    rw [← this, h]
    rfl
  exact (Order.krullDim_nonpos_iff_forall_isMax.1 h0 A).not_lt hAB
end GlobalTheory.CompanionTheory.MixZ.PtLenProof
