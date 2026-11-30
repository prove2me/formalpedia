-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Sl.TorsArch.fi_compat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:49:29.493415+00:00
-- url     : https://prove2.me/submissions/f86a4033-25e8-4f13-9645-8e7cffc56ad3

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_61.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TorsionValueNormEqThetaNorm
import Theorems.hex_d9.hex_89.Thm_GlobalTheory_CompanionTheory_Ar_Sl_TorsArch_top_le_iff_pt
import Theorems.hex_f6.hex_f1.Thm_GlobalTheory_CompanionTheory_Ar_Sl_TorsArch_valF_eq
import Theorems.hex_24.hex_0d.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Sl_TorsArch_valAt__eq_dfd8b5072579
import Theorems.hex_69.hex_5c.Thm_GlobalTheory_CompanionTheory_Ar_Sl_TorsArch_valF_g_linComb
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb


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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.TorsArch
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G] {P : RigLB G} {z : Sp ℂ ⟶ S} {g : ℕ}
  (a : ArchFrame P z g)
namespace GlobalTheory.CompanionTheory.Ar.Sl.TorsArch
theorem _root_.solution {i i' : P.L.ι} {w : Fin g → ℂ} (h : a.pt w c0 ∈ P.L.U i) (h' : a.pt w c0 ∈ P.L.U i') :
    fi a i w = valF (a.pt w) (P.L.U i ⊓ P.L.U i') (P.L.g i i').val * fi a i' w := by
  have h0 : ⊤ ≤ (a.u.ex w).left ⁻¹ᵁ ((P.L.pull a.φ).U (fun _ => i) ⊓ (P.L.pull a.φ).U (fun _ => i')) :=
    (top_le_iff_pt (X := a.A.left) (a.u.ex w).left _).2
      ⟨Set.mem_iInter.2 fun _ => h, Set.mem_iInter.2 fun _ => h'⟩
  refine (a.u.fr_compat (fun _ => i) (fun _ => i') w h0).trans (congrArg (· * _) ?_)
  refine (valAt'_eq (X := a.A.left) (a.u.ex w).left _ h0 _).trans ?_
  refine (valF_eq (X := a.A.left) (a.u.ex w).left _ h0 _).symm.trans ?_
  refine (valF_g_linComb P.L (K := PUnit) (fun _ => a.φ) (fun _ => 1) (a.u.ex w).left (fun _ => i) (fun _ => i')
    (Set.mem_iInter.2 fun _ => h) (Set.mem_iInter.2 fun _ => h')).trans ?_
  rw [Fintype.prod_unique, zpow_one]
  rfl
end GlobalTheory.CompanionTheory.Ar.Sl.TorsArch
