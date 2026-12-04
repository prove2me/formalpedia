-- Prove2me | Definitions.hex_fb.hex_73.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SumMulFG
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_SumMulFG
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T15:31:45.241686+00:00
-- url     : https://prove2.me/theorems/fb73741f-5ee6-5ad6-9c17-37ad6ef70d76
-- title:
--   Sum Mul FG
-- statement:
--   Definitions and structural lemmas for Sum Mul FG, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SumMulFG.lean

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_f3.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ScaleGenIsGen
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_50.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsTwistBasisOffPrime
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_d8.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPowerSectionOfChartFunctions
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_d5.hex_a4.Thm_GlobalTheory_AmpleLocal_Sc_pow
import Theorems.hex_72.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_inv
import Theorems.hex_81.hex_74.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_one
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_de.hex_32.Thm_GlobalTheory_Ex_Roots_pow
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_ca.hex_b9.Thm_GlobalTheory_HasQExpansion_pow
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_63.hex_ca.Thm_GlobalTheory_HasUnitLeadingExpansion_one
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_ec.hex_e8.Thm_GlobalTheory_ThetaCompare_Reg_inv
import Theorems.hex_7e.hex_d0.Thm_GlobalTheory_ThetaCompare_Reg_mul
import Theorems.hex_d9.hex_f5.Thm_GlobalTheory_ThetaCompare_Reg_pow
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_WeilMul_CommV_mul
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_ac.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_invGen_isGen
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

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
namespace GlobalTheory.CompanionTheory.Ar.Sl.Transl
variable {X : Scheme.{0}}
structure FG (M : LB X) (Y : Scheme.{0}) where

  K : Type
  [fin : Fintype K]

  φ : K → (Y ⟶ X)

  ε : K → ℤ

  t : LB.Gen (LB.LinComb M φ ε)
  ht : t.IsGen
attribute [instance] FG.fin
namespace FG
variable {M : LB X} {Y Y' Z : Scheme.{0}}
def sum (a : FG M Y) (U : Type) [CommGroup U] (h : (Y ⟶ X) → U) : U := ∏ k, h (a.φ k) ^ a.ε k
def v (a : FG M Y) (r : Z ⟶ Y) (z : Z) (J : (Z ⟶ X) → M.ι) : (Z.presheaf.stalk z)ˣ := val a.t r z J
def one : FG M Y := ⟨PEmpty, PEmpty.elim, PEmpty.elim, LB.oneGen M, fun _ _ => (map_one _).trans
  ((congrArg₂ (· * ·) (Fintype.prod_empty _) (map_one _)).trans (_root_.mul_one _)).symm⟩
def mul (a b : FG M Y) : FG M Y :=
  ⟨a.K ⊕ b.K, Sum.elim a.φ b.φ, Sum.elim a.ε b.ε, LB.mulGen M _ _ _ _ a.t b.t,
    DVR.mulGen_isGen _ _ _ _ _ _ _ a.ht b.ht⟩
def inv (a : FG M Y) : FG M Y := ⟨a.K, a.φ, fun k => -a.ε k, LB.invGen M _ _ a.t, DVR.invGen_isGen _ _ _ _ a.ht⟩
def pull (a : FG M Y) (h : Y' ⟶ Y) : FG M Y' :=
  ⟨a.K, fun k => h ≫ a.φ k, a.ε, LB.pullGen M _ _ a.t h, DVR.pullGen_isGen _ _ _ _ a.ht h⟩
def pow (a : FG M Y) (n : ℕ) : FG M Y := Nat.rec one (fun _ b => b.mul a) n
variable (U : Type) [CommGroup U]
variable {z : Z} {J : (Z ⟶ X) → M.ι}
end FG
end GlobalTheory.CompanionTheory.Ar.Sl.Transl
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Sl.Transl
section Pts
variable {S : Scheme.{0}} {G : Over S} [GrpObj G]
end Pts
def rigFG {S : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G] (P : RigLB G) : FG P.L (𝟙_ (Over S)).left :=
  ⟨PUnit, fun _ => eSec G, fun _ => 1, P.rig, P.rigGen⟩
def mulFG {S : Scheme.{0}} {G : Over S} [GrpObj G] {M : LB G.left} {N : ℕ}
    (w : LB.Gen (LB.LinComb M (K := Fin 2) ![((𝟙 G : G ⟶ G) ^ N).left, 𝟙 G.left] ![1, -((N : ℤ) ^ 2)])) (hw : w.IsGen) :
    FG M G.left := ⟨Fin 2, _, _, w, hw⟩
end GlobalTheory.CompanionTheory.Ar.Sl.Transl
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Sl.Transl
end GlobalTheory.CompanionTheory.Ar.Sl.Transl


