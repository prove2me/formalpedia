-- Prove2me | solution 1 for GlobalTheory.Mem.LiftTheta.exists_thTie_of_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T22:22:38.057511+00:00
-- url     : https://prove2.me/submissions/a9fbbb92-8064-4ffc-90bd-b9063d93afa5

import Mathlib
import Definitions.hex_f6.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMtTieCoord
import Definitions.hex_e2.hex_62.Def_Formalism_LocalToGlobal_Divisibility_RowSideTie
import Definitions.hex_96.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftMatrixComputesLiftRational
import Theorems.hex_1a.hex_08.Thm_GlobalTheory_Mem_LiftTheta_liftMatrix_computes_lift_rational
import Theorems.hex_e3.hex_85.Thm_GlobalTheory_Mem_LiftTheta_thTie_of_clauses
import Theorems.hex_97.hex_34.Thm_GlobalTheory_Mem_LiftTheta_goodForm_li
import Theorems.hex_8b.hex_86.Thm_GlobalTheory_Mem_LiftTheta_goodForm_span
import Theorems.hex_7d.hex_17.Thm_GlobalTheory_Mem_LiftTheta_mem_image_iff
import Theorems.hex_61.hex_89.Thm_GlobalTheory_Mem_LiftTheta_liftWeight_complexPoint_eq_twist
import Theorems.hex_6b.hex_b2.Thm_GlobalTheory_Mem_LiftTheta_levelFormCoordinateMap_levelZero
import Theorems.hex_59.hex_cf.Thm_GlobalTheory_Mem_RowsTieSum_eW_injective
import Theorems.hex_f3.hex_7a.Thm_GlobalTheory_Mem_RowsTie_eW_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.DivisionValues
open Formalism.IndefR.Cx
open scoped InnerProductSpace Matrix
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LiftTheta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
variable (R : RealDat D A Ks) (F : Face D A)
set_option maxHeartbeats 1000000
namespace GlobalTheory.Mem.LiftTheta
theorem _root_.solution {s : ℕ} (X0 : BaseLevelRowSide D) (hOk : A.fam.Ok s) (hU : R.LUnif) (hL : R.LLevelW F) (hT : R.LTheta F)
    (hR : R.LRatTh F) (Y : RowsTie R F X0)
    (eMt : ∀ (i : Fin D.R.m) (t : T),
      (Fin (lDim D A F.P0 F.ψ0 i t) → D.what₂.LL) ≃ₗ[D.what₂.LL] D.what₂.MtL (Y.tup t) ((i : ℕ) + 1))
    (hM : MtTie D A F.P0 F.ψ0 (R.toCx F).zs Y.tup eMt)
    (hco : ∀ (i : Fin D.R.m) (t : T) x, Y.eV i t (D.what₂.jMt (Y.tup t) ((i : ℕ) + 1) (eMt i t x)) =
      R.jV i t (LiftForms.lvlForm (A.fam.L i t).S (A.fam.L i t).r (A.fam.lvlA F.P0 F.ψ0).P (A.fam.lvlA F.P0 F.ψ0).ψ x)) :
    ∃ jW, ThTie D A (P0 := F.P0) (ψ0 := F.ψ0) (Zs := (R.toCx F).zs) ((R.toCx F).data F.cr false) Y.tup eMt jW ∧
      ∀ i y, Y.eW i (jW i y) = goodForm R F false i y := by
  refine thTie_of_clauses hOk F.P0 F.ψ0 (R.toCx F).zs ((R.toCx F).data F.cr false) Y.tup eMt hM Y.eW Y.eW_injective
    (goodForm R F false) (goodForm_li R F hU false) (fun i => ?_) _ (mem_image_iff R F false) Y.eW_lat (fun i t z => ?_)
    (fun i t => ((R.toCx F).liftMat_bij F.cr false (RealDat.kForm hU false) (RealDat.ewNorm false) (RealDat.nP_pos false)
      (hT false) (hR false) i t).2)
  · exact (goodForm_span R F false i).trans ((hL false i _).trans (Y.eW_range i).symm)
  · have h1 := (liftWeight_complexPoint_eq_twist R F false i _).symm.trans (liftMatrix_computes_lift_rational (R.toCx F) F.cr false (hT false) (hR false) i t z)
    have h2 := (Y.theta_tie i t _).trans (congrArg (R.thG i t) ((hco i t _).trans
      (congrArg (R.jV i t) (levelFormCoordinateMap_levelZero F hOk (R.toCx F).zs i t z))))
    exact h1.trans h2.symm
end GlobalTheory.Mem.LiftTheta
