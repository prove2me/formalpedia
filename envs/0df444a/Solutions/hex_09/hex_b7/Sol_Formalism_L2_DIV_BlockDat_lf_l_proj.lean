-- Prove2me | solution 1 for Formalism.L2.DIV.BlockDat.lf_l_proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:55:11.871793+00:00
-- url     : https://prove2.me/submissions/47a11d83-511d-4caf-81ac-d8a6ca60786a

import Mathlib
import Definitions.hex_dd.hex_d9.Def_Formalism_LocalToGlobal_Divisibility_LiftLat
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_a1.hex_60.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ConjugateWeightLatticeOfGeneral
import Definitions.hex_33.hex_5b.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_CommutingTwist
import Definitions.hex_dc.hex_f7.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ClassSumDualGeOfFamily
import Definitions.hex_78.hex_6c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IndexBasic
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_4e.hex_83.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_RamBasic
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Theorems.hex_8d.hex_d8.Thm_Formalism_L2_DIV_lf_orth_tower
import Theorems.hex_0b.hex_3b.Thm_Formalism_L2_DIV_BlockDat_lf_v_proj
import Theorems.hex_e8.hex_9b.Thm_Formalism_L2_DIV_BlockDat_lf_lvl_vE
import Theorems.hex_e1.hex_76.Thm_Formalism_L2_DIV_BlockDat_lf_HV_eq
import Theorems.hex_31.hex_b3.Thm_Formalism_L2_DIV_BlockDat_lf_card_inv_ne
import Theorems.hex_9d.hex_35.Thm_Formalism_L2_DIV_BlockDat_lf_z_proj
import Theorems.hex_f3.hex_f8.Thm_Formalism_L2_DIV_BlockDat_lf_lPr_lE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.L2.Indef
open Formalism.L2.DIV.BlockDat
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
  {B : BlockDat K G Pl0} {ℓ : Lvl K G} {Z : Submodule K B.S.Forms} {v0 : InfinitePlace K} {s : ℕ}
namespace Formalism.L2.DIV.BlockDat
theorem _root_.solution (h : BlockHyp B ℓ v0 s) : IsOrthProj (B.S.lvlH B.r ℓ.P ℓ.ψ) (B.lE ℓ Z) (B.lPr ℓ Z) := by
  refine ⟨lf_lPr_lE (Z := Z) h, ?_⟩
  have c2 := (lf_z_proj (Z := Z) h).2
  rw [lf_HV_eq] at c2
  exact lf_orth_tower B.S.H (B.S.lvlE B.r ℓ.P ℓ.ψ) (B.S.lvlPr B.r ℓ.P ℓ.ψ) (B.vE ℓ) (B.vPr ℓ) (B.zE ℓ Z) (B.Pq ℓ Z)
    _ lf_card_inv_ne (lf_v_proj h).1.2 c2 (lf_lvl_vE h)
end Formalism.L2.DIV.BlockDat
