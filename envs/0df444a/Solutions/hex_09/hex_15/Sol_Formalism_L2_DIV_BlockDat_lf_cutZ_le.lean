-- Prove2me | solution 1 for Formalism.L2.DIV.BlockDat.lf_cutZ_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:53:56.081212+00:00
-- url     : https://prove2.me/submissions/d06e5dea-c93e-4c0c-a698-5f0f8247d0b7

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
import Theorems.hex_f3.hex_f8.Thm_Formalism_L2_DIV_BlockDat_lf_lPr_lE
import Theorems.hex_14.hex_07.Thm_Formalism_L2_DIV_BlockDat_lf_cut_nab
import Theorems.hex_9e.hex_c8.Thm_Formalism_DivisionValues_exponent_index_lattice_mem_cutLat
import Theorems.hex_26.hex_20.Thm_Formalism_DivisionValues_exponent_index_lattice_mem_matLat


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
theorem _root_.solution (h : BlockHyp B ℓ v0 s) : B.cutZ ℓ Z ≤ B.Tl ℓ Z := by
  intro z hz
  rw [← lf_cut_nab (Z := Z) h, exponent_index_lattice.mem_cutLat] at hz
  refine (exponent_index_lattice.mem_matLat _ _ _).2 ⟨_, hz, ?_⟩
  rw [Matrix.mulVec_mulVec, lf_lPr_lE (Z := Z) h, Matrix.one_mulVec]
end Formalism.L2.DIV.BlockDat
