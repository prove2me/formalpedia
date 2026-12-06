-- Prove2me | solution 1 for Formalism.L2.Col.MramH_muMax_le
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:41:08.538816+00:00
-- url     : https://prove2.me/submissions/0e43673e-84af-4295-a0d0-d2fcb4db5b96

import Mathlib
import Definitions.hex_f3.hex_2b.Def_Formalism_LocalToGlobal_Columns_ToHLat
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_dc.hex_f7.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ClassSumDualGeOfFamily
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
import Definitions.hex_0f.hex_89.Def_Formalism_LocalToGlobal_Columns_RowFormsGood
import Definitions.hex_10.hex_b2.Def_Formalism_LocalToGlobal_Columns_ColFormsInst
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Theorems.hex_96.hex_f0.Thm_Formalism_L2_Col_GSD_PosH_muMax_sub_le
import Theorems.hex_12.hex_2b.Thm_Formalism_L2_Col_colPosH
import Theorems.hex_8a.hex_bb.Thm_Formalism_L2_Col_finrank_MramV_pos
import Theorems.hex_e2.hex_2a.Thm_Formalism_L2_Col_thl_ColL_isLattice
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.DivisionValues Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLatticesTheory
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m) (hX : X.Ok)
theorem solution (hPr : Pr.Ok) (hbig : 2 * X.f * R.k < Pr.g 0 - 1) (u : Pr.Word) (hT : 2 < Pr.T u) :
    (MramH W Ch hX u).muMax ≤ (Mu0H W Ch hX u).muMax := by
  have := hX.cplxK
  refine (colPosH W Ch hX u 0).muMax_sub_le (thl_ColL_isLattice W Ch hX u 0) (MramV W Ch u) ?_
  intro h0
  have h1 := finrank_MramV_pos W Ch hX hPr hbig u hT
  rw [h0, finrank_bot] at h1
  exact lt_irrefl _ h1
