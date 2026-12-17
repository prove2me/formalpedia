-- Prove2me | solution 1 for GlobalTheory.T.weighted_boundary_divisor_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:50:15.392042+00:00
-- url     : https://prove2.me/submissions/ca6c5ebf-ab7e-4f3b-84dc-d6d454e4f15c

import Mathlib
import Definitions.hex_84.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightedBoundaryDivisorSum
import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_18.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MumfordUShimOf
import Definitions.hex_5d.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightedBoundaryDivisorSumStatement
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_c9.hex_af.Thm_GlobalTheory_RootWeight_sum_neg_smul_divOf_ex_eq_Lw
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {D : D7} (O : Setup D) (c : O.s.Comp) (la : D.what₂.Tau → Fin O.N → ℤ), ∑ x : DV.Rt D.what₂.Tau O.N, (-la x.1 x.2) • GlobalTheory.ShFam.Pad.divOf (O.Φ.C c) (O.ex x) = O.s.Lw O.L O.Φ c la := by
  first | exact @GlobalTheory.RootWeight.sum_neg_smul_divOf_ex_eq_Lw | exact GlobalTheory.RootWeight.sum_neg_smul_divOf_ex_eq_Lw | (intros; apply GlobalTheory.RootWeight.sum_neg_smul_divOf_ex_eq_Lw <;> assumption)
end _root_.GlobalTheory.T
