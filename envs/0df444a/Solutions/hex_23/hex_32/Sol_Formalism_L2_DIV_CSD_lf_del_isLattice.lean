-- Prove2me | solution 1 for Formalism.L2.DIV.CSD.lf_del_isLattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:48:13.459005+00:00
-- url     : https://prove2.me/submissions/bab15d07-bb97-4462-bcfc-fa86ae0e4ed0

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
import Theorems.hex_c9.hex_64.Thm_Formalism_DivisionValues_exponent_index_lattice_hstar
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_6d.hex_1a.Thm_Formalism_HermitianLatticesTheory_dualLattice
import Theorems.hex_ac.hex_55.Thm_Formalism_L2_DIV_BlockDat_nab_lat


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
open Formalism.L2.DIV.CSD
variable {K : Type} [Field K] [NumberField K] [StarRing K] (S : CSD K)
namespace Formalism.L2.DIV.CSD
theorem _root_.solution {s : ℕ} (hS : S.Good s) (c : S.Cl) : Submodule.IsLattice K (S.Del c) := by
  refine ⟨(hS.nab_lat c).fg.of_le (hS.del_le c), ?_⟩
  have hD := (Formalism.HermitianLatticesTheory.dualLattice (𝓞 K) K S.V S.pair hS.symm hS.nondeg exponent_index_lattice.hstar (S.Nab c) (hS.nab_lat c)).1
  rw [eq_top_iff, ← hD.span_eq_top, Submodule.span_le]
  intro y hy
  have hs0 : (algebraMap (𝓞 K) K (s : 𝓞 K)) ≠ 0 := by
    rw [map_natCast]
    exact_mod_cast hS.s_pos.ne'
  have e : y = (algebraMap (𝓞 K) K (s : 𝓞 K))⁻¹ • ((s : 𝓞 K) • y) := by
    rw [← algebraMap_smul K (s : 𝓞 K) y, smul_smul, inv_mul_cancel₀ hs0, one_smul]
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (hS.dual_le c y hy))
end Formalism.L2.DIV.CSD
