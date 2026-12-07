-- Prove2me | solution 1 for GlobalTheory.FunObj.StdDatum.PhaseCong.entries_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:15:58.210246+00:00
-- url     : https://prove2.me/submissions/ebfedae0-bc5c-4f2a-894b-1e5374860e74

import Mathlib
import Definitions.hex_3f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetVecEq
import Definitions.hex_df.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpaceSelfDualPairAtMostLine
import Definitions.hex_bc.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_VacuumUnderAdelicPairModulusOne
import Definitions.hex_6d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryHeckeCharacterValues
import Definitions.hex_2a.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PtHomInjective
import Definitions.hex_3e.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfDualSkewIdealLatticeIsSelfDualStatement
import Definitions.hex_91.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerCongruentOfCommutatorPhaseEq
import Theorems.hex_92.hex_46.Thm_GlobalTheory_FunObj_StdDatum_PhaseCong_entries_of_YYl
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_3f.hex_f6.Thm_GlobalTheory_ConjCurve_mem_lamOf
import Theorems.hex_68.hex_ea.Thm_GlobalTheory_CurveLattice_lattice_of_curve
import Theorems.hex_6c.hex_d9.Thm_GlobalTheory_CurveLattice_mem_lamOf
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_39.hex_c6.Thm_GlobalTheory_InducedType_induced_type
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_99.hex_c0.Thm_GlobalTheory_ThetaLatticePoints_ptHom_injective
import Theorems.hex_fd.hex_13.Thm_GlobalTheory_ThetaLatticePoints_ptHom_smul
import Theorems.hex_1b.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_add_mem
import Theorems.hex_68.hex_eb.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_zero_mem
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Pointwise nonZeroDivisors
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples GlobalTheory.FunObj.SqNum GlobalTheory.NormSum GlobalTheory.FunObj.StdDatum
open GlobalTheory.Mem.Col2.SplitChar (finIdl)
noncomputable section
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.StdDatum GlobalTheory.FunObj.StdDatum.PhaseCong
variable {D : D7}
namespace GlobalTheory.FunObj.StdDatum.PhaseCong
theorem _root_.solution {δ : ℂ} (hc : Crv D ⊤ δ) {𝔪 : Ideal (𝓞 D.host.E)} (h𝔪 : 𝔪 ≠ ⊥) {a d : ℕ}
    (z : Matrix (Fin d) (Fin a) D.host.E)
    (hz : pt D (tor0 D ⊤ δ) δ z ∈ La D (tor0 D ⊤ δ) (stdL D a) (skewLat D 𝔪 d)) (i : Fin d) (j : Fin a) :
    z i j ∈ skewCoef D 𝔪 := by
  let S : AddSubgroup (Matrix (Fin d) (Fin a) D.host.E) :=
    { carrier := {z | ∀ i j, z i j ∈ skewCoef D 𝔪}
      zero_mem' := fun _ _ => (skewCoef D 𝔪).zero_mem
      add_mem' := fun ha hb i j => (skewCoef D 𝔪).add_mem (ha i j) (hb i j)
      neg_mem' := fun ha i j => (skewCoef D 𝔪).neg_mem (ha i j) }
  have hle : La D (tor0 D ⊤ δ) (stdL D a) (skewLat D 𝔪 d) ≤ S.map (GlobalTheory.ThetaLatticePoints.ptHom D ⊤ δ a d) := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨w, hw, A, hA, rfl⟩
    obtain ⟨c, -, rfl⟩ := (GlobalTheory.CurveLattice.mem_lamOf D ⊤ δ w).1 hw
    refine ⟨((c : D.host.K) : D.host.E) • A, fun i j => ?_, GlobalTheory.ThetaLatticePoints.ptHom_smul D ⊤ δ a d c A⟩
    have hint : IsIntegral ℤ ((c : D.host.K) : D.host.E) :=
      (RingOfIntegers.isIntegral_coe c).algebraMap (B := D.host.E)
    have := (skewCoef D 𝔪).smul_mem (⟨_, hint⟩ : 𝓞 D.host.E) (entries_of_YYl h𝔪 hA i j)
    rw [Matrix.smul_apply, smul_eq_mul]
    exact this
  have hδ : δ ≠ 0 := (GlobalTheory.CurveLattice.lattice_of_curve D (GlobalTheory.InducedType.induced_type D).1 ⊤ δ hc).2.1
  obtain ⟨z', hz', e⟩ := hle hz
  have : z' = z := GlobalTheory.ThetaLatticePoints.ptHom_injective D ⊤ hδ a d e
  exact this ▸ hz' i j
end GlobalTheory.FunObj.StdDatum.PhaseCong
