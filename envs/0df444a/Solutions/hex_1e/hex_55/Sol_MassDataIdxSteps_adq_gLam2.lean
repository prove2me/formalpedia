-- Prove2me | solution 1 for MassDataIdxSteps.adq_gLam2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:08:20.623506+00:00
-- url     : https://prove2.me/submissions/7e57c1f9-7a83-4528-b20d-69e848cd7648

import Definitions.hex_6f.hex_7a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_MatRMulMatC
import Definitions.hex_64.hex_30.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ParabolicImageOfBasisAdapted
import Definitions.hex_f9.hex_c2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_InGMulInt
import Definitions.hex_8d.hex_81.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_FrameStd
import Definitions.hex_20.hex_9d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_AdqHRRatV
import Theorems.hex_ab.hex_c6.Thm_MassDataIdxSteps_latRhs_iff
import Theorems.hex_04.hex_4e.Thm_MassDataIdxSteps_secondCoords_add
import Theorems.hex_c9.hex_6a.Thm_MassDataIdxSteps_secondCoords_smul_integer
import Theorems.hex_80.hex_1c.Thm_PIW_MassDataColumns_g_eq_gOf_mul_unit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge MassDataIdxStIm MassDataIdxRed MassDataIdxSpl Matrix
  MassDataIdxFrA MassDataIdxAdA PIW.MassDataColumns
open scoped TensorProduct
variable {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (u : D.what₂.Word) (p : TypX X)
  (θ : TpX X p ≃ₐ[FpX X p] FpX X p × FpX X p) (Q : GL (IdxD D) (FpX X p))
namespace MassDataIdxSteps
theorem _root_.solution (hL : LatBasis X p θ (reindex₂ X p Q)) (v : Fin X.B.I.n → TpX X p) (hv : v ∈ gLam X p)
    (s : IdxD D) : ∃ y : OvA X p, crd2 X p θ Q v s = ((gOf p : ℕ) : FpX X p) * (y : FpX X p) := by
  obtain ⟨w, hw⟩ := PIW.MassDataColumns.g_eq_gOf_mul_unit X p
  have key : ∀ x ∈ latLoc (E := X.B.I.E) p.1 (X.B.I.L : Set (Fin X.B.I.n → X.B.I.E)),
      MassDataIdxFrA.IntVec (OvA X p) (crd2 X p θ Q x) :=
    fun x hx => ((latRhs_iff X p θ Q x).mp ((hL x).mp hx)).2
  revert s
  refine Submodule.smul_induction_on hv ?_ ?_
  · intro r hr n hn s
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hr
    refine ⟨c * (w : OvA X p) * ⟨crd2 X p θ Q n s, key n hn s⟩, ?_⟩
    rw [secondCoords_smul_integer]
    change ((c * ((X.B.g : ℕ) : OvA X p) : OvA X p) : FpX X p) * crd2 X p θ Q n s = _
    rw [hw]
    push_cast
    ring
  · intro x y hx hy s
    obtain ⟨a, ha⟩ := hx s
    obtain ⟨b, hb'⟩ := hy s
    refine ⟨a + b, ?_⟩
    rw [secondCoords_add, Pi.add_apply, ha, hb']
    push_cast
    ring
end MassDataIdxSteps
