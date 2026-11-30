-- Prove2me | solution 1 for GlobalTheory.SenLines.nab_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:58:37.704971+00:00
-- url     : https://prove2.me/submissions/f3b57fab-217b-4f47-8117-1d6cc77c62cc

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_ba.hex_1e.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_DiagonalQuotientEigen
import Definitions.hex_97.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompletionLines
import Definitions.hex_bf.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InjectiveOfSpan
import Definitions.hex_a0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffEqOfApply
import Definitions.hex_41.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSubstInvariants
import Definitions.hex_b4.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvrComplete
import Definitions.hex_48.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPrimitiveRootCoeffRingOfGood
import Definitions.hex_f3.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemXSmulOfProjective
import Definitions.hex_ed.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBasisAddPiSmul
import Definitions.hex_6a.hex_37.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMatrixFrobenius
import Definitions.hex_f5.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharpolyOfDiagWith
import Theorems.hex_bb.hex_d8.Thm_GlobalTheory_SenLines_smul_th
import Theorems.hex_12.hex_bb.Thm_GlobalTheory_SenLines_th_inj
import Theorems.hex_c7.hex_0f.Thm_GlobalTheory_SenLines_cst_apply
import Theorems.hex_72.hex_41.Thm_GlobalTheory_SenLines_smul_unit_comm
import Theorems.hex_78.hex_d4.Thm_P2M_GlobalTheory_SenLines__D_zpow_b6b1dd25057f

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SenLines
open PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.AdmLoc GlobalTheory.IndefiniteRowSideFullHecke.DiagonalQuotientEigen TensorProduct
open GlobalTheory.WachTie.MatF
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) (T : LocLat G Qp LL O)
    (J : O⟦X⟧ →ₐ[O] O⟦X⟧) {r : ℕ} (b : Module.Basis (Fin r) (LetA O n) ↥(W.N T)) (i : ZMod n)
namespace GlobalTheory.SenLines
theorem _root_.solution {g : W.Gam} (hJ : QFrame W g J) (s : (O⟦X⟧)ˣ) (hs : W.γ₀ g (J X) = J X * J s)
    (Qu : W.EEˣ) (hQ : (Qu : W.EE) = algebraMap (LetA O n) W.EE (qΔ W)) (j : ℤ)
    {a : LetA O n} {a₀ : O⟦X⟧} (ha : a i = J a₀) {c c' d : Fin r → O⟦X⟧}
    (hd : W.γD T g (th W T J b i c) = th W T J b i d) :
    (a * W.π₀) • (Qu ^ j) • th W T J b i c' =
        W.γD T g ((Qu ^ j) • th W T J b i c) - a • (Qu ^ j) • th W T J b i c ↔
      (a₀ * (X - ((PD.p : ℕ) : O⟦X⟧))) • c' = ((s ^ j : (O⟦X⟧)ˣ) : O⟦X⟧) • d - a₀ • c := by
  have h1 : (a * W.π₀) i = J (a₀ * (X - ((PD.p : ℕ) : O⟦X⟧))) := by
    rw [map_mul, map_sub, hJ.2.2.1, map_natCast, add_sub_cancel_right, Pi.mul_apply, ha]
    rfl
  rw [γD_zpow W T J hJ s hs Qu hQ, smul_unit_comm, smul_unit_comm, hd, smul_th W T J b i h1,
    smul_th W T J b i ha, smul_th W T J b i (cst_apply J i _), ← smul_sub, ← map_sub,
    (MulAction.injective _).eq_iff, (th_inj W T J b i hJ.1).eq_iff]
end GlobalTheory.SenLines
