-- Prove2me | solution 1 for GlobalTheory.SenLines.exists_theta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T05:56:34.693874+00:00
-- url     : https://prove2.me/submissions/8bd99864-1cf7-4b2f-a7d4-582ca6241c0b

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
import Theorems.hex_12.hex_bb.Thm_GlobalTheory_SenLines_th_inj
import Theorems.hex_69.hex_dd.Thm_P2M_GlobalTheory_SenLines_mem_N_l_iff_ca28e6aa85b1
import Theorems.hex_7f.hex_d4.Thm_GlobalTheory_SenLines_mem_qN_iff
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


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
theorem _root_.solution {g : W.Gam} (hJ : QFrame W g J) (hb : ∀ k, (b k : W.DD T) ∈ W.NΔ T)
    (Qu : W.EEˣ) (hQ : (Qu : W.EE) = algebraMap (LetA O n) W.EE (qΔ W)) (j : ℤ) :
    ∃ θ : (Fin r → O⟦X⟧) ≃ₗ[O] ↥(qN W T i j), ∀ c, (θ c : W.DD T) = (Qu ^ j) • th W T J b i c := by
  let f : (Fin r → O⟦X⟧) →ₗ[O] W.DD T :=
    (Algebra.lsmul O O (W.DD T) ((Qu ^ j : W.EEˣ) : W.EE)).comp (th W T J b i)
  have hf : ∀ c, f c = (Qu ^ j) • th W T J b i c := fun _ => rfl
  have hm : ∀ c, f c ∈ qN W T i j := fun c =>
    (mem_qN_iff W T i Qu hQ j _).2 ⟨_, (mem_NΔl_iff W T J b i hJ.2.1 hb _).2 ⟨c, rfl⟩, rfl⟩
  refine ⟨LinearEquiv.ofBijective (f.codRestrict _ hm) ⟨fun c d h => ?_, fun x => ?_⟩, fun _ => rfl⟩
  · have h1 : f c = f d := congrArg Subtype.val h
    rw [hf, hf] at h1
    exact th_inj W T J b i hJ.1 (MulAction.injective _ h1)
  · obtain ⟨y, hy, hx⟩ := (mem_qN_iff W T i Qu hQ j _).1 x.2
    obtain ⟨c, rfl⟩ := (mem_NΔl_iff W T J b i hJ.2.1 hb _).1 hy
    exact ⟨c, Subtype.ext hx⟩
end GlobalTheory.SenLines
