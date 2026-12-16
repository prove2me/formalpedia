-- Prove2me | solution 1 for GlobalTheory.PenChart.good_of_xi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T22:03:13.590518+00:00
-- url     : https://prove2.me/submissions/255a1c6a-3195-4df3-aa05-8d02e9ab7013

import Mathlib
import Definitions.hex_28.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_XiEqXiOffMul
import Definitions.hex_2c.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ReferenceTupleOffPrimesEmpty
import Definitions.hex_2e.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LatEqOfCarries
import Definitions.hex_fd.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PsiAtTransport
import Definitions.hex_b9.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FrsFBaseEqSelf
import Definitions.hex_bf.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CouplingCosetInFramesPreimageUnderLift
import Definitions.hex_95.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMemberStepCharts
import Definitions.hex_58.hex_59.Def_Formalism_LocalToGlobal_Columns_FixEColLevSym
import Definitions.hex_d0.hex_de.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerEquivFr
import Definitions.hex_d1.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemCosetInOfRes
import Theorems.hex_73.hex_d5.Thm_GlobalTheory_PenChart_mem_cosetIn_of_res
import Theorems.hex_f0.hex_1d.Thm_Formalism_BranchingDeterminantCap_VacLev_sharp
import Theorems.hex_87.hex_cd.Thm_Formalism_FourierDecayAlt_P_ChebyshevExtremalPolynomials_sharp
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Col_twSt_h_g
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_0d.hex_5a.Thm_Formalism_L2_PairingIndexBounds_Eq_J_Copies_idx
import Theorems.hex_bc.hex_d4.Thm_Formalism_L2_Th1_D_b0
import Theorems.hex_5d.hex_3c.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_b0
import Theorems.hex_d5.hex_88.Thm_GlobalTheory_AdForm_Keep_res_of_xiAt
import Theorems.hex_ae.hex_38.Thm_GlobalTheory_Mem_Col2_TC_degOne_of_ok
import Theorems.hex_f8.hex_7d.Thm_PI_QnHermHaar_starE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PenChart
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.AdForm
open scoped Classical
attribute [local instance] GlobalTheory.Mem.Col2.starE
variable {B : Base} {X : PreX B.toPre} {I : TC B X} {u : B.Word} {a : I.ι} {j : ℕ}
variable {l : I.Laws} {Z : TC.Later B (I.cols l)} {Ch : ℕ → Type} {A : TwDat I l Z u a Ch}
namespace GlobalTheory.PenChart
theorem _root_.solution (hI : I.Ok) (ht : I.IsTw) {i : ℕ} (hi : i + 1 + 1 = B.R.m) (h : i + 1 ≤ B.R.m) (α : Ch i) (γ : Ch (i + 1)) (z)
    (hz : A.xi i h α γ z ≠ 0) : Good (A.p0 (i + 1) γ) := by
  have hh : ∀ (al : (I.idx a).β i) P, P.1 ∈ (B.primes X).vGs → (I.idx a).h i al P = 1 := by
    rw [(ht a).2]
    exact twSt_h_g _ _ _ _ _ i
  have hx : xiAt I.Ch I.sel (I.tup a) (I.cst a) (I.idx a) u i (A.b0 i α) (A.b0 (i + 1) γ) (A.p0 i α) (A.p0 (i + 1) γ) ≠ 0 := fun e =>
    hz (by unfold TwDat.xi; rw [e]; exact map_zero _)
  exact fun P hP => mem_cosetIn_of_res hi _ hP (degOne_of_ok hI a P).2 (Keep.res_of_xiAt hi (hI.sharp _) hh hx P hP)
end GlobalTheory.PenChart
