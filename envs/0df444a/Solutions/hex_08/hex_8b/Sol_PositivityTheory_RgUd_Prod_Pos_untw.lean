-- Prove2me | solution 1 for PositivityTheory.RgUd.Prod.Pos.untw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:16:24.76243+00:00
-- url     : https://prove2.me/submissions/86814ea3-9c40-45c4-87ea-4fa8ad833751

import Definitions.hex_e8.hex_f4.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_TopProdD
import Definitions.hex_39.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeibnizOrderOfExactSequences
import Definitions.hex_b9.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothIterPhi
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_1e.hex_d7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinZelevinskyGL_TopAdm
import Definitions.hex_97.hex_8e.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_PositiveProducts_NontrivialOfNeBot
import Theorems.hex_12.hex_c2.Thm_PositivityTheory_RgUd_Prod_Pos_tw_eig
import Theorems.hex_4e.hex_92.Thm_GlobalTheory_CompanionTheory_LeibOrd_Chain_tw
import Theorems.hex_e2.hex_0e.Thm_GlobalTheory_LocGL_IsSpeh_tw
import Theorems.hex_60.hex_be.Thm_P2M_GlobalTheory_SplitWeil_nabs_pos__162ed63212bf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Prod PositivityTheory.RgUd.Prod.Pos
set_option linter.unusedSectionVars false
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.Prod.Pos
theorem _root_.solution {m : ℕ} (A : GRep k m) (s : ℝ) (x : kˣ) (c : ℂ) (v : A.V) (h : (A.tw s).ρ (sc m x) v = c • v) :
    A.ρ (sc m x) v = (c * ((nabs k x ^ (-((m : ℝ) * s)) : ℝ) : ℂ)) • v := by
  rw [tw_eig] at h
  calc A.ρ (sc m x) v = ((nabs k x ^ (-((m : ℝ) * s)) : ℝ) : ℂ) • ((nabs k x ^ ((m : ℝ) * s) : ℝ) : ℂ) •
        A.ρ (sc m x) v := by
        rw [smul_smul, ← Complex.ofReal_mul, ← Real.rpow_add (nabs_pos' k x), neg_add_cancel, Real.rpow_zero,
          Complex.ofReal_one, one_smul]
    _ = _ := by rw [h, smul_smul, mul_comm]
end PositivityTheory.RgUd.Prod.Pos
