-- Prove2me | solution 1 for GlobalTheory.RamLine.lt_one_of_near
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T00:02:55.500695+00:00
-- url     : https://prove2.me/submissions/8f5737c0-da61-45c3-bd91-1dd0ce8e75bf

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_4b.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PowClassNumberIntegral
import Definitions.hex_a3.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsOpenCongruenceIdelesAndRealFiniteParts
import Definitions.hex_9b.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsTameRamified
import Theorems.hex_c4.hex_d4.Thm_GlobalTheory_RamLine_eq_one_of_dvd
import Theorems.hex_8f.hex_ea.Thm_GlobalTheory_RamLine_mem_of_supp
import Theorems.hex_1b.hex_7d.Thm_GlobalTheory_RamLine_dvd_idem
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_91.hex_a0.Thm_GlobalTheory_BesselChar_Unip_mul
import Theorems.hex_a4.hex_48.Thm_GlobalTheory_Grow_IsQuotIntL1_add
import Theorems.hex_61.hex_dd.Thm_GlobalTheory_Grow_ModGrowthExp_add
import Theorems.hex_9b.hex_6f.Thm_GlobalTheory_Grow_ModGrowthExp_mul
import Theorems.hex_e3.hex_a4.Thm_GlobalTheory_Grow_ModGrowth_add
import Theorems.hex_f4.hex_c0.Thm_GlobalTheory_Grow_ModGrowth_mul
import Theorems.hex_0c.hex_49.Thm_GlobalTheory_Grow_RapidDec_add
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.Unf GlobalTheory.LatPair ValuativeRel NumberField Filter
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RamLine
variable {D : D7}
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable (p : SplitPt D k)
variable {p} {N : ℕ}
namespace GlobalTheory.RamLine
theorem _root_.solution (hN2 : 2 < N) (hN : valuation k (N : k) = 1) {y : AE D} (h1 : cA D y * y = 1)
    (h2 : (p.e + cA D p.e) * (y - 1) = y - 1) (h3 : valuation k (p.pr y) = 1) {a : D.host.E}
    (ha : star a * a = 1) (h : Near p N (y * incA D a)) : valuation k (p.pr y - 1) < 1 := by
  have hy := mem_of_supp h1 h2 h3
  have h4 : incA D a = y * incA D a * cA D y := by linear_combination (-incA D a) * h1
  have h5 : incA D a ∈ intRing D := h4 ▸ mul_mem h.2.1 (cA_mem hy)
  have h6 : Dvd N (incA D a - 1) := by
    convert h.2.2.1.add ((dvd_idem (p := p) hN).mul (sub_mem h5 (one_mem _))) using 1
    linear_combination (incA D a) * h2
  have h7 := h.2.2.2
  rwa [eq_one_of_dvd hN2 ha h6, map_one, mul_one] at h7
end GlobalTheory.RamLine
