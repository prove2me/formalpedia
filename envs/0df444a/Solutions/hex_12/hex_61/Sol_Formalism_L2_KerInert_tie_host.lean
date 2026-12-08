-- Prove2me | solution 1 for Formalism.L2.KerInert.tie_host
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T03:57:58.233438+00:00
-- url     : https://prove2.me/submissions/4195c044-fec8-4b4e-9bc9-0a1f3b0673f5

import Mathlib
import Definitions.hex_8f.hex_8b.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementCurve
import Definitions.hex_df.hex_85.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_BaseEx
import Definitions.hex_14.hex_23.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_QuadraticDedekindZeta_LocOdd
import Definitions.hex_91.hex_2a.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_HalfTorsionNotMemCmLattice
import Theorems.hex_a1.hex_af.Thm_Formalism_L2_KerInert_CurveGen_hnf
import Theorems.hex_61.hex_f4.Thm_Formalism_L2_KerInert_CurveGen_lat_eq
import Theorems.hex_58.hex_b0.Thm_Formalism_L2_KerInert_CurveGen_form_eq
import Theorems.hex_69.hex_56.Thm_Formalism_L2_KerInert_quadK
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_62.hex_01.Thm_Formalism_L2_Col_CoordAt_comp
import Theorems.hex_53.hex_bf.Thm_Formalism_L2_Ker_phi_b
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.KerInert
open Formalism.MainNotions Formalism.FrobeniusOrbits
open Formalism.L2.Th1.H (cmL CmOK)
variable {R : Ranks}
namespace Formalism.L2.KerInert
theorem _root_.solution (H : Host R) (cc : Ideal (𝓞 H.K)) (δ : ℂ) (hcc : cc ≠ ⊥) (hodd : Odd (Ideal.absNorm cc)) (hδ : δ ≠ 0) :
    ∃ (a₀ g : ℕ) (b₀ c₀ : ℤ) (ha : 0 < a₀) (hd : 0 < H.d) (hl : (g : ℂ) * δ ≠ 0),
      CmOK a₀ b₀ c₀ H.d ∧ Ideal.absNorm cc = g ^ 2 * a₀ ∧ cc ≤ Ideal.span {(g : 𝓞 H.K)} ∧
      AddSubgroup.closure {w | ∃ c ∈ cc, w = δ * H.φ₀ (((c : H.K) : H.E))} =
        (cmL a₀ b₀ H.d ha hd ((g : ℂ) * δ) hl).lattice.toAddSubgroup := by
  obtain ⟨-, hdp, -, hd16, -⟩ := H.hyp
  have hq := quadK H
  obtain ⟨m, hm⟩ : ∃ m : ℤ, (H.d : ℤ) + 1 = 4 * m := ⟨((H.d : ℤ) + 1) / 4, by omega⟩
  obtain ⟨g, a, k, hg, ha, hdiv, hmem, hnorm⟩ := CurveGen.hnf hq m hm cc hcc
  obtain ⟨c₀, hc₀⟩ := CurveGen.form_eq m k a hm hdiv
  have hd : 0 < H.d := hdp.pos
  have hl : (g : ℂ) * δ ≠ 0 := mul_ne_zero (by exact_mod_cast hg.ne') hδ
  have hφ : (H.φ₀.comp (algebraMap H.K H.E)) (IntermediateField.AdjoinSimple.gen ℚ H.sqd) =
      Complex.I * (Real.sqrt H.d : ℂ) := by
    exact Formalism.L2.Ker.phi_b H
  have hodd' : Odd (g ^ 2 * a) := hnorm ▸ hodd
  have hcm : CmOK a (2 * k + 1) c₀ H.d := by
    unfold Formalism.L2.Th1.H.CmOK
    exact ⟨hc₀, (Nat.odd_mul.mp hodd').2, by omega, hdp⟩
  refine ⟨a, g, 2 * k + 1, c₀, ha, hd, hl, hcm, hnorm, ?_, ?_⟩
  · intro x hx
    obtain ⟨u, v, rfl⟩ := (hmem x).1 hx
    exact Ideal.mem_span_singleton.mpr ⟨_, rfl⟩
  · exact CurveGen.lat_eq hq (H.φ₀.comp (algebraMap H.K H.E)) hφ hd cc g a k ha hmem δ hl
end Formalism.L2.KerInert
