-- Prove2me | solution 1 for Formalism.L2.Col.phiGS_col
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:04:32.604475+00:00
-- url     : https://prove2.me/submissions/ec4ed6a2-f7c9-452d-8140-6e78929e2a50

import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
import Definitions.hex_30.hex_6d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ColInst
import Definitions.hex_81.hex_35.Def_Formalism_LocalToGlobal_HermitianForms_DefsSym
import Definitions.hex_7d.hex_fd.Def_Formalism_LocalToGlobal_Columns_ChainInstS
import Theorems.hex_cd.hex_04.Thm_Formalism_L2_Col_phiGS_eq
import Theorems.hex_cb.hex_95.Thm_Formalism_L2_Col_ciRed_of_div
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (hq : ((q : ℕ) : 𝓞 E) ∈ P.asIdeal) (hq0 : (q : E) ≠ 0) (ψ₀ : AddChar (𝓞 E ⧸ P.asIdeal) K) (χ : ℕ → (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ)
    {k₀ rS r t j c' n' c n : ℕ} (hkr : k₀ < r) (x : HomE E (n' + c') (n + c)) (h : LocE.PhiGS (P := P) q ψ₀ χ k₀ rS r t j c' n' c n x ≠ 0)
    {p : ℕ} (hp : p < n + c) :
    IntAt P (LocE.entB q k₀ c' n' c n (fun i => i + 1) (fun i => i + 1) x p k₀) ∧
      redP P (LocE.entB q k₀ c' n' c n (fun i => i + 1) (fun i => i + 1) x p k₀) = if p = k₀ then 1 else 0 := by
  classical
  rw [phiGS_eq] at h
  have hC := (ite_ne_right_iff.1 h).1
  have hka : k₀ < r + (j - 1) * t := Nat.lt_of_lt_of_le hkr (Nat.le_add_right _ _)
  refine ⟨hC.1 p k₀ hp hka, ?_⟩
  by_cases hpk : p = k₀
  · rw [if_pos hpk, hpk]
    exact (hC.2.2.1 k₀ hkr).1
  · rw [if_neg hpk]
    by_cases hpa : p < r + (j - 1) * t
    · refine (hC.2.2.1 k₀ hkr).2 p hpa hpk (Or.inr ?_)
      unfold symIdx
      by_cases h0 : rS = 0
      · subst h0
        by_cases hlt : p < k₀
        · exact Or.inr ⟨rfl, hlt⟩
        · left
          split_ifs <;> omega
      · left
        split_ifs <;> omega
    · exact (ciRed_of_div hq hq0 (hC.2.1 p k₀ (Nat.le_of_not_lt hpa) hp hka)).2
end Formalism.L2.Col
