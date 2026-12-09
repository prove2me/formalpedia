-- Prove2me | solution 1 for Formalism.L2.Col.twAn_psiSupp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-09T20:37:32.656554+00:00
-- url     : https://prove2.me/submissions/1cea1b83-d229-4a58-866c-fb62a87c7ec7

import Definitions.hex_20.hex_a7.Def_Formalism_LocalToGlobal_Columns_ChainTwCst
import Definitions.hex_03.hex_67.Def_Formalism_LocalToGlobal_Columns_ChainTwAn
import Theorems.hex_42.hex_b6.Thm_Formalism_L2_Col_twAn_joinCol
import Theorems.hex_d4.hex_5b.Thm_Formalism_L2_Col_twAn_omPhi_supp
import Theorems.hex_e4.hex_7a.Thm_Formalism_L2_Col_twAn_qpow_mul
import Theorems.hex_24.hex_ca.Thm_Formalism_L2_Col_ciInX_castAdd
import Theorems.hex_cf.hex_35.Thm_Formalism_L2_Col_twBdd_one
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)}
namespace Formalism.L2.Col
theorem _root_.solution {m2 : ℕ} (hm : R.m = m2 + 2) (hM : m2 + 1 ≤ cst.M) :
    ∀ P : rowSG Pr sel mu, P.1 ∉ Pr.vGs → ∀ hal : AutY X R m2, TwBdd (Pr := Pr) m2 P.1 hal →
      ∀ (x₀ : HomE X.E (R.N m2) (R.N (m2 + 1))) (y' : Sp X.E (R.N (m2 + 1))), PsiAt Ch sel mu cst m2 P hal x₀ y' ≠ 0 →
        ∀ i, IntAt P.1 ((qOf P.1 : X.E) ^ cst.M * y' i) := by
  intro P hP hal hba x₀ y' h i
  have hc : 1 ≤ cOf R m2 := by unfold cOf; omega
  unfold PsiAt at h
  have h2 := twAn_omPhi_supp P hP hal 1 hba (twBdd_one _ _) _ h ⟨R.N m2, by omega⟩ (Fin.castAdd _ i)
  rw [twAn_joinCol hc, ciInX_castAdd] at h2
  exact twAn_qpow_mul hM h2
end Formalism.L2.Col
