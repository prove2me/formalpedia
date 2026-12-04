-- Prove2me | solution 1 for Formalism.L2.Col.oneIdx_ok
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T04:33:57.336661+00:00
-- url     : https://prove2.me/submissions/3613ba5a-0f5b-49f4-b0eb-5bed59e4f4d0

import Definitions.hex_62.hex_ef.Def_Formalism_LocalToGlobal_Columns_ChainOneOkL
import Definitions.hex_aa.hex_d1.Def_Formalism_LocalToGlobal_Columns_RecLevelSym
import Definitions.hex_8f.hex_97.Def_Formalism_LocalToGlobal_Columns_ChainOneOk
import Theorems.hex_0f.hex_34.Thm_Formalism_L2_Col_ookJat
import Theorems.hex_fc.hex_f3.Thm_Formalism_L2_Col_ookE1at_indep
import Theorems.hex_b5.hex_98.Thm_Formalism_L2_Col_ookXiSupp
import Theorems.hex_25.hex_04.Thm_Formalism_L2_Col_ookXiInv
import Theorems.hex_2d.hex_77.Thm_Formalism_L2_Col_ookLast
import Theorems.hex_f4.hex_e9.Thm_Formalism_L2_Col_ookPsiSuppX
import Theorems.hex_70.hex_9d.Thm_Formalism_L2_Col_ookPsiInv
import Theorems.hex_31.hex_0b.Thm_Formalism_L2_Col_ookPsiInvX
import Theorems.hex_b9.hex_4c.Thm_Formalism_L2_Col_ookCst_ok
import Theorems.hex_ea.hex_6d.Thm_Formalism_L2_Col_ookXiUnit
import Theorems.hex_2d.hex_75.Thm_Formalism_L2_Col_referenceConstants_psi_depth_one
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_d3.hex_6e.Thm_Formalism_FG_FormalGroupCoefficients_inj
import Theorems.hex_1c.hex_23.Thm_Formalism_L2_Col_ciCst_weil
import Theorems.hex_85.hex_4e.Thm_Formalism_L2_Col_ciMemG
import Theorems.hex_fb.hex_e1.Thm_Formalism_L2_Col_ciMuq_tie
import Theorems.hex_39.hex_f2.Thm_Formalism_L2_Col_ciNotQ
import Theorems.hex_1b.hex_43.Thm_Formalism_L2_Col_colLevSym_zero
import Theorems.hex_a4.hex_fc.Thm_Formalism_L2_Col_oneIdx_clauses
import Theorems.hex_74.hex_67.Thm_Formalism_L2_Col_ookPrX_le
import Theorems.hex_ef.hex_d9.Thm_Formalism_L2_Col_psiAt_sym
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_dd.hex_a1.Thm_Formalism_L2_Th1_D_FormalExponential_inj
import Theorems.hex_0d.hex_df.Thm_Formalism_LT_TorsProof_one_mem
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_9c.hex_a4.Thm_UpperTheory_MUQ_int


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
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) (S : Set ℕ)
variable {Ch}
namespace Formalism.L2.Col
theorem _root_.solution (hX : X.Ok) (hPr : Pr.Ok) (hCh : Ch.Ok) (h4 : ∀ w ∈ Pr.vGs, qOf w % 4 = 1) (G : ChGlob X R.m)
    {e : Fin R.m → X.Tau → ℚ} {eta : Formalism.L2.Host.HChar X.E} (hT : Ch.Tied G.σ₀ e G.mu0 eta) (hW : Ch.WeilTied G.σ₀ G.xi0)
    (hval : ∀ (j : Fin R.m) (w : HeightOneSpectrum (𝓞 X.E)), w ∈ Pr.vGs →
      ∃ y : X.K, G.σ₀ y = ((((G.mu0 j).locK w (ciQU w)) : ℂˣ) : ℂ)⁻¹)
    {m2 : ℕ} (hm : R.m = m2 + 2)
    (hO : OneCosetSym Ch sel (mu0 X.F X.E X.K S) (ookCstR Ch sel S G) (colLevSym Ch) m2)
    (hN : NonVanSym Ch sel (mu0 X.F X.E X.K S) (ookCstR Ch sel S G) m2) :
    (oneIdx (colLevSym Ch) (QE sel ((mu0 X.F X.E X.K S : Tup X.F X.E X.K S) : Chr X.F X.E X.K)) m2).Ok Ch sel (mu0 X.F X.E X.K S)
      (ookCstR Ch sel S G) G m2 := by
  have hG : ∀ P : rowSG Pr sel (mu0 X.F X.E X.K S), P.1 ∈ Pr.vGs := ciMemG sel S
  have hSB : ∀ P ∈ rowSG Pr sel (mu0 X.F X.E X.K S), P ∈ Pr.vGs := fun P hP => ciMemG sel S ⟨P, hP⟩
  have hψ : ∀ (P : rowSG Pr sel (mu0 X.F X.E X.K S)) (a : X.E), IntAt P.1 a →
      (ookCstR Ch sel S G).psi P (a / (qOf P.1 : X.E)) = psi0P Ch P.1 (redP P.1 a) :=
    fun P a ha => referenceConstants_psi_depth_one sel S hPr G P a ha
  have hs : (ookCstR Ch sel S G).sharp = true := rfl
  have hA : R.m ≤ (ookCstR Ch sel S G).A := le_refl _
  have hB : (ookCstR Ch sel S G).B = 1 := rfl
  obtain ⟨hc', hc, -, -, -, -⟩ := ookLast (R := R) hm
  obtain ⟨hn, hinj, hsurj⟩ := oneIdx_clauses hO hN
  exact
    { hm := hm
      cst_ok := ookCst_ok hPr hCh hSB (fun P hP => h4 P (hSB P hP)) (by have := R.two_le_m; omega)
      xiUnitAtPrime := fun P => ookXiUnit hCh hW P.1 (hG P)
      weil := ciCst_weil Ch hX hPr hSB (ciMuq G ((mu0 X.F X.E X.K S : Tup X.F X.E X.K S) : Chr X.F X.E X.K)) hW (fun P hP => (ookXiUnit hCh hW P (hSB P hP)).1)
      muqQ := fun _ _ P hP => absurd (hG P) hP
      muqG := fun i h P hP qu hqu => ciMuq_tie G _ hval i h P hP qu hqu
      mu0G := fun j => (hT.mu0 j).atg
      psi0 := fun P a _ ha => hψ P a ha
      deep := fun A' B' hA' hB' i hi _ _ P =>
        ookE1at_indep Ch sel _ hX hPr _ hs hm hi P (hG P) (hψ P) G.σ₀ hA (le_refl 1) (le_trans hA hA') (le_trans (le_refl 1) hB')
      zero_uniq := ⟨⟨(), Nat.zero_le _⟩, fun _ => Subtype.ext rfl⟩
      zero_h := fun _ _ => rfl
      zero_G := fun _ => colLevSym_zero Ch
      zero_Q := fun _ => rfl
      last_uniq := ⟨⟨(), le_refl _⟩, fun _ => Subtype.ext rfl⟩
      last_h := fun _ _ => rfl
      nonvan := hn
      inj := fun i hi b b' _ => hinj i hi b b'
      surj := hsurj
      stabG := fun _ _ _ _ => Subgroup.one_mem _
      depthG := fun _ _ => rfl
      depthQ := fun P hP => absurd (hG P) hP
      depthQ' := fun P hP => absurd (hG P) hP
      boundQ := fun _ _ P hP => absurd (hG P) hP
      psiSupp := fun _ P x₀ y' h i => by
        rw [if_pos (hG P), pow_one]
        exact (psiAt_sym Ch sel _ _ hc' hc hs P (hG P) x₀ y' h i).1
      psiInv := fun _ P x₀ y' z hz =>
        ookPsiInv Ch sel _ hX hPr _ hs hm P (hG P) x₀ y' z fun i => by
          have h1 := hz i
          rwa [if_pos (hG P), pow_zero, inv_one, one_mul] at h1
      xiSupp := fun i hi _ _ P x h s l => ookXiSupp Ch sel _ _ hs hm hi P (hG P) x h s l
      xiInv := fun i hi _ _ P x z hz => ookXiInv Ch sel _ hX hPr _ hs hm hi P (hG P) (hψ P) G.σ₀ hA hB x z hz
      psiSuppX := fun _ P x₀ y' h s l => ookPsiSuppX Ch sel _ _ hs hm P (hG P) x₀ y' h s l
      psiInvX := fun _ P x₀ z y' hz => ookPsiInvX Ch sel _ hX hPr _ hs hm P (hG P) hB x₀ z y' hz
      int := fun j _ P => by
        show Loc.prX (Loc.Cbe (Jat (Pr := Pr) true j P.1) 1) ≤ _
        rw [ookJat j (hG P)]
        exact ookPrX_le
      grpQ := fun _ _ P => absurd P.2 (ciNotQ sel S P.1)
      chrQ := fun _ _ P => absurd P.2 (ciNotQ sel S P.1)
      grpG := fun j b w hbar => hO.grpG j b.2 w hbar
      chrG := fun j b w hbar g r hr hrg hred => hO.chrG j b.2 w hbar g r hr hrg hred }
end Formalism.L2.Col
