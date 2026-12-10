-- Prove2me | solution 1 for Formalism.L2.Ker.kerLaws_of_repOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T06:07:09.462583+00:00
-- url     : https://prove2.me/submissions/7060bd9c-a12f-42e8-b7f8-d575ed78e648

import Mathlib
import Definitions.hex_1a.hex_8e.Def_Formalism_LocalToGlobal_KernelLattices_KerHypAll
import Definitions.hex_f5.hex_f3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_TopLawQ
import Definitions.hex_f1.hex_a1.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerEquivConcrete
import Definitions.hex_c2.hex_33.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_RatKDeg
import Definitions.hex_9f.hex_ff.Def_Formalism_LocalToGlobal_Columns_ChainLawXiF
import Definitions.hex_11.hex_13.Def_Formalism_LocalToGlobal_Columns_ChainLawPsi
import Definitions.hex_71.hex_25.Def_Formalism_LocalToGlobal_Columns_ChainLawTw
import Definitions.hex_17.hex_67.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerHypAll
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_a4.hex_51.Thm_Formalism_L2_Col_clL_base
import Theorems.hex_e1.hex_c6.Thm_Formalism_L2_Col_clPf_phiGSLaw
import Theorems.hex_e5.hex_6f.Thm_Formalism_L2_Col_clPsi_phiHyp
import Theorems.hex_f7.hex_92.Thm_Formalism_L2_Col_clT_xiTgtLaw
import Theorems.hex_27.hex_27.Thm_Formalism_L2_Col_clW_psiLaw
import Theorems.hex_15.hex_f4.Thm_Formalism_L2_Col_clW_topLaw
import Theorems.hex_fe.hex_8c.Thm_Formalism_L2_Col_clW_xiLaw
import Theorems.hex_da.hex_a3.Thm_Formalism_L2_Col_clX_phiLaw_steps
import Theorems.hex_53.hex_17.Thm_Formalism_L2_Col_xi_first_law_of_target
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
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
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K)))
  (A : Amb X) (u : Pr.Word) (m2 : ℕ)
namespace Formalism.L2.Ker
theorem _root_.solution {G : ChGlob X R.m} (hL : L.Ok Ch sel mu cst G m2) (hX : X.Ok) (hPr : Pr.Ok) (hCh : Ch.Ok) (hs : cst.sharp = true)
    (hA : R.m ≤ cst.A) (hone : ∀ j, j ≤ m2 + 1 → ∀ (b : L.β j) (P : rowSG Pr sel mu), P.1 ∈ Pr.vGs → L.h j b P = 1) (b : L.β (m2 + 1))
    (hxiQ : ∀ i, i < m2 → ∀ (al : L.β i) (be : L.β (i + 1)), XiLawQ Ch sel mu cst L i al be) :
    KerLaws Ch sel mu cst L (rPsymF Ch) m2 b := by
  have hB := clL_base hL hX hPr hCh hs
  exact
    { xi := clW_xiLaw hL hX hPr hCh hs hone (fun i hi =>
        xi_first_law_of_target hs (clT_xiTgtLaw G.σ₀ hB hi (by have := hB.hm; unfold cOf; omega)) (clX_phiLaw_steps hB i hi))
      xiQ := hxiQ
      psi := fun al => clW_psiLaw hL hX hPr hCh hs hone (fun P hP => clPf_phiGSLaw (clPsi_phiHyp hX hPr hL.hm P hP) _ _) al b
      top := clW_topLaw hL hX hPr hCh hs b (fun P hP => hone (m2 + 1) le_rfl b P hP) }
end Formalism.L2.Ker
