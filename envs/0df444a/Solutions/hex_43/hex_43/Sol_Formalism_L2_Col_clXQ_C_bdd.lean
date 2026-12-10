-- Prove2me | solution 1 for Formalism.L2.Col.clXQ_C_bdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T06:05:14.189903+00:00
-- url     : https://prove2.me/submissions/0b5953b7-9a7b-42b9-a080-bcd026f0cc24

import Definitions.hex_41.hex_d3.Def_Formalism_LocalToGlobal_Columns_ChainLawXiQ
import Definitions.hex_59.hex_8e.Def_Formalism_LocalToGlobal_Columns_XiFirstLawAllLevels
import Definitions.hex_97.hex_e2.Def_Formalism_LocalToGlobal_Columns_ChainTwOk
import Definitions.hex_03.hex_67.Def_Formalism_LocalToGlobal_Columns_ChainTwAn
import Definitions.hex_17.hex_67.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerHypAll
import Definitions.hex_7b.hex_67.Def_Formalism_LocalToGlobal_Columns_UnfoldingPhiCompLeftUnipotentSource
import Theorems.hex_0b.hex_5d.Thm_Formalism_L2_Col_clXQ_conj_mem
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_37.hex_3c.Thm_Formalism_L2_Col_ciMem_stdAt
import Theorems.hex_a3.hex_df.Thm_Formalism_L2_Col_twAn_bdd_inv
import Theorems.hex_d6.hex_b8.Thm_Formalism_L2_Col_twAn_bdd_q
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ} {mu : Tup X.F X.E X.K S}
  {cst : LocCst X (rowSG Pr sel mu)}
namespace Formalism.L2.Col
theorem _root_.solution {j : ℕ} {w : rowSG Pr sel mu} (hw : w.1 ∉ Pr.vGs) {h r : AutY X R j} (hb : TwBdd (Pr := Pr) j w.1 h)
    (hr : r ∈ Loc.Cbe (Jat (Pr := Pr) cst.sharp j w.1) h) (v : Sp X.E (R.N j + cOf R j)) (hv : ∀ l, IntAt w.1 (v l))
    (l : Fin (R.N j + cOf R j)) : IntAt w.1 ((qOf w.1 : X.E) ^ j * r v l) := by
  have hk := (clXQ_conj_mem hw hr).1
  have h1 : ∀ l, IntAt w.1 ((h⁻¹ : AutY X R j) v l) := twAn_bdd_inv hw hb v hv
  have h2 : ∀ l, IntAt w.1 ((h⁻¹ * r * h : AutY X R j) ((h⁻¹ : AutY X R j) v) l) :=
    (ciMem_stdAt w.1 _).1 ((hk _).2 ((ciMem_stdAt w.1 _).2 h1))
  have h3 := twAn_bdd_q hw hb _ h2 l
  have e : h ((h⁻¹ * r * h : AutY X R j) ((h⁻¹ : AutY X R j) v)) = r v := by
    show h (h.symm (r (h (h.symm v)))) = r v
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  rwa [e] at h3
end Formalism.L2.Col
