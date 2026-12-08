-- Prove2me | solution 1 for Formalism.L2.Ker.idxC_ok
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T05:40:45.366353+00:00
-- url     : https://prove2.me/submissions/391a021a-0bdd-4a49-bf96-c387dc6047c5

import Mathlib
import Definitions.hex_f6.hex_ad.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_GlobTied
import Definitions.hex_30.hex_6d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ColInst
import Definitions.hex_71.hex_eb.Def_Formalism_LocalToGlobal_Columns_ChainOneP
import Definitions.hex_56.hex_43.Def_Formalism_LocalToGlobal_Columns_ExistsYOfOfMemYbSet
import Definitions.hex_10.hex_c5.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_XiEquivOf
import Theorems.hex_c0.hex_e0.Thm_Formalism_L2_Ker_cstC_ok
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_d3.hex_6e.Thm_Formalism_FG_FormalGroupCoefficients_inj
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_17.hex_1c.Thm_Formalism_L2_Col_BasePi_ne_zero
import Theorems.hex_3c.hex_5a.Thm_Formalism_L2_Col_CoordAt_zero
import Theorems.hex_78.hex_e0.Thm_Formalism_L2_Col_FunAt_zero
import Theorems.hex_61.hex_14.Thm_Formalism_L2_Col_LinOn_zero
import Theorems.hex_1c.hex_23.Thm_Formalism_L2_Col_ciCst_weil
import Theorems.hex_fb.hex_e1.Thm_Formalism_L2_Col_ciMuq_tie
import Theorems.hex_39.hex_f2.Thm_Formalism_L2_Col_ciNotQ
import Theorems.hex_a4.hex_fc.Thm_Formalism_L2_Col_oneIdx_clauses
import Theorems.hex_6b.hex_e7.Thm_Formalism_L2_Col_oneYbSym_of_m
import Theorems.hex_68.hex_0d.Thm_Formalism_L2_Ker_IntOff_one
import Theorems.hex_4f.hex_95.Thm_Formalism_L2_Ker_IntOff_zero
import Theorems.hex_ca.hex_aa.Thm_Formalism_L2_Ker_bad_primes_over_g_trivial_tuple
import Theorems.hex_dd.hex_a1.Thm_Formalism_L2_Th1_D_FormalExponential_inj
import Theorems.hex_af.hex_9e.Thm_Formalism_LT_CoeffP_Bd_one
import Theorems.hex_0d.hex_df.Thm_Formalism_LT_TorsProof_one_mem
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_2c.hex_fa.Thm_Formalism_MainNotions_OrbitPlaces_VGe_zero
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_9c.hex_a4.Thm_UpperTheory_MUQ_int
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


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
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Λ : ∀ j, LevFam X.E X.K (R.N j) Pr.vGs) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) (S : Set ℕ) (Gc : ChGlob X R.m)
variable {Λ Ch sel S Gc}
namespace Formalism.L2.Ker
theorem _root_.solution {n m2 : ℕ} (hm : R.m = m2 + 2) (hn : 1 ≤ n) (hX : X.Ok) (hPr : Pr.Ok) (hCh : Ch.Ok) (h4 : ∀ w ∈ Pr.vGs, qOf w % 4 = 1)
    (hG : GlobTied Ch Gc) (H : IdxHyp Λ Ch sel S Gc n m2) :
    (idxC Λ sel S m2).Ok Ch sel (mu0 X.F X.E X.K S) (cstC Ch sel S Gc n) Gc m2 :=
  { hm := hm
    cst_ok := cstC_ok Ch sel S Gc hn hPr hCh h4
    xiUnitAtPrime := fun P => hG.xi P.1 (bad_primes_over_g_trivial_tuple sel S P)
    weil := ciCst_weil Ch hX hPr (fun P hP => bad_primes_over_g_trivial_tuple sel S ⟨P, hP⟩) (ciMuq Gc (chr0 X S)) hG.weil (fun P hP => (hG.xi P (bad_primes_over_g_trivial_tuple sel S ⟨P, hP⟩)).1)
    muqQ := fun _ _ P hP => absurd (bad_primes_over_g_trivial_tuple sel S P) hP
    muqG := fun i h P hP qu hqu => ciMuq_tie Gc _ hG.val i h P hP qu hqu
    mu0G := hG.mu
    psi0 := by
      intro P a _ ha
      show ciPsi Ch P _ = _
      have hq0 : (qOf P.1 : X.E) ≠ 0 := by exact_mod_cast (ciQOf_prime hPr (bad_primes_over_g_trivial_tuple sel S P)).ne_zero
      unfold ciPsi
      rw [mul_div_cancel₀ _ hq0, if_pos ha]
    deep := fun A' B' hA hB i hi _ _ P => H.depth.deep A' B' hA hB i hi P
    zero_uniq := ⟨⟨(), Nat.zero_le _⟩, fun _ => Subtype.ext rfl⟩
    zero_h := fun _ _ => rfl
    zero_G := fun _ => H.zero
    zero_Q := fun _ => rfl
    last_uniq := ⟨⟨(), le_refl _⟩, fun _ => Subtype.ext rfl⟩
    last_h := fun _ _ => rfl
    nonvan := (oneIdx_clauses H.one H.nonvan).1
    inj := fun i hi b b' _ => (oneIdx_clauses H.one H.nonvan).2.1 i hi b b'
    surj := (oneIdx_clauses H.one H.nonvan).2.2
    stabG := fun _ _ _ _ => Subgroup.one_mem _
    depthG := fun _ _ => rfl
    depthQ := fun P hP => absurd (bad_primes_over_g_trivial_tuple sel S P) hP
    depthQ' := fun P hP => absurd (bad_primes_over_g_trivial_tuple sel S P) hP
    boundQ := fun _ _ P hP => absurd (bad_primes_over_g_trivial_tuple sel S P) hP
    psiSupp := fun _ P x₀ y' h i => by
      rw [if_pos (bad_primes_over_g_trivial_tuple sel S P), pow_one]
      exact ((oneYbSym_of_m Ch sel _ (cstC Ch sel S Gc n) hm rfl) P (bad_primes_over_g_trivial_tuple sel S P) x₀ y' h i).1
    psiInv := fun _ P x₀ y' z hz => H.psiInv P x₀ y' z hz
    xiSupp := fun i hi _ _ P x h => H.depth.xiSupp i hi P x h
    xiInv := fun i hi _ _ P x z hz => H.depth.xiInv i hi P x z hz
    psiSuppX := fun _ P x₀ y' h => H.depth.psiSuppX P x₀ y' h
    psiInvX := fun _ P x₀ z y' hz => H.depth.psiInvX P x₀ z y' hz
    int := fun j b P => H.prInt j b.2 P
    grpQ := fun _ _ P => absurd P.2 (ciNotQ sel S P.1)
    chrQ := fun _ _ P => absurd P.2 (ciNotQ sel S P.1)
    grpG := fun j b w hbar => H.one.grpG j b.2 w hbar
    chrG := fun j b w hbar g r hr hrg hred => H.one.chrG j b.2 w hbar g r hr hrg hred }
end Formalism.L2.Ker
