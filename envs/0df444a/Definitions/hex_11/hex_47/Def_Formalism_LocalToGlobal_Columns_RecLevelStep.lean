-- Prove2me | Definitions.hex_11.hex_47.Def_Formalism_LocalToGlobal_Columns_RecLevelStep
-- name    : Formalism_LocalToGlobal_Columns_RecLevelStep
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T01:16:28.278018+00:00
-- url     : https://prove2.me/theorems/1147487f-c611-537c-ab51-f4a6b6089be7
-- title:
--   Rec Level Step
-- statement:
--   Definitions and structural lemmas for Rec Level Step, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelStep.lean

import Definitions.hex_3c.hex_63.Def_Formalism_LocalToGlobal_Columns_RecLevelAsm
import Definitions.hex_eb.hex_f0.Def_Formalism_LocalToGlobal_Columns_RecLevelLocP
import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_17.hex_1c.Thm_Formalism_L2_Col_BasePi_ne_zero
import Theorems.hex_6e.hex_55.Thm_Formalism_L2_Col_BasePi_over_unique
import Theorems.hex_c8.hex_27.Thm_Formalism_L2_Col_T_notMem_vGs
import Theorems.hex_19.hex_36.Thm_Formalism_L2_Col_baseLb_dual
import Theorems.hex_dd.hex_2f.Thm_Formalism_L2_Col_baseLb_fin
import Theorems.hex_84.hex_3d.Thm_Formalism_L2_Col_baseLb_int
import Theorems.hex_14.hex_10.Thm_Formalism_L2_Col_baseLb_span
import Theorems.hex_60.hex_93.Thm_Formalism_L2_Col_basePi_of_ok
import Theorems.hex_a8.hex_e3.Thm_Formalism_L2_Col_colBase_index
import Theorems.hex_e9.hex_e4.Thm_Formalism_L2_Col_fLoc_L
import Theorems.hex_0d.hex_03.Thm_Formalism_L2_Col_fLoc_natCast_smul_eq_zero_of_dvd
import Theorems.hex_48.hex_19.Thm_Formalism_L2_Col_fLoc_ne
import Theorems.hex_b8.hex_be.Thm_Formalism_L2_Col_fMod_card
import Theorems.hex_b5.hex_41.Thm_Formalism_L2_Col_levLoc_eq_levelVL
import Theorems.hex_29.hex_ef.Thm_Formalism_L2_Col_levLoc_eq_stabFun
import Theorems.hex_ae.hex_4f.Thm_Formalism_L2_Col_levLoc_le
import Theorems.hex_8e.hex_17.Thm_Formalism_L2_Col_levLoc_le_levelVL
import Theorems.hex_7d.hex_76.Thm_Formalism_L2_Col_levTyp_eq_one
import Theorems.hex_7c.hex_b5.Thm_Formalism_L2_Col_levU_compact
import Theorems.hex_3d.hex_c7.Thm_Formalism_L2_Col_levU_eq_prod
import Theorems.hex_86.hex_62.Thm_Formalism_L2_Col_levU_open
import Theorems.hex_e2.hex_97.Thm_Formalism_L2_Col_mem_divs
import Theorems.hex_78.hex_93.Thm_Formalism_L2_Col_mem_plUnder_iff_norm
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
namespace Formalism.L2.Col
open Formalism.L2.DIV (Pl kP)
section Gen
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] {ST SG : Finset (Pl E)} (Hw : ∀ w : SG, Subgroup (GL (Fin n) (𝓞 E ⧸ w.1.asIdeal)))
  {π : 𝓞 E} {T f : ℕ}
def stepOf (hB : BasePi ST π) (hTπ : π * cO E π = (T : 𝓞 E)) (hST : ∀ P : Pl E, P ∈ ST ↔ π ∈ P.asIdeal)
    (hcard : ∀ P ∈ ST, Nat.card (𝓞 E ⧸ P.asIdeal) = T) (hSG : ∀ v : HeightOneSpectrum (𝓞 F), (T : 𝓞 F) ∈ v.asIdeal → v ∉ plUnder F SG)
    (hidx : (baseLb E n ST).toAddSubgroup.relIndex
      (Submodule.span (𝓞 E) (Formalism.BasicNotions.dualSet (hc.sig : E →+* E) (1 : Matrix (Fin n) (Fin n) E) (baseLb E n ST))).toAddSubgroup = T ^ (2 * f))
    (lam : (Subgroup.pi Set.univ Hw : Subgroup (GLG E n SG)) →* ℂˣ) :
    Formalism.L2.Forms.StepLevel F E hc.sig (1 : Matrix (Fin n) (Fin n) E) T f (plUnder F SG) where
  Lb := baseLb E n ST
  Lb_fin := baseLb_fin n ST
  Lb_span := baseLb_span n ST
  Lb_int := baseLb_int hc n ST
  Lb_dual := baseLb_dual hc n ST (fun P hP => (hST P).1 hP) hTπ
  Lb_index := hidx
  Uloc := levLoc hc n ST SG (Subgroup.pi Set.univ Hw)
  Uloc_le := levLoc_le hc n ST SG _
  Uloc_lev := levLoc_le_levelVL hc n ST SG _
  Uloc_hyp v hv hT := levLoc_eq_levelVL hc n ST SG _ v
    (fun h => hT ((mem_plUnder_iff_norm hc hST T hTπ v).1 h)) hv
  fM v _ := fMod hc n ST v
  fT v _ := fLoc hc n ST v
  fT_ne v h := fLoc_ne hc n v hB ((mem_plUnder_iff_norm hc hST T hTπ v).2 h)
  fT_T v _ x := fLoc_natCast_smul_eq_zero_of_dvd hc n v hB T ⟨cO E π, hTπ.symm⟩ x
  fM_card v h := by
    obtain ⟨P, hP, hov⟩ := (mem_plUnder_iff_norm hc hST T hTπ v).2 h
    rw [fMod_card hc n v hB hP hov (hB.over_unique hc hP hov), hcard P hP]
  fT_L v _ x hx := fLoc_L hc n v x hx
  UlocAlt v h := levLoc_eq_stabFun hc n SG _ v hB (hSG v h)
  U := levU hc n ST SG (Subgroup.pi Set.univ Hw)
  U_eq x := levU_eq_prod hc n ST SG Hw x
  U_compact := levU_compact hc n ST SG _
  U_open := levU_open hc n ST SG _
  chi := levTyp lam
  chi_triv x h := levTyp_eq_one hc n ST SG _ lam x h
end Gen
section Col
open Formalism.BasicNotions (Ranks)
variable {X : Fields} {Pr : Primes X} {R : Ranks}
theorem rls_T_notUnder (hPr : Pr.Ok) (u : Pr.Word) (v : HeightOneSpectrum (𝓞 X.F)) (h : (Pr.T u : 𝓞 X.F) ∈ v.asIdeal) :
    v ∉ plUnder X.F Pr.vGs := by
  rintro ⟨w, hw, hov⟩
  apply T_notMem_vGs hPr u ⟨w, hw⟩
  have : (Pr.T u : 𝓞 X.F) ∈ w.asIdeal.comap (algebraMap (𝓞 X.F) (𝓞 X.E)) := hov ▸ h
  rwa [Ideal.mem_comap, map_natCast] at this
theorem rls_vT_iff (hX : X.Ok) (hPr : Pr.Ok) (u : Pr.Word) (P : Pl X.E) : P ∈ Pr.vT u ↔ Pr.piT u ∈ P.asIdeal :=
  mem_divs (basePi_of_ok hX hPr u).ne_zero P
def colStep (hc : Formalism.BasicNotions.CMData X.F X.E) (hX : X.Ok) (hPr : Pr.Ok) (Ch : Chars X Pr R.m) (σ₀ : X.K →+* ℂ) (u : Pr.Word) (j : ℕ) :
    Formalism.L2.Forms.StepLevel X.F X.E hc.sig (1 : Matrix (Fin (R.N j)) (Fin (R.N j)) X.E) (Pr.T u) X.f (plUnder X.F Pr.vGs) :=
  stepOf hc (R.N j) (fun w => (colLev Ch j w).H) (basePi_of_ok hX hPr u) (hPr.piT_norm u) (rls_vT_iff hX hPr u)
    (fun P hP => (hPr.vT_norm u P hP : Ideal.absNorm P.asIdeal = Pr.T u)) (rls_T_notUnder hPr u)
    (colBase_index hc (R.N j) hPr u) ((Units.map σ₀.toMonoidHom).comp (colLev Ch j).chr)
end Col
end Formalism.L2.Col


