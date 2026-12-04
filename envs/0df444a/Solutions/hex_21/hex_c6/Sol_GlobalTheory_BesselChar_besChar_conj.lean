-- Prove2me | solution 1 for GlobalTheory.BesselChar.besChar_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:11:55.968479+00:00
-- url     : https://prove2.me/submissions/3484d2fd-13a9-4189-94a5-7c149f787a92

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_36.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_EmbRelExistsUnique
import Definitions.hex_c7.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselCharacterGenericCharacterLaws
import Theorems.hex_71.hex_03.Thm_GlobalTheory_BesselChar_conj_cols
import Theorems.hex_2f.hex_21.Thm_GlobalTheory_BesselChar_conj_vec
import Theorems.hex_e6.hex_a8.Thm_GlobalTheory_BesselChar_Unip_conj
import Theorems.hex_49.hex_2d.Thm_GlobalTheory_BesselChar_inv_fix_cols
import Theorems.hex_d2.hex_f9.Thm_GlobalTheory_BesselChar_inv_fix_vec
import Theorems.hex_9d.hex_b9.Thm_GlobalTheory_BesselChar_mt_mul
import Theorems.hex_ba.hex_ed.Thm_GlobalTheory_BesselChar_mt_inv_mul
import Theorems.hex_97.hex_dd.Thm_GlobalTheory_BesselChar_mt_mul_inv
import Theorems.hex_33.hex_ff.Thm_GlobalTheory_BesselChar_mem_NFlag_iff
import Theorems.hex_71.hex_a1.Thm_GlobalTheory_BesselChar_besChar_eq
import Theorems.hex_05.hex_5c.Thm_GlobalTheory_BesselChar_exists_coords
import Theorems.hex_7c.hex_01.Thm_GlobalTheory_BesselChar_perp_fixed
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_67.hex_b6.Thm_GlobalTheory_BesselCompare_mt_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.BesselChar
variable {D : D7}
local infixl:70 " *ₘ " => HMul.hMul
variable {A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V}
namespace GlobalTheory.BesselChar
theorem _root_.solution (ψ : AddChar (AF D.host.F) ℂ) (d : BesDat A B ι) (g : GA D B) (h : GA D A)
    (hg : EmbRel B A ι g h) (n : GA D B) (hn : n ∈ NFlag B d.e) :
    g * n * g⁻¹ ∈ NFlag B d.e ∧ besChar ψ d (g * n * g⁻¹) = besChar ψ d n := by
  have he : Formalism.L2.Theta.mt B g *ₘ d.e.map (incA D) = d.e.map (incA D) := by
    ext k i
    exact congr_fun (hg.2 (fun k => d.e k i) (by funext k; exact congr_fun (congr_fun d.e_perp k) i)) k
  have hz : Formalism.L2.Theta.mt B g *ᵥ ratV d.z = ratV d.z := hg.2 d.z d.z_perpA
  have he' := inv_fix_cols (mt_inv_mul B g) he
  have hz' := inv_fix_vec (mt_inv_mul B g) hz
  constructor
  · rw [mem_NFlag_iff B d.e d.e_iso.1] at hn ⊢
    rw [mt_mul, mt_mul]
    exact hn.conj he he' (mt_mul_inv B g) (perp_fixed d.e g⁻¹ he')
  · obtain ⟨T, b, -, h1, h2⟩ := exists_coords d n hn
    rw [besChar_eq ψ d n T b h1 h2]
    refine besChar_eq ψ d _ T b ?_ ?_
    · rw [mt_mul, mt_mul]; exact conj_cols he he' h1
    · rw [mt_mul, mt_mul]; exact conj_vec he (mt_mul_inv B g) (by rw [hz', h2])
end GlobalTheory.BesselChar
