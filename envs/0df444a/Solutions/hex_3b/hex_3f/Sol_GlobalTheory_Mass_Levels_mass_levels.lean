-- Prove2me | solution 1 for GlobalTheory.Mass.Levels.mass_levels
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:09:37.40714+00:00
-- url     : https://prove2.me/submissions/c2e4b6f5-5761-4deb-89e0-5aa332e66e48

import Mathlib
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_a4.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassEqSumOfBijective
import Definitions.hex_31.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompactAdele
import Definitions.hex_00.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletedLatticeStabilizerCompactOpen
import Definitions.hex_c0.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CmDataIsCMExtAndGramIsHermND
import Definitions.hex_58.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasureToRealEqMass
import Theorems.hex_93.hex_cf.Thm_GlobalTheory_Mass_Levels_mass_eq_fin
import Theorems.hex_f9.hex_b8.Thm_GlobalTheory_Mass_Levels_mass_eq_adelic
import Theorems.hex_43.hex_7e.Thm_GlobalTheory_Mass_Levels_comap_finE
import Theorems.hex_c0.hex_48.Thm_GlobalTheory_Mass_Levels_classSumOK_iff
import Theorems.hex_79.hex_13.Thm_GlobalTheory_Mass_Levels_classSumOK_iff_toLev
import Theorems.hex_26.hex_4b.Thm_GlobalTheory_Mass_Levels_clSum_one
import Theorems.hex_0d.hex_3f.Thm_GlobalTheory_Mass_Levels_classSumOK_of_isTotDef
import Theorems.hex_eb.hex_6b.Thm_GlobalTheory_Mass_Levels_mass_pos
import Theorems.hex_b6.hex_1c.Thm_GlobalTheory_Mass_Levels_measure_toReal_eq_mass
import Theorems.hex_ce.hex_f7.Thm_GlobalTheory_Mass_Levels_toLev_latLev
import Theorems.hex_a8.hex_f7.Thm_GlobalTheory_Mass_Levels_latStab_compact_open
import Theorems.hex_27.hex_c0.Thm_GlobalTheory_Mass_Levels_inf_comap_latStab
import Theorems.hex_cb.hex_9d.Thm_GlobalTheory_Mass_Levels_levA_latLev
import Theorems.hex_1e.hex_eb.Thm_GlobalTheory_Mass_Levels_eq_latStab
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Lev MeasureTheory NumberField Matrix
open Formalism.UG (bc inclE stabAt IsTotDef Jpq)
open Formalism.L2.DIV (UA UQ UR Cl Gam)
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.Levels
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (V : HSp D) (K : Subgroup (GL (Fin V.rank) (EAf D)))
variable {V K}
variable (V)
namespace GlobalTheory.Mass.Levels
theorem _root_.solution (D : D7) (V : HSp D) :
    (∀ K : Subgroup (GL (Fin V.rank) (EAf D)),
      unitaryMass D.sp.cm.sig V.gram (toLev V K) =
        classMass (UQ D.sp.cm V.gram) (K.subgroupOf (UA D.sp.cm V.gram)) ∧
      unitaryMass D.sp.cm.sig V.gram (toLev V K) = classMass (GQ V) (K.comap (finE V)) ∧
      K.comap (finE V) = levA V K ⊔ GinfC V ∧
      clSum V K (fun _ => 1) (fun _ => 1) = (unitaryMass D.sp.cm.sig V.gram (toLev V K) : ℂ) ∧
      (ClassSumOK V K ↔ FiniteClasses (UQ D.sp.cm V.gram) (K.subgroupOf (UA D.sp.cm V.gram))) ∧
      (IsTotDef D.sp.cm.sig V.gram → IsCompact (toLev V K : Set (HA (Af D.host.F) D.sp.cm.sig V.gram)) →
        IsOpen (toLev V K : Set (HA (Af D.host.F) D.sp.cm.sig V.gram)) →
        ClassSumOK V K ∧ 0 < unitaryMass D.sp.cm.sig V.gram (toLev V K) ∧
        ∀ (μ : Measure (GA D V)) (𝓕 : Set (GA D V)), IsMeasLevDef V K μ → IsFundamentalDomain (GQ V) 𝓕 μ →
          (μ 𝓕).toReal = unitaryMass D.sp.cm.sig V.gram (toLev V K))) ∧
    toLev V (latLev V) = latStab V ∧ (levA V (latLev V) : Set (GA D V)) = KsphC V ∅ ∧
    (∀ π : GA D V →* HA (Af D.host.F) D.sp.cm.sig V.gram, IsFinProj D.sp.cm.sig V.gram π →
      ∀ S : Subgroup (HA (Af D.host.F) D.sp.cm.sig V.gram),
        ((GfC V ⊓ S.comap π : Subgroup (GA D V)) : Set (GA D V)) = KsphC V ∅ ↔ S = latStab V) ∧
    IsCompact (latStab V : Set (HA (Af D.host.F) D.sp.cm.sig V.gram)) ∧
    IsOpen (latStab V : Set (HA (Af D.host.F) D.sp.cm.sig V.gram)) ∧
    (IsTotDef D.sp.cm.sig V.gram → ClassSumOK V (latLev V) ∧
      FiniteClasses (ratIn (Af D.host.F) D.sp.cm.sig V.gram) (latStab V) ∧
      0 < unitaryMass D.sp.cm.sig V.gram (latStab V)) := by
  obtain ⟨hc, ho⟩ := latStab_compact_open V
  refine ⟨fun K => ⟨mass_eq_fin V K, mass_eq_adelic V K, comap_finE V K, clSum_one V K, classSumOK_iff V K,
    fun hd hc ho => ⟨classSumOK_of_isTotDef hd hc ho, mass_pos hd hc ho,
      fun _ _ hμ h𝓕 => measure_toReal_eq_mass hd hc ho hμ h𝓕⟩⟩, toLev_latLev V, levA_latLev V,
    fun π hπ S => ⟨eq_latStab V hπ, fun h => h ▸ inf_comap_latStab V hπ⟩, hc, ho, fun hd => ?_⟩
  rw [← toLev_latLev] at hc ho ⊢
  have h := classSumOK_of_isTotDef hd hc ho
  exact ⟨h, (classSumOK_iff_toLev V _).1 h, mass_pos hd hc ho⟩
end GlobalTheory.Mass.Levels
