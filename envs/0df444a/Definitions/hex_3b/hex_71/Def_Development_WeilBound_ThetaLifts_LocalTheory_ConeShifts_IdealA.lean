-- Prove2me | Definitions.hex_3b.hex_71.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_IdealA
-- name    : Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_IdealA
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T20:54:27.333619+00:00
-- url     : https://prove2.me/theorems/3b71a2ff-81d1-5f1d-8833-3608c148f0e9
-- title:
--   Ideal A
-- statement:
--   Definitions and structural lemmas for Ideal A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ConeShifts/IdealA.lean

import Definitions.hex_f4.hex_e3.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_ArchCone
import Definitions.hex_1d.hex_41.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_VaceigenDual
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_a7.hex_97.Thm_Formalism_L2_Host_unif_spec
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_a9.hex_b5.Thm_GlobalTheory_AutomorphicL2Unitary_IsSubrep_inf
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_01.hex_8c.Thm_GlobalTheory_CompanionTheory_FinHeis_Implements_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_92.hex_4d.Thm_GlobalTheory_LFun_IsParamVec_ne_zero
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_0a.hex_02.Thm_GlobalTheory_SepPoints_MeetsFibres_inf
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.ThKG.Loc.Cone.Id
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes WithZero
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Idele
open Formalism.L2.Host (IsUnitAt IsUnifAt atFin unif unif_spec)
open FractionalIdeal (count)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
abbrev FI (E : Type) [Field E] [NumberField E] : Type := FractionalIdeal (𝓞 E)⁰ E
variable (F) in

def cp (w : HeightOneSpectrum (𝓞 E)) : AE F E →+* w.adicCompletion E :=
  (evalV E w).toRingHom.comp ((finAdEquiv F E).toRingHom.comp (finTens F E))
def Lat (𝔞 : FI E) (v : Pl F) : AddSubgroup (AE F E) :=
  AddSubgroup.closure {z | ∃ a : AF F, At (evFin F v) a ∧ evFin F v a ∈ v.adicCompletionIntegers F ∧ ∃ s ∈ 𝔞, z = a ⊗ₜ[F] s}
def so (σ : E →ₐ[F] E) (o : 𝓞 E) : 𝓞 E := ⟨σ o, (RingOfIntegers.isIntegral_coe o).map (σ.restrictScalars ℤ)⟩
def cj (hσ : ∀ x, σ (σ x) = x) (𝔞 : FI E) : FI E :=
  ⟨{ carrier := {t | σ t ∈ 𝔞}
     add_mem' := fun {a b} ha hb => by
       change σ (a + b) ∈ 𝔞
       rw [map_add]; exact 𝔞.val.add_mem ha hb
     zero_mem' := by
       change σ 0 ∈ 𝔞
       rw [map_zero]; exact 𝔞.zero_mem
     smul_mem' := fun c x hx => by
       change σ ((c : E) * x) ∈ 𝔞
       rw [map_mul]; exact 𝔞.val.smul_mem (so σ c) hx }, by
    obtain ⟨a, ha, h⟩ := 𝔞.isFractional
    refine ⟨so σ a, mem_nonZeroDivisors_of_ne_zero fun e => nonZeroDivisors.ne_zero ha ?_, fun b hb => ?_⟩
    · have : σ (a : E) = 0 := congrArg Subtype.val e
      exact Subtype.ext ((map_eq_zero σ).1 this)
    · obtain ⟨c, hc⟩ := h _ hb
      refine ⟨so σ c, ?_⟩
      change σ (algebraMap _ E c) = σ a * b
      rw [hc]
      change σ ((a : E) * σ b) = _
      rw [map_mul, hσ]⟩
variable (hσ : ∀ x, σ (σ x) = x)
structure Gen (P : Finset (Pl F)) (𝔞 : FI E) (T : Finset (Pl F)) (l : (AE F E)ˣ) : Prop where
  dis : ∀ v ∈ T, v ∉ P
  inf : infTens F E l = 1
  off : ∀ v ∉ T, idem F v • (l : AE F E) = idem F v • (1 : AE F E)
  vl : ∀ w, Valued.v (cp F w l) = exp (-count E w 𝔞)
def Pr (P : Finset (Pl F)) (𝔞 : FI E) : Prop := ∀ w : HeightOneSpectrum (𝓞 E), w.under (𝓞 F) ∈ P → count E w 𝔞 = 0
end PositivityTheory.ThKG.Loc.Cone.Id
end


