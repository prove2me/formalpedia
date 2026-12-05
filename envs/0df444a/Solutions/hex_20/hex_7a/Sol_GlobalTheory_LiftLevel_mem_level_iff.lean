-- Prove2me | solution 1 for GlobalTheory.LiftLevel.mem_level_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T23:44:16.205584+00:00
-- url     : https://prove2.me/submissions/f7ca69f6-6826-4815-bb41-a8e298d7d2ce

import Mathlib
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_b5.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_RhoGeo
import Definitions.hex_37.hex_2c.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFormsFiniteDimensionalOf
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThProps
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_UnitaryNorms_CharUniq
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_be.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHalfOfBasePins
import Definitions.hex_f2.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CompletedLatticeEqAdelicCompletionAndGram
import Definitions.hex_04.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelCharacterEmbeddingCompat
import Theorems.hex_36.hex_0f.Thm_GlobalTheory_LiftLevel_redFn_of_cong
import Theorems.hex_d8.hex_1a.Thm_P2M_GlobalTheory_LiftLevel_cong_of_redFn__15bda6d26c14
import Theorems.hex_75.hex_d1.Thm_GlobalTheory_LiftLevel_mulVec_mem_of_cong
import Theorems.hex_ff.hex_51.Thm_GlobalTheory_LiftLevel_latHat_iff_frame
import Theorems.hex_72.hex_fb.Thm_GlobalTheory_LiftLevel_swap_surj
import Theorems.hex_05.hex_d7.Thm_GlobalTheory_LiftLevel_swap_cong_iff
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_58.hex_42.Thm_GlobalTheory_LevSplit_mem_St_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LiftLevel
variable {D : D7}
set_option maxHeartbeats 800000
namespace GlobalTheory.LiftLevel
theorem _root_.solution {V : HSp D} {β : GL (Fin V.rank) (Lev.EAf D)}
    {Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)} (h : IsSDFrame V β Λ 1)
    {Kf : Subgroup (GA D V)} {N M : ℕ} {I J : Ideal (𝓞 D.host.E)} (hK : IsLevelK V N Kf) (hH : KfHalf V Kf M J)
    (hI : Squarefree I) (hIJ : I * J = Ideal.span {(M : 𝓞 D.host.E)}) (hN : (N : 𝓞 D.host.E) ∈ I) (k : GA D V) :
    (k ∈ GfC V ∧ Lev.finE V k ∈ St β ∧ ∀ PP : Pl D.host.E, I ≤ PP.asIdeal → redFn β PP (Lev.finE V k) = 1) ↔
      k ∈ Kf := by
  have hβ : IsFrame β Λ := h.choose_spec.1
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine (hH k).2 ⟨h1, fun b hb z hz => ?_⟩
    obtain ⟨w, hw, e⟩ := cong_of_redFn' hβ h2 hI hIJ h3 hb _ ((latHat_iff_frame h z).1 hz)
    obtain ⟨y, rfl⟩ := swap_surj w
    refine ⟨y, (latHat_iff_frame h y).2 hw, (swap_cong_iff V k M _ y).2 ?_⟩
    have e1 : (fun i => Lev.swapAE D (halfVec V b z i)) =
        fun i => (oToS D.host.F D.host.E b).1 * Lev.swapAE D (z i) := by
      funext i
      exact (Lev.swapAE D).map_mul _ _
    rw [e1]
    exact e
  · intro hk
    have key : ∀ k ∈ Kf, ∀ z ∈ Formalism.L2.Herm.hatL (F := D.host.F) Λ, ∃ w ∈ Formalism.L2.Herm.hatL (F := D.host.F) Λ,
        (Lev.finE V k).1 *ᵥ z - z = N • w := by
      intro k hk z hz
      obtain ⟨z, rfl⟩ := swap_surj z
      obtain ⟨y, hy, e⟩ := ((hK k).1 hk).2 z ((latHat_iff_frame h z).2 hz)
      exact ⟨_, (latHat_iff_frame h y).1 hy, (swap_cong_iff V k N z y).1 e⟩
    have e : (Lev.finE V k)⁻¹ = Lev.finE V k⁻¹ := ((Lev.finE V).map_inv k).symm
    have h3 := mulVec_mem_of_cong (x := Lev.finE V k⁻¹) (key k⁻¹ (Kf.inv_mem hk))
    rw [← e] at h3
    have hS : Lev.finE V k ∈ St β := (GlobalTheory.LevSplit.mem_St_iff β Λ hβ _).2
      ⟨mulVec_mem_of_cong (x := Lev.finE V k) (key k hk), h3⟩
    exact ⟨((hK k).1 hk).1, hS, fun PP hP => redFn_of_cong hβ hS (key k hk) (hP hN)⟩
end GlobalTheory.LiftLevel
