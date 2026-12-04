-- Prove2me | solution 1 for GlobalTheory.AdTh.LatOf.isLatOf_tens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T02:46:00.406925+00:00
-- url     : https://prove2.me/submissions/60572c45-bfe9-4aac-8e38-618f654c8ad0

import Mathlib
import Definitions.hex_56.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PerCEmb
import Definitions.hex_66.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_ThPinsR
import Definitions.hex_af.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SelfDualLatticePairingDual
import Definitions.hex_95.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RationalHermitianRankOneLatticeSelfDual
import Definitions.hex_c1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsOpenNsmulCompletedHomLatticeFiniteAdelic
import Definitions.hex_bb.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenMapTranspose
import Theorems.hex_ce.hex_26.Thm_GlobalTheory_AdTh_LatOf_selfD_aMul
import Theorems.hex_85.hex_bf.Thm_GlobalTheory_AdTh_LatOf_fg_of_star
import Theorems.hex_18.hex_42.Thm_GlobalTheory_AdTh_LatOf_unimod_of_star
import Theorems.hex_5c.hex_cb.Thm_GlobalTheory_AdTh_LatOf_mem_latRat_iff
import Theorems.hex_ea.hex_f7.Thm_GlobalTheory_AdTh_LatOf_eq_of_parts
import Theorems.hex_a8.hex_6d.Thm_GlobalTheory_AdTh_LatOf_finTens_mem_iff
import Theorems.hex_6e.hex_c8.Thm_GlobalTheory_LatOpen_isOpen_nsmul_latO
import Theorems.hex_13.hex_3c.Thm_GlobalTheory_LatVac_infPart_of_mem
import Theorems.hex_ae.hex_53.Thm_GlobalTheory_LatVac_infPart_pair
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.Bst.map_id



set_option autoImplicit false
open NumberField Matrix Complex MeasureTheory IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open scoped TensorProduct Classical ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.AdTh GlobalTheory.AdTh.LatOf
open GlobalTheory.LatVac
variable {D : D7}
namespace GlobalTheory.AdTh.LatOf
theorem _root_.solution : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (V W : HSp D) (r g : ℕ) (hr : W.rank = r) (X : Data D.host.E r) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (idx : Fin g ≃ X.Ψ × Fin r), IsStdChar D ψ (-1) → IsInfFam θ → V.gram = 1 → Even V.rank → IsMod W hr X → IsSympl X bas → ∀ (ΛV : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)) (ΛW : Submodule (𝓞 D.host.E) (Fin W.rank → D.host.E)) (Λ' : Lt D.host.E V.rank) (L : Lt D.host.E r), IsSelfDualC V ΛV → IsSelfDualC W ΛW → (∀ v : Fin V.rank → D.host.E, v ∈ Λ' ↔ (fun j => star (v j)) ∈ ΛV) → (∀ L₀ : Submodule (𝓞 D.host.E) (Fin W.rank → D.host.E), L₀ = Submodule.span (𝓞 D.host.E) {w | ∃ a : D.host.E, a ∈ D.host.AA ∧ ∃ v ∈ ΛW, w = a • v} → L = latR hr L₀) → IsLatOf V W hr (latO V W (ΛV : Set (Fin V.rank → D.host.E)) (ΛW : Set (Fin W.rank → D.host.E)) fun _ => True) (tens Λ' L) ∧ SelfD X L ∧ (⟨Λ'⟩ : Formalism.L2.Pj.GenLat D.host.E V.rank).Unimod ∧ Λ'.FG := by
  intro D ψ θ V W r g hr X bas idx hψ _ hV _ hX _ ΛV ΛW Λ' L hΛV hΛW hs hL
  subst hr
  have hL' : L = aMul ΛW := by
    rw [hL (aMul ΛW) rfl]
    exact Submodule.map_id _
  subst hL'
  have hinf : ∀ u ∈ latO V W (ΛV : Set (Fin V.rank → D.host.E)) (ΛW : Set (Fin W.rank → D.host.E)) fun _ => True,
      u.map (infPart D) = 0 := fun u hu => Matrix.ext fun i j => infPart_of_mem hu i j
  refine ⟨⟨hinf, ⟨_, GlobalTheory.LatOpen.isOpen_nsmul_latO D V W ΛV ΛW hΛV hΛW 1 one_pos, fun u hu => ⟨fun h => ?_, ?_⟩⟩,
    fun γ u hu => ?_⟩, selfD_aMul W X hX hΛW, unimod_of_star V hV hΛV hs, fg_of_star hΛV.1.fg hs⟩
  · refine ⟨u, h, ?_⟩
    rw [one_smul, sub_self]
    exact Matrix.ext fun _ _ => RingHom.map_zero (finPart D)
  · rintro ⟨l, hl, h⟩
    have : u = l := by
      refine eq_of_parts (hu.trans (hinf l hl).symm) (Matrix.ext fun i j => ?_)
      have h1 : finPart D (u i j - l i j) = 0 := by
        have := congrFun (congrFun h i) j
        rwa [one_smul] at this
      rw [RingHom.map_sub, sub_eq_zero] at h1
      exact h1
    rwa [this]
  · have : u = finTens 1 γ :=
      eq_of_parts (hu.1.trans (Matrix.ext fun i j => (infPart_pair _ _).symm)) (hu.2.trans rfl)
    rw [this, finTens_mem_iff hψ hΛV hΛW]
    exact mem_latRat_iff V W hV ΛW hs γ
end GlobalTheory.AdTh.LatOf
