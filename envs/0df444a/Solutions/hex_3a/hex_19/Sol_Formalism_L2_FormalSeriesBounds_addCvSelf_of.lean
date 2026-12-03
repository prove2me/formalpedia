-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.addCvSelf_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T04:50:13.52909+00:00
-- url     : https://prove2.me/submissions/dc12b6d6-c13b-4ec8-9fba-4ee09c5cf6a1

import Definitions.hex_f6.hex_73.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePCartSelfSt
import Definitions.hex_ad.hex_03.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieGermI
import Definitions.hex_67.hex_5a.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePAddCvSelf
import Theorems.hex_1b.hex_b9.Thm_Formalism_L2_FormalSeriesBounds_FBChart_addCvCol
import Theorems.hex_8c.hex_95.Thm_Formalism_L2_FormalSeriesBounds_FBChart_rawSelf_sg
import Theorems.hex_fc.hex_59.Thm_Formalism_BaseCaseIdentities_OrdGE_sum
import Theorems.hex_82.hex_79.Thm_Formalism_L2_FormalSeriesBounds_InL_sum
import Theorems.hex_2c.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_sum
import Theorems.hex_75.hex_c2.Thm_Formalism_L2_FormalSeriesBounds_subst_inCol


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries
variable {C : Type} [Field C]
variable [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ} (Y : FBChart C V O dd)
variable {d : ℕ} {I0 : Type} [Fintype I0] (p : SelfData Y d I0)
namespace Formalism.L2.FormalSeriesBounds
theorem _root_.solution (hG : GermIAllSt) : AddCvSelfSt := by
  intro C _ _ V O _ _ dd Y d _ I0 _ p γ γ' hγ hγ'
  have hA := Y.addCvCol (hG C V O dd Y)
  choose G hGcv hGlg hGsg using fun c : Fin 2 =>
    hA (fun i => γ (c, i)) (fun i => γ' (c, i)) (fun i => hγ (c, i)) (fun i => hγ' (c, i))
  have hcv : IsCv V (fun x : Fin 2 × Fin dd => G x.1 x.2) := fun x => hGcv x.1 x.2
  have along : ∀ δ : Fin 2 × Fin dd → PowerSeries C, IsCv V δ → ∀ c (f : MvPowerSeries (Fin dd) C),
      alongCv δ (inCol c f) = alongCv (fun i => δ (c, i)) f :=
    fun δ hδ c f => subst_inCol (fun x => (hδ x).1) c f
  have hsum : ∀ δ : Fin 2 × Fin dd → PowerSeries C, IsCv V δ → ∀ f : Fin 2 → MvPowerSeries (Fin dd) C,
      alongCv δ (∑ c, inCol c (f c)) = ∑ c, alongCv (fun i => δ (c, i)) (f c) := by
    intro δ hδ f
    have hS := hasSubst_of_constantCoeff_zero fun x => (hδ x).1
    unfold alongCv
    rw [← MvPowerSeries.coe_substAlgHom hS, map_sum, MvPowerSeries.coe_substAlgHom hS]
    exact Finset.sum_congr rfl fun c _ => along δ hδ c (f c)
  refine ⟨fun x => G x.1 x.2, hcv, ?_, ?_⟩
  · rintro ⟨c, i⟩
    show alongCv _ (inCol c (un1 (Y.lg i))) = alongCv γ (inCol c (un1 (Y.lg i))) + alongCv γ' (inCol c (un1 (Y.lg i)))
    rw [along _ hcv c, along γ hγ c, along γ' hγ' c]
    exact hGlg c i
  · intro v hv
    rw [Y.rawSelf_sg p v, hsum _ hcv, hsum γ hγ, hsum γ' hγ', ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine ⟨?_, fun n => ?_⟩
    · rw [map_sum]
      exact Finset.sum_eq_zero fun c _ => (hGsg c _ (fun i => hv (c, i))).1
    · rw [map_sum]
      exact VF.Ge.sum fun c _ => (hGsg c _ (fun i => hv (c, i))).2 n
end Formalism.L2.FormalSeriesBounds
