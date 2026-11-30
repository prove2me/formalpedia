-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_LinEmbed_proof_a02497b155e7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:48:43.642137+00:00
-- url     : https://prove2.me/submissions/1fe9dd8b-f5bb-44b3-a05e-0a175f814102

import Mathlib
import Definitions.hex_eb.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_LinEmbedSt
import Definitions.hex_c5.hex_b2.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_LinEmbedAlg
import Definitions.hex_e4.hex_18.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PLinEmbed
import Theorems.hex_fb.hex_13.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_LinEmbed_cycEval_mapDomain_b14593ee65ae
import Theorems.hex_b1.hex_0a.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_LinEmbed_isMultiHomog_blockLinSubst_dac421ad18a6
import Theorems.hex_1e.hex_c1.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_LinEmbed_isProjVarF_comap_418cc18913ce
import Theorems.hex_d6.hex_f2.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_LinEmbed_ptDeg_comap_42f6d6529974
import Theorems.hex_01.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_LinEmbed_ratDiv_comap_4a18a5485c76
import Theorems.hex_4a.hex_e7.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_DivisorCycleSwap_divCycle_apply_of_not_mem
import Theorems.hex_dd.hex_60.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_coordProd_not_mem
import Theorems.hex_d2.hex_06.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_cycEval_congr
import Theorems.hex_b4.hex_27.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_isMultiHomog_coordProd
import Theorems.hex_75.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_isProjVarF_of_mem_divSupp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 LinEmbed
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
namespace LinEmbed
theorem _root_.solution : LinEmbed.Statement := by
  intro F _ K K' _ _ ι ι' _ _ e A hA I I' hI hI' V d L hV
  induction d generalizing V with
  | zero =>
    have hV' := isProjVarF_comap hA hV
    have hi : IsChart V fun k => (hV.1.2.2 k).choose := fun k => (hV.1.2.2 k).choose_spec
    have hi' : IsChart (V.comap (blockLinSubst e A).toRingHom) fun k' => (hV'.1.2.2 k').choose :=
      fun k' => (hV'.1.2.2 k').choose_spec
    rw [hI'.1 _ _ _ hV' hi', hI.1 V L _ hV hi, ptDeg_comap hA hV hi hi']
  | succ n ih =>
    obtain ⟨L0, a, rfl⟩ : ∃ (L0 : Fin n → K → ℤ) (a : K → ℤ),
        L = Fin.snoc (α := fun _ => K → ℤ) L0 a :=
      ⟨Fin.init L, L (Fin.last n), (Fin.snoc_init_self L).symm⟩
    have hL : (fun j => Fin.snoc (α := fun _ => K → ℤ) L0 a j ∘ e) =
        Fin.snoc (α := fun _ => K' → ℤ) (fun j => L0 j ∘ e) (a ∘ e) := by
      funext j
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simp only [Fin.snoc_last]
      · simp only [Fin.snoc_castSucc]
    have hV' := isProjVarF_comap hA hV
    set i' : ∀ k', ι' k' := fun k' => (hV'.1.2.2 k').choose
    have hi' : IsChart (V.comap (blockLinSubst e A).toRingHom) i' := fun k' => (hV'.1.2.2 k').choose_spec
    have hf' := isMultiHomog_coordProd (F := F) i' (fun k' => (a (e k')).toNat)
    have hg' := isMultiHomog_coordProd (F := F) i' (fun k' => (-a (e k')).toNat)
    have hf'V := coordProd_not_mem hV'.1.1 i' hi' (fun k' => (a (e k')).toNat)
    have hg'V := coordProd_not_mem hV'.1.1 i' hi' (fun k' => (-a (e k')).toNat)
    have hsec' : IsRatSection (V.comap (blockLinSubst e A).toRingHom) (a ∘ e) _ _ :=
      ⟨_, _, hf', hg', hf'V, hg'V, fun k' => Int.toNat_sub_toNat_neg _⟩
    have hφf := isMultiHomog_blockLinSubst (A := A) hf'
    have hφg := isMultiHomog_blockLinSubst (A := A) hg'
    have hsec : IsRatSection V a (blockLinSubst e A (∏ k', (X ⟨k', i' k'⟩ : MRingOver F ι') ^ (a (e k')).toNat))
        (blockLinSubst e A (∏ k', (X ⟨k', i' k'⟩ : MRingOver F ι') ^ (-a (e k')).toNat)) :=
      ⟨_, _, hφf, hφg, hf'V, hg'V, fun k => by
        simp only [Function.comp_apply, Equiv.apply_symm_apply]
        exact Int.toNat_sub_toNat_neg _⟩
    rw [hL, hI'.2 _ n _ _ _ _ hV' hsec', hI.2 V n L0 a _ _ hV hsec, ratDiv_comap hA,
      cycEval_mapDomain]
    refine cycEval_congr fun W hW => ?_
    have hmem : W ∈ divSupp V (blockLinSubst e A (∏ k', (X ⟨k', i' k'⟩ : MRingOver F ι') ^ (a (e k')).toNat)) ∨
        W ∈ divSupp V (blockLinSubst e A (∏ k', (X ⟨k', i' k'⟩ : MRingOver F ι') ^ (-a (e k')).toNat)) := by
      by_contra h
      push Not at h
      apply hW
      simp only [ratDiv, Finsupp.coe_sub, Pi.sub_apply, Finsupp.mapRange_apply,
        DivisorCycleSwap.divCycle_apply_of_not_mem h.1, DivisorCycleSwap.divCycle_apply_of_not_mem h.2, Nat.cast_zero, sub_zero]
    have hWn : IsProjVarF W n :=
      hmem.elim (isProjVarF_of_mem_divSupp hV hφf hf'V) (isProjVarF_of_mem_divSupp hV hφg hg'V)
    exact ih W L0 hWn
end LinEmbed
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
