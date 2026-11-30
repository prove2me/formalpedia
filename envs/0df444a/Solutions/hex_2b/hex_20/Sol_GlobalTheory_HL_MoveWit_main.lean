-- Prove2me | solution 1 for GlobalTheory.HL.MoveWit.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T15:53:41.107068+00:00
-- url     : https://prove2.me/submissions/f1f9f6fd-2552-4191-8fca-f0c72c879d1c

import Mathlib
import Definitions.hex_12.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FractionFieldToGenericStalkAlgebraMapEq
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ComplementReferenceCompactSubgroup
import Definitions.hex_8d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsometryOfSameTrace
import Definitions.hex_40.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianDoubleCosetTermBasicFacts
import Definitions.hex_29.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EichlerMapMemUnipotentCharacterStatement
import Definitions.hex_3c.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianDoubleCosetFramesDatumMovePropertiesStatement
import Definitions.hex_46.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MoveLatticeIsTermSameDatumWithWitnesses
import Theorems.hex_22.hex_7d.Thm_GlobalTheory_HL_MoveWit_h_neg_r
import Theorems.hex_1d.hex_73.Thm_GlobalTheory_HL_MoveWit_h_swap0
import Theorems.hex_27.hex_08.Thm_GlobalTheory_HL_MoveWit_eich_def
import Theorems.hex_81.hex_4e.Thm_GlobalTheory_HL_MoveWit_smulO
import Theorems.hex_e8.hex_6a.Thm_GlobalTheory_HL_MoveWit_inTh_mem
import Theorems.hex_68.hex_1b.Thm_GlobalTheory_HL_MoveWit_inTh_add
import Theorems.hex_69.hex_ff.Thm_GlobalTheory_HL_MoveWit_mem_smul
import Theorems.hex_74.hex_3c.Thm_GlobalTheory_HL_MoveWit_app_inv
import Theorems.hex_01.hex_b3.Thm_GlobalTheory_HL_MoveWit_inTh_tr
import Theorems.hex_4a.hex_27.Thm_GlobalTheory_HL_MoveWit_isSD_smul
import Theorems.hex_5f.hex_ec.Thm_GlobalTheory_HL_MoveWit_cong
import Theorems.hex_50.hex_03.Thm_GlobalTheory_HL_MoveWit_graph_sub
import Theorems.hex_3a.hex_6c.Thm_P2M_GlobalTheory_HL_MoveWit_X__eq_dd62418f5773
import Theorems.hex_26.hex_6b.Thm_P2M_GlobalTheory_HL_MoveWit_f__perp_4f16c2e0247f
import Theorems.hex_42.hex_fd.Thm_P2M_GlobalTheory_HL_MoveWit_mem_N__of_fix_b5ac78c34d59
import Theorems.hex_03.hex_ee.Thm_P2M_GlobalTheory_HL_MoveWit_f__li_1c286802a26d
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_f6.hex_09.Thm_GlobalTheory_HL_SameTrace_exists_isometry_of_same_trace
import Theorems.hex_06.hex_f9.Thm_GlobalTheory_HL_TermBasic_isSD_smul
import Theorems.hex_83.hex_e8.Thm_GlobalTheory_HL_TermBasic_mem_smul
import Theorems.hex_75.hex_76.Thm_GlobalTheory_HL_TermBasic_term_basic
import Theorems.hex_7d.hex_8e.Thm_GlobalTheory_T_eichler_map_mem_unipotent_character
import Theorems.hex_01.hex_eb.Thm_GlobalTheory_T_hermitianDoubleCosetFrames_datum_move_properties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S.Loc GlobalTheory.HL MeasureTheory
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.HL GlobalTheory.HL.MoveWit
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E]
variable {L : LocE F E} {r k : ℕ} (S : Frames L r k)
namespace GlobalTheory.HL.MoveWit
theorem _root_.solution : ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] (L : LocE F E), ∀ (r k : ℕ) (S : Frames L r k), ∀ (j : Fin r) (β βJ : ℕ) (d : S.Datum) (Λ : Submodule L.O S.V), S.IsTerm d Λ → S.InFF β (j + 1) βJ d Λ → ∀ x x' u s, S.IsMove (j + 1) d Λ x x' u s → ∃ n₀ ∈ S.N, ∃ n₀' ∈ S.N', ∃ n'' ∈ S.N', (∀ v, n₀ v = eich L S.Hm x u s v) ∧ (∀ v, n₀⁻¹ v = eich L S.Hm x (-u) (L.cj s) v) ∧ (∀ v, n₀' v = eich L S.Hm x' u s v) ∧ (∀ v ∈ perp L S.Hm S.X', n'' v = v) ∧ ((n₀⁻¹ • Λ : Submodule L.O S.V) : Set S.V) = S.moved Λ x u s ∧ S.IsTermW d (n₀⁻¹ • Λ) (n₀⁻¹ * (S.wit d Λ).1) (n'' * n₀' * (S.wit d Λ).2) := by
  intro F _ _ _ _ _ E _ _ _ L r k S j β βJ d Λ hT hF x x' u s hM
  obtain ⟨hs1, hs2, -, -, hc, hxx, -, hux, hux', -, hx'X⟩ := GlobalTheory.T.hermitianDoubleCosetFrames_datum_move_properties L r k S j β βJ d Λ hT hF x x' u s hM
  obtain ⟨hx, hx', hb, -, hu, hup, -, hss⟩ := hM
  obtain ⟨n₀, hn₀, e₀, ei₀, -, -⟩ := GlobalTheory.T.eichler_map_mem_unipotent_character L r k S S.f S.es (Or.inl ⟨rfl, rfl⟩) j x u s hx
    (fun y hy => hup y (Submodule.mem_sup_left hy)) hss
  obtain ⟨n₀', hn₀', e₀', ei₀', -, -⟩ := GlobalTheory.T.eichler_map_mem_unipotent_character L r k S S.f' S.es' (Or.inr ⟨rfl, rfl⟩) j x' u s hx'
    (fun y hy => hup y (Submodule.mem_sup_right hy)) hss
  obtain ⟨hSD, hW, -, -, hfr', -⟩ := GlobalTheory.HL.TermBasic.term_basic L r k S d Λ hT
  obtain ⟨hI, hI', hn, hn', hL, hL', had, hgr⟩ := hW
  have hxu := h_swap0 S hux
  have hx'u := h_swap0 S hux'
  have hm : ∀ v, v ∈ n₀⁻¹ • Λ ↔ n₀ v ∈ Λ := fun v => by rw [mem_smul, inv_inv]
  have hm' : ∀ v, v ∈ Λ ↔ n₀⁻¹ v ∈ n₀⁻¹ • Λ := fun v => by rw [hm, app_inv]
  have hSD₁ : IsSD L S.Hm (n₀⁻¹ • Λ) := isSD_smul S ((isomG L S.Hm).inv_mem hn₀.1.1) hSD
  have H : ∀ v ∈ Λ, v ∈ perp L S.Hm S.X' → S.InTh Λ (n₀ (n₀' v) - v) := fun v hv hp => by
    rw [e₀, e₀']
    exact cong S hSD hb hu hs1 hc hx'u hv (hp _ hx'X)
  have hfx : n₀ x = x := by rw [e₀, eich_def, hxu, hxx]; simp
  have hb₁ : S.InTh (n₀⁻¹ • Λ) (x + x') := by
    apply inTh_tr S hm
    obtain ⟨c, hc, ec⟩ := hc
    have e : n₀ (x + x') = (x + x') + algebraMap F E S.th • (-(c • (u + s • x))) := by
      rw [map_add, hfx, e₀, eich_def, hx'u, ec]; module
    rw [e]
    exact inTh_add S hb ⟨_, Λ.neg_mem (smulO S hc (Λ.add_mem hu hs1)), rfl⟩
  have hu₁ : -u ∈ n₀⁻¹ • Λ := by
    apply Submodule.neg_mem
    rw [hm, e₀, eich_def, hux, ← hss, zero_smul, sub_zero, add_smul]
    exact Λ.add_mem hu (Λ.add_mem hs1 hs2)
  have hs₁ : L.cj s • x ∈ n₀⁻¹ • Λ := by rw [hm, map_smul, hfx]; exact hs2
  have H₁ : ∀ v ∈ n₀⁻¹ • Λ, v ∈ perp L S.Hm S.X' → S.InTh (n₀⁻¹ • Λ) (n₀⁻¹ (n₀'⁻¹ v) - v) := fun v hv hp => by
    rw [ei₀, ei₀']
    exact cong S hSD₁ hb₁ hu₁ hs₁ hc (by rw [h_neg_r, hx'u, neg_zero]) hv (hp _ hx'X)
  obtain ⟨g, hg, hfix, hgL⟩ := GlobalTheory.HL.SameTrace.exists_isometry_of_same_trace L S.Hm S.herm (n₀' • Λ) (n₀⁻¹ • Λ)
    (isSD_smul S hn₀'.1.1 hSD) hSD₁ r (fun j : Fin r => S.f' j.castSucc) (f'_li S)
    (fun i j => f'_perp S _ _ (by rw [← X'_eq]; exact Submodule.subset_span ⟨j, rfl⟩)) (by
      rw [X'_eq]
      intro v hv
      rw [mem_smul]
      constructor
      · intro h
        have h1 := Λ.add_mem (inTh_mem S (H _ h (((S.N'.inv_mem hn₀').2.1 _).2 hv))) h
        rw [sub_add_cancel, app_inv] at h1
        exact (hm _).2 h1
      · intro h
        have h1 := (n₀⁻¹ • Λ).add_mem (inTh_mem S (H₁ _ h hv)) h
        rw [sub_add_cancel] at h1
        exact (hm' _).2 h1)
  rw [X'_eq] at hfix
  have hgN := mem_N'_of_fix S hg hfix
  refine ⟨n₀, hn₀, n₀', hn₀', g, hgN, e₀, ei₀, e₀', hfix, ?_, hI, hI', S.N.mul_mem (S.N.inv_mem hn₀) hn,
    S.N'.mul_mem (S.N'.mul_mem hgN hn₀') hn', ?_, ?_, fun b => ?_, ?_⟩
  · ext v
    change v ∈ n₀⁻¹ • Λ ↔ eich L S.Hm x u s v ∈ Λ
    rw [hm, e₀]
  · rw [mul_smul, ← hL]
  · rw [mul_smul, mul_smul, ← hL', hgL]
  · apply inTh_tr S hm
    have hp : (S.wit d Λ).2 (S.f' b) ∈ perp L S.Hm S.X' := (hn'.2.1 _).2 (f'_perp S b)
    have hl : (S.wit d Λ).2 (S.f' b) ∈ Λ :=
      ((hfr' (r + 1) le_rfl _).2 (Submodule.subset_span ⟨b, b.2, rfl⟩)).1
    have h1 := inTh_add S (H _ hl hp) (had b)
    rw [sub_add_sub_cancel] at h1
    have e1 : (g * n₀' * (S.wit d Λ).2) (S.f' b) = n₀' ((S.wit d Λ).2 (S.f' b)) :=
      hfix _ ((hn₀'.2.1 _).2 hp)
    have e2 : n₀ ((n₀⁻¹ * (S.wit d Λ).1) (S.f b)) = (S.wit d Λ).1 (S.f b) := app_inv S n₀ _
    rw [map_sub, e1, e2]
    exact h1
  · rw [hgr]
    exact Set.Subset.antisymm (graph_sub S hm hn₀ hn₀' H)
      (graph_sub S hm' (S.N.inv_mem hn₀) (S.N'.inv_mem hn₀') H₁)
end GlobalTheory.HL.MoveWit
