-- Prove2me | solution 1 for GlobalTheory.DegAsm.adapt_invariants
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T04:43:30.781802+00:00
-- url     : https://prove2.me/submissions/f1f2eec7-2e0b-412b-a96d-c58066e96fa5

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_0a.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AdaptSelf
import Definitions.hex_90.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummary
import Definitions.hex_13.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagFramesSameGradedDefinitePartLatticeEq
import Theorems.hex_de.hex_f9.Thm_GlobalTheory_DegAsm_AdaptInv_xa_eq
import Theorems.hex_79.hex_d9.Thm_GlobalTheory_DegAsm_AdaptInv_sameGr_symm
import Theorems.hex_43.hex_05.Thm_GlobalTheory_DegAsm_AdaptInv_x_eq
import Theorems.hex_03.hex_00.Thm_GlobalTheory_DegAsm_AdaptInv_sitesCommonSpace_v0_eq_Vp
import Theorems.hex_a2.hex_16.Thm_GlobalTheory_DegAsm_AdaptInv_dl_eq
import Theorems.hex_74.hex_c3.Thm_GlobalTheory_DegAsm_AdaptInv_inN_of
import Theorems.hex_f8.hex_98.Thm_GlobalTheory_DegAsm_AdaptInv_isAdm_iff
import Theorems.hex_4e.hex_d7.Thm_GlobalTheory_DegAsm_AdaptInv_isFramed_iff
import Theorems.hex_e8.hex_b8.Thm_GlobalTheory_DegAsm_AdaptInv_latL_eq
import Theorems.hex_3f.hex_69.Thm_GlobalTheory_DegAsm_AdaptInv_flagFramesSameGraded_definitePartLattice_eq
import Theorems.hex_d5.hex_d4.Thm_GlobalTheory_DegAsm_AdaptInv_iotaGraph_eq
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_45.hex_7b.Thm_Formalism_HermitianLatticeCounting_P_Dl_eq
import Theorems.hex_b2.hex_43.Thm_Formalism_HermitianLatticeCounting_P_Dl_injL
import Theorems.hex_7d.hex_f1.Thm_Formalism_HermitianLatticeCounting_P_X_eq_of_levels
import Theorems.hex_66.hex_fe.Thm_Formalism_HermitianLatticeCounting_P_X_iso
import Theorems.hex_b8.hex_db.Thm_Formalism_HermitianLatticeCounting_P_Xa_le_X
import Theorems.hex_1b.hex_b4.Thm_Formalism_HermitianLatticeCounting_P_e_level
import Theorems.hex_42.hex_46.Thm_Formalism_HermitianLatticeCounting_P_e_mem_X
import Theorems.hex_81.hex_bb.Thm_Formalism_HermitianLatticeCounting_P_finrank_compl
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ea.hex_45.Thm_GlobalTheory_DegCnt_NFGeom_Dl_ne
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_DegCnt_NFGeom_e_mem_II
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks


section
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt GlobalTheory.DegAsm
open scoped Pointwise ENNReal Classical
namespace GlobalTheory.DegAsm.AdaptInv
variable {K V : Type} [Field K] [StarRing K] [AddCommGroup V] [Module K V] {H : HermSpace K V} {r : ℕ}
variable {R : Type} [CommRing R] [Algebra R K] [Module R V] [IsScalarTower R K V]
end GlobalTheory.DegAsm.AdaptInv
namespace GlobalTheory.DegAsm
open AdaptInv
open NumberField in
open scoped Pointwise ENNReal Classical in
private theorem NF_j_eq_sub_finrank_II {K V : Type} [Field K] [NumberField K]
    [StarRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] {H : _root_.Formalism.HermitianLatticeCounting.S6.HermSpace K V} {r : ℕ}
    (N : _root_.GlobalTheory.DegCnt.NF H r) :
    N.j = r - Module.finrank K (_root_.Formalism.HermitianLatticeCounting.S6.II N.F N.F') := by
  have hj : N.j ≤ r := N.j_le
  have hdet : _root_.Formalism.HermitianLatticeCounting.S6.Dl N.F N.F' N.j
      (by omega) ≠ 0 := _root_.GlobalTheory.DegCnt.NFGeom.Dl_ne N
  have hsup : N.F.X = N.F.Xa N.j ⊔
      _root_.Formalism.HermitianLatticeCounting.S6.II N.F N.F' := by
    apply _root_.Formalism.HermitianLatticeCounting.P.X_eq_of_levels N.F N.j _ (by unfold _root_.Formalism.HermitianLatticeCounting.S6.II; exact inf_le_left)
    intro a ha
    exact ⟨_, _root_.GlobalTheory.DegCnt.NFGeom.e_mem_II N a ha, 1, _root_.Formalism.HermitianLatticeCounting.P.e_level N.F a⟩
  have hinf : _root_.Formalism.HermitianLatticeCounting.S6.II N.F N.F' ⊓
      N.F.Xa N.j = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hxI, hxa⟩
    have hx' : x ∈ N.F'.X := by
      unfold _root_.Formalism.HermitianLatticeCounting.S6.II at hxI
      exact hxI.2
    exact (Submodule.mem_bot K).2
      (_root_.Formalism.HermitianLatticeCounting.P.Dl_injL N.F N.F' hj hdet hxa fun u hu =>
        _root_.Formalism.HermitianLatticeCounting.P.X_iso N.F' hx' (_root_.Formalism.HermitianLatticeCounting.P.Xa_le_X N.F' _ hu))
  rw [_root_.Formalism.HermitianLatticeCounting.P.finrank_compl N.F hj _ hsup hinf]
  omega
open NumberField in
open scoped Pointwise ENNReal Classical in
private theorem NF_Dl_eq_zero_of_j_lt {K V : Type} [Field K] [NumberField K]
    [StarRing K] [AddCommGroup V] [Module K V] {H : _root_.Formalism.HermitianLatticeCounting.S6.HermSpace K V} {r : ℕ}
    (N : _root_.GlobalTheory.DegCnt.NF H r) (l : ℕ) (hl : l ≤ r + 1) (hjl : N.j < l)
    (hlr : l ≤ r) : _root_.Formalism.HermitianLatticeCounting.S6.Dl N.F N.F' l hl = 0 := by
  rw [_root_.Formalism.HermitianLatticeCounting.P.Dl_eq]
  apply Matrix.det_eq_zero_of_row_eq_zero ⟨N.j, hjl⟩
  intro b
  simp only [Matrix.of_apply]
  have hmem : N.F.e (⟨N.j, by omega⟩ : Fin r).castSucc ∈
      _root_.Formalism.HermitianLatticeCounting.S6.II N.F N.F' :=
    _root_.GlobalTheory.DegCnt.NFGeom.e_mem_II N ⟨N.j, by omega⟩ le_rfl
  have hX : N.F.e (Fin.castLE hl ⟨N.j, hjl⟩) ∈
      N.F'.X := by
    have h1 : Fin.castLE hl ⟨N.j, hjl⟩ =
        (⟨N.j, by omega⟩ : Fin r).castSucc := by
      ext
      simp
    rw [h1]
    unfold _root_.Formalism.HermitianLatticeCounting.S6.II at hmem
    exact hmem.2
  have hb : N.F'.e (Fin.castLE hl b) ∈ N.F'.X := by
    have h1 : Fin.castLE hl b = (⟨b.val, by have := b.isLt; omega⟩ : Fin r).castSucc := by
      ext
      simp
    rw [h1]
    exact _root_.Formalism.HermitianLatticeCounting.P.e_mem_X N.F' _
  exact _root_.Formalism.HermitianLatticeCounting.P.X_iso N.F' hX hb
end GlobalTheory.DegAsm
end

set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt GlobalTheory.DegAsm
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.DegAsm
open AdaptInv
open NumberField
open scoped Pointwise ENNReal Classical
namespace GlobalTheory.DegAsm
namespace _root_.GlobalTheory.DegAsm
theorem _root_.solution : ∀ (K V : Type) [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (H : _root_.Formalism.HermitianLatticeCounting.S6.HermSpace K V), _root_.Formalism.HermitianLatticesTheory.IsCMUnram K → ∀ (r : ℕ), ∀ (F F' : _root_.Formalism.HermitianLatticeCounting.S6.FlagD H r) (𝔡 : Ideal (𝓞 K)) (N : _root_.GlobalTheory.DegCnt.NF H r), _root_.GlobalTheory.DegAsm.Adapt F F' 𝔡 N → (∀ a : ℕ, N.F.Xa a = F.Xa a ∧ N.F'.Xa a = F'.Xa a) ∧ N.F.X = F.X ∧ N.F'.X = F'.X ∧ _root_.Formalism.HermitianLatticeCounting.S6.V0 N.F N.F' = _root_.Formalism.HermitianLatticeCounting.S6.V0 F F' ∧ N.j = r - Module.finrank K (_root_.Formalism.HermitianLatticeCounting.S6.II F F') ∧ (∀ (l : ℕ) (hl : l ≤ r + 1), _root_.Formalism.HermitianLatticeCounting.S6.Dl N.F N.F' l hl = _root_.Formalism.HermitianLatticeCounting.S6.Dl F F' l hl) ∧ (∀ (l : ℕ) (hl : l ≤ r + 1), N.j < l → l ≤ r → _root_.Formalism.HermitianLatticeCounting.S6.Dl F F' l hl = 0) ∧ (∀ s : V →ₗ[K] V, (N.F.InN s ↔ F.InN s) ∧ (N.F'.InN s ↔ F'.InN s)) ∧ ∀ (g : ℕ) (Λ : Submodule (𝓞 K) V), (N.IsTerm g Λ ↔ _root_.GlobalTheory.HermLat.IsFramed F F' Λ N.aa ∧ _root_.GlobalTheory.HermLat.IsAdm F F' Λ (g : 𝓞 K)) ∧ _root_.GlobalTheory.HermLat.latL N.F N.F' Λ = _root_.GlobalTheory.HermLat.latL F F' Λ ∧ _root_.GlobalTheory.HermLat.latL N.F' N.F Λ = _root_.GlobalTheory.HermLat.latL F' F Λ ∧ _root_.GlobalTheory.HermLat.flagPairDefinitePartLattice N.F N.F' Λ = _root_.GlobalTheory.HermLat.flagPairDefinitePartLattice F F' Λ ∧ _root_.GlobalTheory.HermLat.flagPairDefinitePartLattice N.F' N.F Λ = _root_.GlobalTheory.HermLat.flagPairDefinitePartLattice F' F Λ ∧ _root_.GlobalTheory.HermLat.iotaGraph N.F N.F' Λ (g : 𝓞 K) = _root_.GlobalTheory.HermLat.iotaGraph F F' Λ (g : 𝓞 K) := by
  intro K V _ _ _ _ _ _ _ _ H _ r F F' 𝔡 N hN
  unfold _root_.GlobalTheory.DegAsm.Adapt at hN
  obtain ⟨-, h, h'⟩ := hN
  have hI : _root_.Formalism.HermitianLatticeCounting.S6.II N.F N.F' = _root_.Formalism.HermitianLatticeCounting.S6.II F F' := by
    unfold _root_.Formalism.HermitianLatticeCounting.S6.II
    rw [_root_.GlobalTheory.DegAsm.AdaptInv.x_eq h, _root_.GlobalTheory.DegAsm.AdaptInv.x_eq h']
  refine ⟨fun a => ⟨_root_.GlobalTheory.DegAsm.AdaptInv.xa_eq h a, _root_.GlobalTheory.DegAsm.AdaptInv.xa_eq h' a⟩,
    _root_.GlobalTheory.DegAsm.AdaptInv.x_eq h, _root_.GlobalTheory.DegAsm.AdaptInv.x_eq h',
    _root_.GlobalTheory.DegAsm.AdaptInv.sitesCommonSpace_v0_eq_Vp h h', ?_,
    fun l hl => _root_.GlobalTheory.DegAsm.AdaptInv.dl_eq h h' l hl, ?_,
    fun s => ⟨⟨_root_.GlobalTheory.DegAsm.AdaptInv.inN_of (_root_.GlobalTheory.DegAsm.AdaptInv.sameGr_symm h) s,
      _root_.GlobalTheory.DegAsm.AdaptInv.inN_of h s⟩,
      ⟨_root_.GlobalTheory.DegAsm.AdaptInv.inN_of (_root_.GlobalTheory.DegAsm.AdaptInv.sameGr_symm h') s,
      _root_.GlobalTheory.DegAsm.AdaptInv.inN_of h' s⟩⟩,
    fun g Λ => ⟨?_, _root_.GlobalTheory.DegAsm.AdaptInv.latL_eq h h' Λ,
      _root_.GlobalTheory.DegAsm.AdaptInv.latL_eq h' h Λ,
      _root_.GlobalTheory.DegAsm.AdaptInv.flagFramesSameGraded_definitePartLattice_eq h h' Λ,
      _root_.GlobalTheory.DegAsm.AdaptInv.flagFramesSameGraded_definitePartLattice_eq h' h Λ,
      _root_.GlobalTheory.DegAsm.AdaptInv.iotaGraph_eq h h' Λ _⟩⟩
  · rw [← hI]
    exact NF_j_eq_sub_finrank_II N
  · intro l hl hjl hlr
    rw [← _root_.GlobalTheory.DegAsm.AdaptInv.dl_eq h h' l hl]
    exact NF_Dl_eq_zero_of_j_lt N l hl hjl hlr
  · unfold _root_.GlobalTheory.DegCnt.NF.IsTerm
    rw [_root_.GlobalTheory.DegAsm.AdaptInv.isFramed_iff h h',
      _root_.GlobalTheory.DegAsm.AdaptInv.isAdm_iff h h']
end _root_.GlobalTheory.DegAsm
end GlobalTheory.DegAsm
