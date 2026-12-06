-- Prove2me | solution 1 for GlobalTheory.RowIndex.vol_ratio_frame
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T01:59:24.356501+00:00
-- url     : https://prove2.me/submissions/60b5267c-cf75-47fe-b93a-d9b0da61da38

import Mathlib
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_2d.hex_e1.Def_Formalism_FrobeniusOrbits_RealSubfieldLeCompositum
import Definitions.hex_c6.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VolRatioRows
import Definitions.hex_69.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VolumeRatioEqSignatureIndex
import Theorems.hex_31.hex_1e.Thm_GlobalTheory_RowIndex_exists_dual_families
import Theorems.hex_ff.hex_f6.Thm_GlobalTheory_RowIndex_hI_neg
import Theorems.hex_49.hex_c1.Thm_GlobalTheory_RowIndex_hI_smul
import Theorems.hex_fa.hex_4c.Thm_GlobalTheory_RowIndex_inMod_iff
import Theorems.hex_01.hex_92.Thm_GlobalTheory_RowIndex_sigI_hI
import Theorems.hex_e8.hex_a8.Thm_GlobalTheory_RowIndex_sigI_mem
import Theorems.hex_39.hex_f2.Thm_GlobalTheory_RowIndex_vol_ratio_rows
import Theorems.hex_ce.hex_c3.Thm_GlobalTheory_RowLev_extId_eq_map_psi
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 800000


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open GlobalTheory.RowLev GlobalTheory.RowLev.Inhab IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.RowIndex
variable {I : AutInst}
set_option maxHeartbeats 800000
theorem solution {N f k s : ℕ} (hN : N = s + k + 1 + s) (hn : I.n = N) (g : Fin 2 → ℕ)
    (hg : ∀ i, (g i).Prime) (hne : g 0 ≠ g 1) (hrad : ∀ i, (Ideal.span {((g i : ℕ) : 𝓞 I.E)}).IsRadical)
    (hsp : ∀ i (v : HeightOneSpectrum (𝓞 I.E)), ((g i : ℕ) : 𝓞 I.E) ∈ v.asIdeal → Ideal.absNorm v.asIdeal = g i)
    (hf : 0 < f) (hcard : ∀ i, {v : HeightOneSpectrum (𝓞 I.E) | ((g i : ℕ) : 𝓞 I.E) ∈ v.asIdeal}.ncard = 2 * f)
    (G : ℕ) (hG : G = g 0 * g 1) (𝔤 : Ideal (IntAf I.F I.E)) (h𝔤 : 𝔤 = Ideal.span {(G : IntAf I.F I.E)})
    (ε : IntAf I.F I.E) (e1 : ε * ε = ε) (e2 : ε * sigI I ε = 0) (e f' : Fin s → I.Lf) (z : I.Lf) (β β' : Fin k → I.Lf)
    (e3 : ∃ y : I.Lf, (1 - ε - sigI I ε) • z = (G : IntAf I.F I.E) • y)
    (g1 : ∀ a c, hI (e a) (e c) ∈ 𝔤 ∧ hI (f' a) (f' c) ∈ 𝔤 ∧ (hI (e a) (f' c) - if a = c then 1 else 0) ∈ 𝔤)
    (g2 : hI z z + 1 ∈ 𝔤) (g3 : ∀ a, hI (e a) z ∈ 𝔤 ∧ hI (f' a) z ∈ 𝔤)
    (g4 : ∀ i, hI z (β i) ∈ 𝔤 ∧ hI z (β' i) ∈ 𝔤 ∧
      ∀ a, hI (e a) (β i) ∈ 𝔤 ∧ hI (f' a) (β i) ∈ 𝔤 ∧ hI (e a) (β' i) ∈ 𝔤 ∧ hI (f' a) (β' i) ∈ 𝔤)
    (g5 : ∀ i j, (hI (β' i) (β j) - if i = j then ε else 0) ∈ 𝔤) (hβ : ∀ i, ε • β i = β i)
    (μf : Measure I.Gf) [μf.IsHaarMeasure] :
    (μf I.Kset).toReal / (μf (K2set I G (fun a => (e a).1) z.1 fun i => (β i).1)).toReal =
      Formalism.MainNotions.StandardLattice.idxLoc (ZMod (g 0)) N (Formalism.MainNotions.StandardLattice.IsRowLev k s) ^ f *
        Formalism.MainNotions.StandardLattice.idxLoc (ZMod (g 1)) N (Formalism.MainNotions.StandardLattice.IsRowLev k s) ^ f := by
  obtain ⟨b, b', b1, b2, b3, b4, b5, b6⟩ := exists_dual_families hN (hI (I := I)) e f' β β' z (-z)
  have hle : ∀ l (v : HeightOneSpectrum (𝓞 I.E)), ((g l : ℕ) : 𝓞 I.E) ∈ v.asIdeal → 𝔤 ≤ extId I v.asIdeal := by
    intro l v hv
    rw [h𝔤, Ideal.span_singleton_le_iff_mem, extId_eq_map_psi, ← map_natCast (psi I.F I.E) G]
    refine Ideal.mem_map_of_mem _ ?_
    rw [hG, Nat.cast_mul]
    fin_cases l
    · exact Ideal.mul_mem_right _ _ hv
    · exact Ideal.mul_mem_left _ _ hv
  have sw : ∀ {x y : I.Lf}, hI x y ∈ 𝔤 → hI y x ∈ 𝔤 := fun {x y} h => by
    rw [← sigI_hI, h𝔤]
    exact sigI_mem (h𝔤 ▸ h)
  have sw' : ∀ a c, (hI (f' a) (e c) - if a = c then 1 else 0) ∈ 𝔤 := fun a c => by
    have h := sigI_mem (h𝔤 ▸ (g1 c a).2.2)
    rw [map_sub, sigI_hI, apply_ite (sigI I), map_one, map_zero, if_congr eq_comm rfl rfl] at h
    exact h𝔤 ▸ h
  have e4 : 1 - ε - sigI I ε ∈ 𝔤 := by
    obtain ⟨y, hy⟩ := e3
    have h := congrArg (hI z) hy
    rw [hI_smul, hI_smul] at h
    have h' : 1 - ε - sigI I ε = (1 - ε - sigI I ε) * (hI z z + 1) - G * hI z y := by rw [← h]; ring
    rw [h']
    exact sub_mem (Ideal.mul_mem_left _ _ g2) (Ideal.mul_mem_right _ _ (h𝔤 ▸ Ideal.mem_span_singleton_self _))
  refine vol_ratio_rows hN hn g hg hne hrad hsp hf hcard ε e1 e2 (fun l v hv => hle l v hv e4) b b'
    (fun l v hv hε => ?_) b1 (fun j hj => by rw [(b2 j hj).1, (b2 j hj).2, neg_neg]) (fun j hj hj' => ?_) μf _
    fun x => ?_
  · have L := hle l v hv
    refine b6 (· ∈ extId I v.asIdeal) (fun a c => ⟨L (sw' a c), L (g1 a c).2.2, L (g1 a c).1, L (g1 a c).2.1⟩)
      (fun a c => ⟨L ((g4 c).2.2 a).2.1, L ((g4 c).2.2 a).1, L (sw ((g4 c).2.2 a).2.2.1),
        L (sw ((g4 c).2.2 a).2.2.2)⟩)
      (fun a => ⟨L (g3 a).2, L (g3 a).1, ?_, ?_⟩) (fun a c => ?_) (fun c => ⟨L (sw (g4 c).2.1), ?_⟩) ?_
    · rw [hI_neg]; exact neg_mem (L (sw (g3 a).1))
    · rw [hI_neg]; exact neg_mem (L (sw (g3 a).2))
    · have h := L (g5 a c)
      split_ifs at h ⊢
      · have := sub_mem h hε
        rwa [sub_sub, add_sub_cancel] at this
      · exact h
    · rw [hI_neg]; exact neg_mem (L (g4 c).1)
    · rw [hI_neg, ← neg_add']; exact neg_mem (L g2)
  · rw [(b4 j ⟨j.1 - s, by omega⟩ (by simp only; omega)).1, hβ]
  · subst hG
    show x ∈ I.Kset ∧ _ ↔ _
    rw [← exists_prop]
    refine exists_congr fun hx => ?_
    have hc : ∀ y : I.Lf, (latEnd hx y - y).1 = (I.fmat x - 1) *ᵥ y.1 := fun y => by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]; rfl
    simp only [hc, ← inMod_iff]
    have i1 : ∀ S, (fun a => (e a).1) '' S = Subtype.val '' (e '' S) := fun S => (Set.image_image _ _ _).symm
    have i2 : ∀ S, (fun a => (β a).1) '' S = Subtype.val '' (β '' S) := fun S => (Set.image_image _ _ _).symm
    have i3 : (Set.range fun a => (e a).1) = Subtype.val '' Set.range e := Set.range_comp Subtype.val e
    unfold K2cong
    simp only [i1, i2, i3, ← Set.image_union]
    constructor
    · rintro ⟨H1, H2, H3⟩
      refine ⟨fun j hj => ?_, fun j hj => by rw [b5, (b2 j hj).1]; exact H2⟩
      by_cases h : j.1 < s
      · rw [(b3 j ⟨_, h⟩ rfl).1, (b3 j ⟨_, h⟩ rfl).2]; exact H1 _
      · have h' : j.1 = s + (⟨j.1 - s, by omega⟩ : Fin k).1 := by simp only; omega
        rw [(b4 j _ h').1, (b4 j _ h').2]; exact H3 _
    · rintro ⟨H1, H2⟩
      refine ⟨fun a => ?_, ?_, fun a => ?_⟩
      · have ha := a.2
        have h := H1 ⟨a.1, by omega⟩ (by simp only; omega)
        rwa [(b3 _ a rfl).1, (b3 _ a rfl).2] at h
      · have h := H2 ⟨s + k, by omega⟩ rfl
        rwa [b5, (b2 _ rfl).1] at h
      · have ha := a.2
        have h := H1 ⟨s + a.1, by omega⟩ (by simp only; omega)
        rwa [(b4 _ a rfl).1, (b4 _ a rfl).2] at h
