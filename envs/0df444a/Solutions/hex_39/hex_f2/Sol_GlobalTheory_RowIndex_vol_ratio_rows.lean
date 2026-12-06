-- Prove2me | solution 1 for GlobalTheory.RowIndex.vol_ratio_rows
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T01:28:09.898811+00:00
-- url     : https://prove2.me/submissions/5d284868-9af3-423d-965b-ec345f13b5a2

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_66.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsReduction
import Definitions.hex_6d.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnramifiedDegreeOneOfNcardPlacesOver
import Definitions.hex_ef.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsReductionActionChosenPlaces
import Definitions.hex_35.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VolRatioProd
import Definitions.hex_85.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsChoiceOfIdem
import Definitions.hex_c6.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VolRatioRows
import Theorems.hex_45.hex_2d.Thm_GlobalTheory_RowIndex_cong_iff
import Theorems.hex_1c.hex_e3.Thm_GlobalTheory_RowIndex_exists_choice_of_idem
import Theorems.hex_78.hex_71.Thm_GlobalTheory_RowIndex_exists_frames
import Theorems.hex_eb.hex_e9.Thm_GlobalTheory_RowIndex_local_iff
import Theorems.hex_85.hex_35.Thm_GlobalTheory_RowIndex_vol_ratio_prod
import Theorems.hex_2b.hex_92.Thm_GlobalTheory_RowLev_PlFrame_ker_r
import Theorems.hex_c8.hex_62.Thm_GlobalTheory_RowLev_exists_red_actsBy
import Theorems.hex_15.hex_8a.Thm_GlobalTheory_RowLev_extId_mul_sup_natCast_conj
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.S GlobalTheory.RowLev GlobalTheory.RowLev.Inhab NumberField IsDedekindDomain Matrix Formalism.UG MeasureTheory
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.RowIndex
variable {I : AutInst}
theorem solution {N f k s : ℕ} (hN : N = s + k + 1 + s) (hn : I.n = N) (g : Fin 2 → ℕ)
    (hg : ∀ i, (g i).Prime) (hne : g 0 ≠ g 1) (hrad : ∀ i, (Ideal.span {((g i : ℕ) : 𝓞 I.E)}).IsRadical)
    (hsp : ∀ i (v : HeightOneSpectrum (𝓞 I.E)), ((g i : ℕ) : 𝓞 I.E) ∈ v.asIdeal → Ideal.absNorm v.asIdeal = g i)
    (hf : 0 < f) (hcard : ∀ i, {v : HeightOneSpectrum (𝓞 I.E) | ((g i : ℕ) : 𝓞 I.E) ∈ v.asIdeal}.ncard = 2 * f)
    (ε : IntAf I.F I.E) (e1 : ε * ε = ε) (e2 : ε * sigI I ε = 0)
    (e3 : ∀ i (v : HeightOneSpectrum (𝓞 I.E)), ((g i : ℕ) : 𝓞 I.E) ∈ v.asIdeal → 1 - ε - sigI I ε ∈ extId I v.asIdeal)
    (b b' : Fin N → I.Lf)
    (hb : ∀ l (v : HeightOneSpectrum (𝓞 I.E)), ((g l : ℕ) : 𝓞 I.E) ∈ v.asIdeal → 1 - ε ∈ extId I v.asIdeal →
      ∀ i j, hI (b' i) (b j) - (if i = j then 1 else 0) ∈ extId I v.asIdeal)
    (h1 : ∀ j : Fin N, j.1 < s → b j = b' j.rev) (h2 : ∀ j : Fin N, j.1 = s + k → b j = - b' j)
    (h3 : ∀ j : Fin N, s ≤ j.1 → j.1 < s + k → ε • b j = b j)
    (μf : Measure I.Gf) [μf.IsHaarMeasure] (K₂ : Set I.Gf)
    (hK : ∀ x, x ∈ K₂ ↔ ∃ hx : x ∈ I.Kset,
      (∀ j : Fin N, j.1 < s + k → ∃ t ∈ Submodule.span (IntAf I.F I.E) (b '' {i | i < j}), ∃ z ∈ I.Lf,
        (latEnd hx (b j) - b j).1 = t.1 + ((g 0 * g 1 : ℕ) : I.E ⊗[I.F] Af I.F) • z) ∧
      ∀ j : Fin N, j.1 = s + k → ∃ t ∈ Submodule.span (IntAf I.F I.E) (b '' {i | i.1 < s}), ∃ z ∈ I.Lf,
        (latEnd hx (b j) - b j).1 = t.1 + ((g 0 * g 1 : ℕ) : I.E ⊗[I.F] Af I.F) • z) :
    (μf I.Kset).toReal / (μf K₂).toReal =
      Formalism.MainNotions.StandardLattice.idxLoc (ZMod (g 0)) N (Formalism.MainNotions.StandardLattice.IsRowLev k s) ^ f *
        Formalism.MainNotions.StandardLattice.idxLoc (ZMod (g 1)) N (Formalism.MainNotions.StandardLattice.IsRowLev k s) ^ f := by
  obtain ⟨w, hC, hw1⟩ := exists_choice_of_idem g hg hne hrad hsp hf hcard ε e1 e2 e3
  have hex : ∀ (q : Fin 2) (v : Fin f), ∃ u, IsConj I (w q v) u := fun q v =>
    (extId_mul_sup_natCast_conj I).2.2.2.1 (w q v)
  choose w' hw' using hex
  have hgw : ∀ q v, ((g q : ℕ) : 𝓞 I.E) ∈ (w q v).asIdeal := fun q v => (hC.2.2.2.1 q v).1
  have hgw' : ∀ q v, ((g q : ℕ) : 𝓞 I.E) ∈ (w' q v).asIdeal := fun q v =>
    (hw' q v (g q) (g q) (by simp)).1 (hgw q v)
  have hfr : ∀ (q : Fin 2) (v : Fin f), ∃ (fr : PlFrame I N (g q) (w q v)) (fr' : PlFrame I N (g q) (w' q v)),
      (∀ j, fr.c (b j) = Pi.single j 1) ∧ (∀ j, fr'.c (b' j) = Pi.single j 1) ∧
      (∀ a, fr'.r a = fr.r (sigI I a)) ∧
      ∀ (x : I.Gf) (hx : x ∈ I.Kset) (M : GL (Fin N) (ZMod (g q))), fr.ActsAs x M →
        ∀ i j, fr.c (latEnd hx (b j)) i = M.1 i j ∧ fr'.c (latEnd hx (b' j)) i = (M⁻¹).1 j i :=
    fun q v => exists_frames hn (hg q) (hsp q _ (hgw q v)) (hsp q _ (hgw' q v)) (hw' q v) b b'
      (hb q _ (hgw q v) (hw1 q v))
  choose fr fr' hfb hfb' hfr' hact using hfr
  have hε : ∀ q v, (fr' q v).r ε = 0 := by
    intro q v
    have h0 : (fr q v).r (1 - ε) = 0 := by
      rw [← RingHom.mem_ker, PlFrame.ker_r]
      exact hw1 q v
    rw [map_sub, map_one, sub_eq_zero] at h0
    rw [hfr' q v, ← one_mul ((fr q v).r (sigI I ε)), h0, ← map_mul, e2, map_zero]
  obtain ⟨ρ, hρ⟩ := exists_red_actsBy I N g (fun _ => Fin f) w fr hn hC
  have hm : 1 ≤ g 0 * g 1 := Nat.mul_pos (hg 0).pos (hg 1).pos
  have loc : ∀ (q : Fin 2) (v : Fin f) (x : I.Gf) (hx : x ∈ I.Kset),
      (((∀ j : Fin N, j.1 < s + k →
        (fr q v).c (latEnd hx (b j) - b j) ∈ Submodule.span (ZMod (g q)) ((fr q v).c '' (b '' {i | i < j})) ∧
        (fr' q v).c (latEnd hx (b j) - b j) ∈ Submodule.span (ZMod (g q)) ((fr' q v).c '' (b '' {i | i < j}))) ∧
      ∀ j : Fin N, j.1 = s + k →
        (fr q v).c (latEnd hx (b j) - b j) ∈ Submodule.span (ZMod (g q)) ((fr q v).c '' (b '' {i | i.1 < s})) ∧
        (fr' q v).c (latEnd hx (b j) - b j) ∈ Submodule.span (ZMod (g q)) ((fr' q v).c '' (b '' {i | i.1 < s}))) ↔
      Formalism.MainNotions.StandardLattice.IsRowLev k s (ρ.toFun x ⟨q, v⟩ : GL (Fin N) (ZMod (g q))).1) := fun q v x hx =>
    local_iff hN (fr q v).c (fr' q v).c b b' (hfb q v) (hfb' q v) h1 h2 ε (hε q v) h3 (latEnd hx)
      (ρ.toFun x ⟨q, v⟩) (hact q v x hx _ (fun y h => hρ x hx q v y h))
  refine vol_ratio_prod (fun _ => Fintype.card_fin f) ρ μf hm (fun _ => Formalism.MainNotions.StandardLattice.IsRowLev k s) K₂ ?_
  intro x
  rw [hK x]
  constructor
  · rintro ⟨hx, hA, hB⟩
    refine ⟨hx, fun q v => (loc q v x hx).1 ⟨fun j hj => ?_, fun j hj => ?_⟩⟩
    · exact (cong_iff hC hw' fr fr' _ _).1 (hA j hj) q v
    · exact (cong_iff hC hw' fr fr' _ _).1 (hB j hj) q v
  · rintro ⟨hx, hP⟩
    refine ⟨hx, fun j hj => ?_, fun j hj => ?_⟩
    · exact (cong_iff hC hw' fr fr' _ _).2 fun q v => ((loc q v x hx).2 (hP q v)).1 j hj
    · exact (cong_iff hC hw' fr fr' _ _).2 fun q v => ((loc q v x hx).2 (hP q v)).2 j hj
