-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.GReal.gram_preimage_box
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:13:35.458588+00:00
-- url     : https://prove2.me/submissions/8a227a42-172c-4cd9-a637-5b28ae1ae64b

import Definitions.hex_da.hex_fb.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RealGaussianTraces_TraceReOfHerm
import Definitions.hex_ba.hex_a4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RealGaussianTraces_GramPreimageBox
import Theorems.hex_dd.hex_6d.Thm_PositivityTheory_SiegelWeilFormula_GReal_gl_conj_cancel
import Theorems.hex_c8.hex_e8.Thm_PositivityTheory_SiegelWeilFormula_GReal_gram_mem
import Theorems.hex_21.hex_63.Thm_PositivityTheory_SiegelWeilFormula_GReal_herm_ygAll
import Theorems.hex_1b.hex_b5.Thm_PositivityTheory_SiegelWeilFormula_GReal_hinv_herm
import Theorems.hex_d1.hex_65.Thm_PositivityTheory_SiegelWeilFormula_GReal_map_gramR_crd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.GReal
open HeckeCharacterZeroLocus.SiegelWeilU NumberField MeasureTheory PositivityTheory.PfSWUS.Loc PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula.Gen
open scoped TensorProduct Matrix NNReal
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem solution (σ : E →ₐ[F] E) (hCM : IsCMExt F E σ) (ψ : AddChar (AF F) ℂ) {ι : Type} [Fintype ι]
    (θ : ι → (Ainf F ⊗[F] E →+* ℂ)) (l : ι → ℝ) (hP : IsPlaces σ ψ θ l) {M n : ℕ} (J : Matrix (Fin M) (Fin M) E)
    (hJ : IsHermND σ J) (ε : ι → Fin M → Bool) (fr : ι → GL (Fin M) ℂ) (hfr : IsFrames J θ ε fr)
    (g : ι → GL (Fin n) ℂ) (K : ι → Set (WR.E n)) :
    gramR (Ainf F) σ J ⁻¹' (Subtype.val '' (ygAll σ θ g ⁻¹' Set.univ.pi K)) =
      crdAll θ fr g ⁻¹' Set.univ.pi (fun i => gramX (ε i) ⁻¹' (herm '' K i)) := by
  ext Y
  simp only [Set.mem_preimage, Set.mem_image, Set.mem_univ_pi]
  constructor
  · rintro ⟨s, hs, hsY⟩ i
    refine ⟨ygAll σ θ g s i, hs i, ?_⟩
    rw [herm_ygAll σ ψ θ l hP g s i, hsY, map_gramR_crd σ ψ θ l hP J ε fr hfr g Y i, gl_conj_cancel]
  · intro h
    refine ⟨⟨gramR (Ainf F) σ J Y, gram_mem σ ψ θ l hP J ε fr hfr g Y⟩, fun i => ?_, rfl⟩
    obtain ⟨k, hk, hkQ⟩ := h i
    have : ygAll σ θ g ⟨gramR (Ainf F) σ J Y, gram_mem σ ψ θ l hP J ε fr hfr g Y⟩ i = k := by
      rw [← hinv_herm k, hkQ]
      show hinv _ = _
      congr 1
      show ((g i).1)ᴴ * (gramR (Ainf F) σ J Y).map (θ i) * (g i).1 = _
      rw [map_gramR_crd σ ψ θ l hP J ε fr hfr g Y i, gl_conj_cancel]
    rw [this]
    exact hk
