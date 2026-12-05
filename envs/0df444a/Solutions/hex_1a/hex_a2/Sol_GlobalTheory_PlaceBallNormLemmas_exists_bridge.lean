-- Prove2me | solution 1 for GlobalTheory.PlaceBallNormLemmas.exists_bridge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T23:43:45.687415+00:00
-- url     : https://prove2.me/submissions/2a6111c6-7e54-4f1b-a3fc-78aefb307f19

import Definitions.hex_65.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwoClassFrameHasLevelSetting
import Definitions.hex_74.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BlockPairCycPow
import Definitions.hex_fc.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DenseRangeOfIsAlgClosed
import Theorems.hex_b4.hex_0e.Thm_GlobalTheory_PlaceBallNormLemmas_mem_place
import Theorems.hex_b9.hex_99.Thm_GlobalTheory_PlaceBallNormLemmas_compl_fin
import Theorems.hex_f4.hex_d3.Thm_GlobalTheory_PlaceBallNormLemmas_compl_dense
import Theorems.hex_24.hex_cf.Thm_GlobalTheory_PlaceBallNormLemmas_exists_equiv
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_55.hex_1b.Thm_Formalism_LogVandermondeBounds_product_first_zeroth_parts_exists_equiv
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial
open GlobalTheory GlobalTheory.PlaceBallNormLemmas
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.PlaceBallNormLemmas
theorem _root_.solution {E : Type} (Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] {l : ℕ}
    [Fact (Nat.Prime l)] (τ : E →+* Formalism.ConjugateSelfDual.Qbar l) :
    ∃ (w : HeightOneSpectrum (𝓞 E)) (A : ValuationSubring Ω) (_ : Formalism.ConjugateSelfDual.IsPlaceOver A w) (LL : Formalism.BasicNotions.Loc.FinExt l)
      (Bw : Formalism.BasicNotions.LocBridge l E Ω (ReciprocityTheory.Gal.Dec A) ↥(Formalism.BasicNotions.Loc.OL LL)),
      GlobalTheory.Pst.Induces Bw ∧ GlobalTheory.Pst.IsInduced Bw τ (AlgHom.id ℚ_[l] ↥Bw.Kw.1) := by
  obtain ⟨j, hj⟩ : ∃ j : Ω →+* PadicAlgCl l, j.comp (algebraMap E Ω) = τ := by
    letI : Algebra E (PadicAlgCl l) := τ.toAlgebra
    haveI : Algebra.IsAlgebraic E Ω := IsAlgClosure.isAlgebraic
    let j : Ω →ₐ[E] PadicAlgCl l := IsAlgClosed.lift
    exact ⟨j, RingHom.ext fun x => j.commutes x⟩
  subst hj
  obtain ⟨e, h1, h2, h3⟩ := exists_equiv (E := E) j
  haveI := compl_fin (j.comp (algebraMap E Ω))
  let LL : Formalism.BasicNotions.Loc.FinExt l :=
    ⟨IntermediateField.normalClosure ℚ_[l] (compl (j.comp (algebraMap E Ω))) (PadicAlgCl l), inferInstance⟩
  refine ⟨place (j.comp (algebraMap E Ω)), ring j, fun x => ?_, LL,
    { Kw := ⟨compl (j.comp (algebraMap E Ω)), inferInstance⟩
      j := j
      j_E := fun x => IntermediateField.subset_adjoin _ _ ⟨x, rfl⟩
      j_dense := compl_dense _
      e := e.symm
      e_cont := h2
      e_symm_cont := h1
      e_comm := fun g x => (h3 (e.symm g) x).trans (congrArg (fun u : ↥(ReciprocityTheory.Gal.Dec (F := E) (ring j)) => j (u.1 x)) (e.apply_symm_apply g))
      LL := LL
      LL_split := fun t x => t.fieldRange_le_normalClosure ⟨x, rfl⟩
      eO := RingEquiv.refl _
      eO_alg := fun _ => rfl
      eO_cont := continuous_id
      eO_symm_cont := continuous_id }, fun x => mem_ring j x, fun _ => rfl⟩
  rw [valuation_ring_lt, mem_place]
  exact Iff.rfl
end GlobalTheory.PlaceBallNormLemmas
