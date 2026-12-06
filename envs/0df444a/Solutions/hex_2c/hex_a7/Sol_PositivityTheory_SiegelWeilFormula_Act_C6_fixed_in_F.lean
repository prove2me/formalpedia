-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Act.C6.fixed_in_F
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:18:51.552787+00:00
-- url     : https://prove2.me/submissions/40411312-0ccd-4d4f-9688-d41018cc9d7c

import Definitions.hex_02.hex_b5.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_PartialDerivativeAlgebra
import Definitions.hex_8a.hex_6a.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_ShiftCoordinatesColumn
import Definitions.hex_e6.hex_fb.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_UnipotentBlockCornerEmbedded
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical ComplexOrder
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open GlobalTheory.Doubling (absE)
open PositivityTheory.SiegelWeilFormula.Act.C4 PositivityTheory.SiegelWeilFormula.Act.C4.Bq PositivityTheory.SiegelWeilFormula.Act.C5
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Act PositivityTheory.SiegelWeilFormula.Act.C6
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {d : SD σ} {L : LD d}
variable {nb : nA σ d.Y d.b → d.G} {uM : (Fin L.n → AE F E) → d.G} {nb' : nA σ L.Y L.b → G2 σ L.Y} {w₁ : d.G}
  {cM : (Fin L.n → AE F E) × AF F → d.G} {δ : E}
namespace PositivityTheory.SiegelWeilFormula.Act.C6
theorem _root_.solution (hcm : IsCMExt F E σ) (z : E) (hz : σ z = z) : ∃ f : F, algebraMap F E f = z := by
  obtain ⟨_, htc, hdeg, hconj⟩ := hcm
  classical
  have hz' : z ∈ AlgHom.equalizer σ (AlgHom.id F E) := (AlgHom.mem_equalizer _ _ _).2 hz
  have hS : AlgHom.equalizer σ (AlgHom.id F E) = ⊥ := by
    have hp : (Module.finrank F E).Prime := by
      rw [hdeg]
      exact Nat.prime_two
    have := Subalgebra.isSimpleOrder_of_finrank_prime F E hp
    rcases eq_bot_or_eq_top (AlgHom.equalizer σ (AlgHom.id F E)) with h | h
    · exact h
    · exfalso
      have hid : ∀ x, σ x = x := fun x => by
        have hx : x ∈ AlgHom.equalizer σ (AlgHom.id F E) := h ▸ Algebra.mem_top
        exact (AlgHom.mem_equalizer _ _ _).1 hx
      obtain ⟨w⟩ : Nonempty (NumberField.InfinitePlace E) := inferInstance
      have hreal : NumberField.ComplexEmbedding.IsReal w.embedding := by
        rw [NumberField.ComplexEmbedding.isReal_iff]
        ext x
        rw [NumberField.ComplexEmbedding.conjugate_coe_eq]
        have hx := hconj w.embedding x
        rw [hid x] at hx
        exact hx.symm
      exact (NumberField.InfinitePlace.not_isReal_iff_isComplex.2 (htc.isComplex w))
        (NumberField.InfinitePlace.isReal_iff.2 hreal)
  rw [hS] at hz'
  exact Algebra.mem_bot.1 hz'
end PositivityTheory.SiegelWeilFormula.Act.C6
