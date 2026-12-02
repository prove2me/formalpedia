-- Prove2me | solution 1 for HansenPedersen.cfcR_diagMapCLM_union
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:56:58.784161+00:00
-- url     : https://prove2.me/submissions/7d5f3f91-7509-41ea-b52a-ea184f090225

import Definitions.hex_ce.hex_a2.Def_Quantum_TraceInequality_BasicTheorems
import Definitions.hex_94.hex_4f.Def_Quantum_TraceInequality_Basic
import Definitions.hex_42.hex_c1.Def_Quantum_TraceInequality_Core
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Pi
import Definitions.hex_13.hex_9d.Def_Quantum_TraceInequality_UnitaryBlockMatrix

set_option autoImplicit true
open HansenPedersen
universe u
open CFC MeasureTheory
open scoped Topology
open Filter
variable {ℋ : Type u}
variable [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
variable [ContinuousFunctionalCalculus ℝ (L ℋ) IsSelfAdjoint] [Nontrivial (L ℋ)]
open Internal
omit [Nontrivial (L ℋ)]
namespace HansenPedersen
theorem _root_.solution {f : ℝ → ℝ} {a b : L ℋ}
    (hf : ContinuousOn f (spectrum ℝ a ∪ spectrum ℝ b))
    (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b) :
    cfc (R := ℝ) f (HansenPedersen.Internal.diagMapCLM a b) =
      HansenPedersen.Internal.diagMapCLM (cfc (R := ℝ) f a) (cfc (R := ℝ) f b) := by
  letI : ContinuousFunctionalCalculus ℂ (L ℋ × L ℋ) IsStarNormal :=
    IsStarNormal.instContinuousFunctionalCalculus
  letI : ContinuousFunctionalCalculus ℝ (L ℋ × L ℋ) IsSelfAdjoint :=
    IsSelfAdjoint.instContinuousFunctionalCalculus
  have hab : IsSelfAdjoint (a, b) := by
    change star (a, b) = (a, b)
    ext <;> simp [ha.star_eq, hb.star_eq]
  have hfab : ContinuousOn f (spectrum ℝ (a, b)) := by
    rwa [Prod.spectrum_eq]
  let Φ : (L ℋ × L ℋ) →⋆ₐ[ℂ]
      ((WithLp 2 (ℋ × ℋ)) →L[ℂ] (WithLp 2 (ℋ × ℋ))) :=
    HansenPedersen.Internal.diagStarAlgHom (K := ℋ) (L' := ℋ)
  have hmap := StarAlgHomClass.map_cfc (R := ℝ) (S := ℂ) Φ f (a, b)
    (hf := hfab)
    (hφ := by
      let e : WithLp 2 (ℋ × ℋ) ≃L[ℂ] ℋ × ℋ :=
        WithLp.prodContinuousLinearEquiv 2 ℂ ℋ ℋ
      let eCLM : WithLp 2 (ℋ × ℋ) →L[ℂ] ℋ × ℋ := e.toContinuousLinearMap
      let es : ℋ × ℋ →L[ℂ] WithLp 2 (ℋ × ℋ) := e.symm
      have hprod : Continuous fun ab : L ℋ × L ℋ => ab.1.prodMap ab.2 := by
        simpa using (Continuous.prod_mapL (𝕜 := ℂ) continuous_fst continuous_snd)
      have hinner : Continuous fun ab : L ℋ × L ℋ => (ab.1.prodMap ab.2).comp eCLM := by
        simpa [eCLM] using hprod.clm_comp continuous_const
      have houter :
          Continuous fun ab : L ℋ × L ℋ =>
            es.comp ((ab.1.prodMap ab.2).comp eCLM) := by
        simpa [es] using continuous_const.clm_comp hinner
      simpa [Φ, HansenPedersen.Internal.diagStarAlgHom, HansenPedersen.Internal.diagMapCLM, eCLM, es, e]
        using houter)
    (ha := hab)
  have hprod : cfc (R := ℝ) f (a, b) = (cfc (R := ℝ) f a, cfc (R := ℝ) f b) := by
    simpa using cfc_map_prod (R := ℝ) (S := ℝ) (A := L ℋ) (B := L ℋ)
      f a b (hf := hf) (hab := hab) (ha := ha) (hb := hb)
  simpa [Φ, HansenPedersen.Internal.diagStarAlgHom, cfcR] using hmap.symm.trans (congrArg Φ hprod)
end HansenPedersen
