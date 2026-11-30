-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.coefB_ofSum_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:14:46.883175+00:00
-- url     : https://prove2.me/submissions/e3984a4d-7528-42c0-94e4-f7445ce09245

import Definitions.hex_60.hex_19.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_HidaSetting
import Definitions.hex_bc.hex_27.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_TensorV
import Definitions.hex_31.hex_36.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirAlgebra_CasimirKKhwVec
import Definitions.hex_66.hex_e8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirAlgebra_MulMulSubMulMulEqAdd
import Definitions.hex_76.hex_c1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_CasimirGapAtNoncompactWeight
import Definitions.hex_c0.hex_9a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_KUnitB
import Definitions.hex_ae.hex_80.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_CoefAInnerEqZero
import Definitions.hex_c6.hex_2e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_CoefBTensSubKStable
import Theorems.hex_2c.hex_51.Thm_ReciprocityTheory_ChartRestriction_DS_coefB_adm
import Theorems.hex_88.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_coefTr_apply
import Theorems.hex_85.hex_06.Thm_ReciprocityTheory_ChartRestriction_DS_coefTr_casimirK
import Theorems.hex_ec.hex_63.Thm_ReciprocityTheory_ChartRestriction_DS_coefB_isKUnitary
import Theorems.hex_66.hex_e6.Thm_ReciprocityTheory_ChartRestriction_DS_coefB_locFin
import Theorems.hex_dd.hex_5e.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_coefB___casimirK_9818b3c5805b
import Theorems.hex_ab.hex_0b.Thm_ReciprocityTheory_ChartRestriction_DS_casimirK_inner_symm
import Theorems.hex_a7.hex_d5.Thm_ReciprocityTheory_ChartRestriction_DS_closure_E_mem_genSub
import Theorems.hex_c6.hex_31.Thm_ReciprocityTheory_ChartRestriction_DS_coefA_ofSum
import Theorems.hex_35.hex_6a.Thm_ReciprocityTheory_ChartRestriction_DS_finiteDimensional_layer
import Theorems.hex_2b.hex_6a.Thm_ReciprocityTheory_ChartRestriction_DS_isInfUnitary_of_isDerivedOn
import Theorems.hex_1d.hex_c1.Thm_ReciprocityTheory_ChartRestriction_DS_isKUnitary_of_isInfUnitary


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H}
  {E : Fin n → Fin n → Module.End ℂ D}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (dual : Bool) (hσ : IsURepOn (UJset ε) σ) (hD : IsDerivedOn ε σ D E)
    {lam' : Fin n → ℝ} {V V' : Submodule ℂ D} (hgap' : StdGap ε lam')
    (hV' : IsKIrrHW ε E (lowK ε lam') V')
    (hc' : ∀ v ∈ V', casimir E v = (casVal lam' : ℂ) • v) {ι : D →ₗ[ℂ] (Fin n → D)}
    (hι : IsGKEmb dual ε σ E (genSub E V) (genSub E V') ι) :
    ∀ z ∈ genSub E V', ∃ f ∈ tensSub (genSub E V), ∀ y ∈ genSub E V',
      inner ℂ z y = ∑ c, inner ℂ (f c) (ι y c) := by
  intro z hz
  have hE := hD.glRep
  have hU := isInfUnitary_of_isDerivedOn hσ hD
  have hUk := isKUnitary_of_isInfUnitary hU
  set e := WithLp.linearEquiv 2 ℂ (Fin n → D)
  set TY := casimirK ε (fun a b => coefTr (tensF dual E a b))
  have hTY : ∀ x y, inner ℂ (TY x) y = inner ℂ x (TY y) :=
    casimirK_inner_symm (coefB_isKUnitary dual hUk)
  have hTYa : ∀ u, TY (WithLp.toLp 2 u) = WithLp.toLp 2 (casimirK ε (tensF dual E) u) := by
    intro u
    simp only [TY, coefTr_casimirK, coefTr_apply]
  have hTsym : ∀ x y, inner ℂ (casimirK ε E x) y = inner ℂ x (casimirK ε E y) :=
    casimirK_inner_symm hUk
  set ιY : D →ₗ[ℂ] WithLp 2 (Fin n → D) := e.symm.toLinearMap ∘ₗ ι
  have hιT : ∀ y ∈ genSub E V', ιY (casimirK ε E y) = TY (ιY y) := by
    intro y hy
    show WithLp.toLp 2 (ι (casimirK ε E y)) = TY (WithLp.toLp 2 (ι y))
    rw [hTYa, coefB_ι_casimirK dual (fun a b v hv => closure_E_mem_genSub a b hv) hι.2.2.1 hy]
  have hinj : ∀ y ∈ genSub E V', ιY y = 0 → y = 0 := by
    intro y hy h0
    refine hι.2.1 y hy ?_
    have := congrArg WithLp.ofLp h0
    exact this
  have hfin : ∀ θ : ℝ, ∃ Z : Submodule ℂ D, FiniteDimensional ℂ Z ∧
      ∀ y ∈ genSub E V', casimirK ε E y = (θ : ℂ) • y → y ∈ Z := by
    intro θ
    obtain ⟨K, hK⟩ := coefB_adm hE hU hV' hc' hgap' θ
    exact ⟨layer ε E V' K, finiteDimensional_layer hV'.1 K, fun y hy hyθ => hK y hy θ le_rfl hyθ⟩
  obtain ⟨f, hfM, hf⟩ := coefA_ofSum hTsym hTY (coefB_locFin hE hV'.1 hV'.2.1) ιY hιT hinj hfin z hz
  obtain ⟨y₀, hy₀, rfl⟩ := hfM
  refine ⟨ι y₀, hι.1 y₀ hy₀, fun y hy => ?_⟩
  rw [← hf y hy, PiLp.inner_apply]
  rfl
end ReciprocityTheory.ChartRestriction.DS
