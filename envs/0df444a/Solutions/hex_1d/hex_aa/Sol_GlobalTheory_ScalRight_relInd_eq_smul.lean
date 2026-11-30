-- Prove2me | solution 1 for GlobalTheory.ScalRight.relInd_eq_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T14:40:01.833087+00:00
-- url     : https://prove2.me/submissions/64046070-a3c9-485f-9666-7768643391ec

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_6b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetCharacteristicPolynomialRight
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
noncomputable section
open GlobalTheory GlobalTheory.ScalRight
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {α β : Type} [Fintype α] [Fintype β] [LinearOrder β]
  {m : α → Type} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
  {c : α → β → Type} [∀ i j, Fintype (c i j)] [∀ i j, DecidableEq (c i j)]
  {W : Type} [AddCommGroup W] [Module ℂ W]
namespace GlobalTheory.ScalRight
theorem _root_.solution (f : ∀ i, (Σ j, c i j) ≃ m i) (σ : Representation ℂ (∀ i, Levi k (c i)) W)
    (z : Levi k m) (hz : z ∈ relParab k f) (hc : ∀ x, x * z = z * x) (a : ℂ)
    (ha : ((relDeltaHalf k c (relProj k f ⟨z, hz⟩) : ℂˣ) : ℂ) • σ (relProj k f ⟨z, hz⟩) = a • LinearMap.id) :
    relInd f σ z = a • LinearMap.id := by
  refine LinearMap.ext fun F => Subtype.ext (Subtype.ext (funext fun x => ?_))
  show F.1.1 (x * z) = a • F.1.1 x
  rw [hc x]
  have h1 := F.1.2 ⟨z, hz⟩ x
  refine h1.trans ?_
  exact LinearMap.congr_fun ha (F.1.1 x)
end GlobalTheory.ScalRight
