-- Prove2me | solution 1 for GlobalTheory.ScalLeft.relInd_scalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:16:23.888527+00:00
-- url     : https://prove2.me/submissions/31366281-11be-4a4e-ba0f-9ea901348ac5

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_f3.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetCharacteristicPolynomialLeft
import Theorems.hex_70.hex_48.Thm_GlobalTheory_ScalLeft_relProj_scalar
import Theorems.hex_45.hex_22.Thm_GlobalTheory_ScalLeft_scalar_comm
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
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
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ScalLeft
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {α β : Type} [Fintype α] [Fintype β] [LinearOrder β]
  {m : α → Type} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
  {c : α → β → Type} [∀ i j, Fintype (c i j)] [∀ i j, DecidableEq (c i j)]
  {W : Type} [AddCommGroup W] [Module ℂ W]
namespace GlobalTheory.ScalLeft
theorem _root_.solution (f : ∀ i, (Σ j, c i j) ≃ m i) (ρ : Representation ℂ (∀ i, Levi k (c i)) W)
    (t : α → kˣ) (d : ℂ)
    (hd : ∀ w, ρ (fun i j => GeneralLinearGroup.scalar (c i j) (t i)) w = d • w)
    (F : smoothPart (ind (relParab k f) ((twist ρ (relDeltaHalf k c)).comp (relProj k f)))) :
    relInd f ρ (fun i => GeneralLinearGroup.scalar (m i) (t i)) F =
      ((relDeltaHalf k c (fun i j => GeneralLinearGroup.scalar (c i j) (t i)) : ℂ) * d) • F := by
  refine Subtype.ext (Subtype.ext (funext fun y => ?_))
  change F.1.1 (y * _) = _
  rw [scalar_comm]
  refine (F.1.2 ⟨_, scalar_mem_relParab f t⟩ y).trans ?_
  change (twist ρ (relDeltaHalf k c)) (relProj k f ⟨_, scalar_mem_relParab f t⟩) (F.1.1 y) = _
  rw [relProj_scalar, twist_apply, hd, smul_smul]
  rfl
end GlobalTheory.ScalLeft
