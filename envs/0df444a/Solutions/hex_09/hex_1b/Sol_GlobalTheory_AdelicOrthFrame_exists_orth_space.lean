-- Prove2me | solution 1 for GlobalTheory.AdelicOrthFrame.exists_orth_space
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T02:10:35.652643+00:00
-- url     : https://prove2.me/submissions/26562c1f-b953-49b3-9d24-c4e4392fd430

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_33.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_CutTuples2
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_b8.hex_15.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIdemOfAlgebraMap
import Definitions.hex_d7.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralChangeBaseFrameOrthonormal
import Theorems.hex_70.hex_58.Thm_GlobalTheory_AdelicOrthFrame_exists_orth
import Theorems.hex_14.hex_b4.Thm_GlobalTheory_AdelicOrthFrame_isLattice_of_commensurable
import Theorems.hex_a5.hex_4c.Thm_GlobalTheory_AdelicOrthFrame_selfDual_iff
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.AdelicOrthFrame
open GlobalTheory.SelfDualGenus ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
attribute [local instance] IsCMField.starRing
local notation "𝔽" => maximalRealSubfield E
local notation "𝔸" => E ⊗[maximalRealSubfield E] Formalism.L2.Herm.Af (maximalRealSubfield E)
local notation "𝕆" => Formalism.L2.Herm.intAf (maximalRealSubfield E) E
variable {n : ℕ}
namespace GlobalTheory.AdelicOrthFrame
theorem _root_.solution (hc : CMData 𝔽 E) (V : HSpace E) {β : GL (Fin V.rank) 𝔸}
    {Λ : Submodule (𝓞 E) (Fin V.rank → E)} {N : ℕ} (hβ : Formalism.L2.DIV.IsFrame β Λ)
    (h : Formalism.L2.Herm.dualL hc V Λ = Λ) (hN : 0 < N)
    (h1 : ∀ x : Fin V.rank → E, ∑ i, x i • V.frame i ∈ V.L0 → (N : E) • x ∈ Λ)
    (h2 : ∀ x ∈ Λ, ∑ i, ((N : E) • x) i • V.frame i ∈ V.L0) :
    ∃ u : GL (Fin V.rank) 𝕆, Formalism.UG.cT (Formalism.UG.sigR hc.sig (Formalism.L2.Herm.Af 𝔽))
      (β * Formalism.L2.DIV.intGL 𝔽 E V.rank u).val * V.gram.map (Formalism.UG.inclE (F := 𝔽) (Formalism.L2.Herm.Af 𝔽)) *
      (β * Formalism.L2.DIV.intGL 𝔽 E V.rank u).val = 1 :=
  exists_orth hc (fun a b => V.herm.eq (V.frame a) (V.frame b)) (GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups.gram_det_isUnit V).ne_zero
    (isLattice_of_commensurable V hN h1 h2) (selfDual_iff hc V h) hβ
end GlobalTheory.AdelicOrthFrame
