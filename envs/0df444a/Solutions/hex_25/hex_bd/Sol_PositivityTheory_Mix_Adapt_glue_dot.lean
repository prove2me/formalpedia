-- Prove2me | solution 1 for PositivityTheory.Mix.Adapt.glue_dot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T22:46:36.192659+00:00
-- url     : https://prove2.me/submissions/5828f053-3f97-4a46-afba-59846c0119fd

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_1f.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianTensorSkewHermitianLatticeOpenCompact
import Definitions.hex_60.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAddCharSymplecticLocalLatticeEqOne
import Definitions.hex_8d.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallySelfDualLatticeIndicatorIsVacuum
import Definitions.hex_e2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AddCharHalfTraceTensorLatticeHeisenbergCocycle
import Definitions.hex_66.hex_20.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_AdaptC
import Theorems.hex_9a.hex_55.Thm_GlobalTheory_KuennethOne_glue
import Theorems.hex_c8.hex_7c.Thm_GlobalTheory_SmoothForms_RealPts_glue
import Theorems.hex_4a.hex_f3.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_glue


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open PositivityTheory PositivityTheory.Mix PositivityTheory.Mix.Adapt
variable {κ κ₀ κ₁ : Type} (ε : κ ≃ κ₀ ⊕ κ₁)
namespace PositivityTheory.Mix.Adapt
theorem _root_.solution {R : Type} [CommRing R] [Fintype κ] [Fintype κ₀] [Fintype κ₁] (a a' : κ₀ → R) (b b' : κ₁ → R) :
    glue ε a b ⬝ᵥ glue ε a' b' = a ⬝ᵥ a' + b ⬝ᵥ b' := by
  rw [← sumElim_dotProduct_sumElim]
  exact Equiv.sum_comp ε fun k => Sum.elim a b k * Sum.elim a' b' k
end PositivityTheory.Mix.Adapt
