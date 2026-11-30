-- Prove2me | solution 1 for GlobalTheory.ClassScalarCompare.conjMod_idlE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:36:22.282311+00:00
-- url     : https://prove2.me/submissions/082f7284-fb09-4b5b-b314-4ad529812c31

import Mathlib
import Definitions.hex_3e.hex_34.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClass
import Definitions.hex_fa.hex_b1.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_DeterminantCharacterIdentity
import Definitions.hex_92.hex_21.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIndexIdeal
import Definitions.hex_eb.hex_88.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HarmAMemSpanShort
import Definitions.hex_a1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_NotIsOfFinOrderUnitQuot
import Theorems.hex_86.hex_57.Thm_GlobalTheory_ClassScalarCompare_mem_conjMod
import Theorems.hex_67.hex_bf.Thm_GlobalTheory_ClassScalarCompare_bar_bar
import Theorems.hex_73.hex_ed.Thm_GlobalTheory_ClassScalarCompare_mem_conjId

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
open GlobalTheory GlobalTheory.ClassScalarCompare
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor NumberField IsDedekindDomain GlobalTheory.IndefiniteRowSideFullHecke.AdelicNormWeight GlobalTheory.IndefiniteRowSideFullHecke.DeterminantCharacterIdentity MvPolynomial
open scoped nonZeroDivisors Classical TensorProduct
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {n : ℕ}
namespace GlobalTheory.ClassScalarCompare
theorem _root_.solution (H : Host E) (I : Ideal (𝓞 E)) : conjMod (idlE I) = idlE (conjId H I) := by
  ext x
  rw [mem_conjMod]
  constructor
  · rintro ⟨o, ho, h⟩
    refine ⟨H.bar o, (mem_conjId I _).2 (by rwa [bar_bar]), ?_⟩
    have h' : (o : E) = IsCMField.complexConj E x := h
    show ((H.bar o : 𝓞 E) : E) = x
    rw [H.bar_eq, h', IsCMField.complexConj_apply_apply]
  · rintro ⟨o, ho, rfl⟩
    exact ⟨H.bar o, (mem_conjId I _).1 ho, H.bar_eq o⟩
end GlobalTheory.ClassScalarCompare
