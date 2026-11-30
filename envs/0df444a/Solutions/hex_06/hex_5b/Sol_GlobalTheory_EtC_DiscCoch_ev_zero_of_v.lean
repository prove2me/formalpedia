-- Prove2me | solution 1 for GlobalTheory.EtC.DiscCoch.ev_zero_of_v
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:58:55.166588+00:00
-- url     : https://prove2.me/submissions/c51f6dc7-9a9f-48d7-8b38-7860794394b6

import Mathlib
import Definitions.hex_aa.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveBundleFormulaOfUnitOnEtalePoints
import Definitions.hex_01.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrivV
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_2f.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CotDComp
import Definitions.hex_d8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroChains
import Definitions.hex_3d.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiscreteSpaceCocycleVanishingPosStatement
import Definitions.hex_6b.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjBundleCochainPresheafIsSheafStatement
import Definitions.hex_ac.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniqueCochainOnDiscProduct
import Definitions.hex_b2.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscreteProjBundleModelCohomologyEquivProdFibre
import Theorems.hex_a8.hex_8d.Thm_GlobalTheory_EtC_CupSpec_ev_def


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC GlobalTheory.EtC.CupSpec
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.DiscCoch
variable {R : Type} [CommRing R] {q N : ℕ} {I : Cx R} {F : PSh}
namespace GlobalTheory.EtC.DiscCoch
theorem _root_.solution {E : Spc} {L : Cx R} {n : ℤ} (β : Cochain ((chains R).obj E) L n) (p : ℕ) (s : ℤ)
    (h : -(p : ℤ) + n = s) (hβ : β.v (-(p : ℤ)) s h = 0) (U : Scheme.{0}) (x : Sx E p U) : ev β p s h U x = 0 := by
  rw [ev_def, hβ, comp_zero]
  rfl
end GlobalTheory.EtC.DiscCoch
