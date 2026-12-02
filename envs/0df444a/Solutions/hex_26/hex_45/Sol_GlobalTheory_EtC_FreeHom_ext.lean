-- Prove2me | solution 1 for GlobalTheory.EtC.FreeHom.ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T14:48:10.091064+00:00
-- url     : https://prove2.me/submissions/5c764154-1141-4754-80b0-c48ef434cbc6

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_67.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeEtaleModuleSheafHomEquivNaturalSections
import Theorems.hex_b3.hex_fe.Thm_GlobalTheory_EtC_FreeHom_val_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.FreeHom
variable {R : Type} [CommRing R]
namespace GlobalTheory.EtC.FreeHom
theorem _root_.solution {P : PSh} {G : Shv R} (s s' : (free R).obj P ⟶ G) (h : ∀ U x, val s U x = val s' U x) : s = s' := by
  apply Sheaf.hom_ext
  apply sheafify_hom_ext _ _ _ G.property
  apply NatTrans.ext
  funext U
  apply ModuleCat.free_hom_ext
  rintro ⟨x⟩
  have hx := h U.unop x
  rw [val_eq, val_eq] at hx
  exact hx
end GlobalTheory.EtC.FreeHom
