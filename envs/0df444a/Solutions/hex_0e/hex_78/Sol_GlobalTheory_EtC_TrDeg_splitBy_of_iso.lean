-- Prove2me | solution 1 for GlobalTheory.EtC.TrDeg.splitBy_of_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:53:44.452877+00:00
-- url     : https://prove2.me/submissions/89b883fe-0b40-434c-89e5-ebe3895c6efa

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_06.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Divisors_E5
import Definitions.hex_be.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsUniqueIsTransfer
import Definitions.hex_08.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RedCompatOfFiniteEtale
import Definitions.hex_9a.hex_55.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FreeHomExtOfCovering
import Definitions.hex_12.hex_41.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitByBaseChange
import Definitions.hex_b6.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTraceOfFiniteEtaleDegree

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.TrDeg
open GlobalTheory.EtC.Tr
variable (R : Type) [CommRing R]
namespace GlobalTheory.EtC.TrDeg
theorem _root_.solution {Y X U : Scheme.{0}} (f : Y ⟶ X) (u : U ⟶ X) {d : ℕ}
    (e : ∐ (fun _ : Fin d => U) ≅ pullback f u) (he : e.hom ≫ pullback.snd f u = Limits.Sigma.desc (fun _ => 𝟙 U)) :
    SplitBy f u (fun j => Sigma.ι (fun _ : Fin d => U) j ≫ e.hom ≫ pullback.fst f u) := by
  have h1 : ∀ j, Sigma.ι (fun _ : Fin d => U) j ≫ e.hom ≫ pullback.snd f u = 𝟙 U := fun j => by
    rw [he, Sigma.ι_desc]
  have hs : ∀ j, (Sigma.ι (fun _ : Fin d => U) j ≫ e.hom ≫ pullback.fst f u) ≫ f = u := fun j => by
    rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% (h1 j)]
  refine ⟨hs, ?_⟩
  convert (inferInstance : IsIso e.hom)
  apply Sigma.hom_ext
  intro j
  rw [Sigma.ι_desc]
  apply pullback.hom_ext
  · rw [pullback.lift_fst, Category.assoc]
  · rw [pullback.lift_snd, Category.assoc, h1]
end GlobalTheory.EtC.TrDeg
