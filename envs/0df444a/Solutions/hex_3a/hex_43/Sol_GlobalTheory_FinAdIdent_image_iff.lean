-- Prove2me | solution 1 for GlobalTheory.FinAdIdent.image_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T19:06:39.077076+00:00
-- url     : https://prove2.me/submissions/6e9f5637-2d15-48a3-9799-e06d8a2d8541

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Definitions.hex_e3.hex_f1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitB
import Definitions.hex_a4.hex_79.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_IsometryCarriesCharacter
import Definitions.hex_d7.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralChangeBaseFrameOrthonormal
import Definitions.hex_6c.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteAdelicUnitaryGroupIso
import Definitions.hex_7d.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCompatFiniteIsometry
import Definitions.hex_cf.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricLevelLiftsExist
import Definitions.hex_dc.hex_12.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SquarePairGluing_ExistsDenLe
import Definitions.hex_d1.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUnitaryPart
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.IndefR.Lev Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV GlobalTheory.IndefiniteRowSideFullHecke.IsometryCarriesCharacter
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinAdIdent
variable {D : D7}
namespace GlobalTheory.FinAdIdent
theorem _root_.solution {A : Type} [CommRing A] {m n : ℕ} {j : Matrix (Fin m) (Fin n) A} {j' : Matrix (Fin n) (Fin m) A}
    (h1 : j * j' = 1) (h2 : j' * j = 1) (H : Set (Fin n → A)) (H' : Set (Fin m → A)) :
    j.mulVec '' H = H' ↔ (∀ x ∈ H, j.mulVec x ∈ H') ∧ ∀ x ∈ H', j'.mulVec x ∈ H := by
  constructor
  · rintro rfl
    refine ⟨fun x hx => ⟨x, hx, rfl⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rwa [Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]
  · rintro ⟨hf, hb⟩
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hf x hx
    · intro hy
      exact ⟨j'.mulVec y, hb y hy, by rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]⟩
end GlobalTheory.FinAdIdent
