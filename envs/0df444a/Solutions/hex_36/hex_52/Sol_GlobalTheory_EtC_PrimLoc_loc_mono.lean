-- Prove2me | solution 1 for GlobalTheory.EtC.PrimLoc.loc_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:31:37.571041+00:00
-- url     : https://prove2.me/submissions/54b77e0e-b1dc-4c22-bd9d-e4042754fa7f

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_34.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocallyIffAffineEtalePointCover
import Definitions.hex_bf.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveRootPowUnitSubProdProperties
import Definitions.hex_60.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleAdjoinRootXPowSubC
import Definitions.hex_f9.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPrimitiveRootAndRootsOfUnity

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.PrimLoc
open Polynomial
namespace GlobalTheory.EtC.PrimLoc
theorem _root_.solution {U : Scheme.{0}} {P Q : ∀ V : Scheme.{0}, (V ⟶ U) → Prop}
    (h : ∀ V g, P V g → Q V g) (hP : Loc U P) : Loc U Q := by
  obtain ⟨S, hS, h1⟩ := hP
  exact ⟨S, hS, fun V g hg => h V g (h1 V g hg)⟩
end GlobalTheory.EtC.PrimLoc
