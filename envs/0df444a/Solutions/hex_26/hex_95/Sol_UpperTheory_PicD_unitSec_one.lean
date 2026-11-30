-- Prove2me | solution 1 for UpperTheory.PicD.unitSec_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T22:40:08.245109+00:00
-- url     : https://prove2.me/submissions/b0b488a9-f3a1-41aa-988b-76a4a96cc2de

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRulesStatement
import Definitions.hex_aa.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocallyIffAffineEtalePointCoverStatement
import Definitions.hex_e0.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsExtAndGlueStatement
import Definitions.hex_21.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleToSheafifyLocallyBijectiveAndLiftStatement
import Definitions.hex_89.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafSectionsExactStatement
import Definitions.hex_15.hex_72.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_PicUnit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC TensorProduct
open UpperTheory UpperTheory.PicD
namespace UpperTheory.PicD
theorem _root_.solution {U : Scheme.{0}} : unitSec (1 : (Γ(U, ⊤))ˣ) = 0 := by
  unfold unitSec ofRings.sec
  exact map_zero (ModuleCat.Hom.hom ((toSheafify Scheme.etaleTopology (Scheme.Γ ⋙ unitsF)).app (op U)))
end UpperTheory.PicD
