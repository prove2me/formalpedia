-- Prove2me | Definitions.hex_9b.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerThetaLatticeTranslation
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerThetaLatticeTranslation
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-05T23:00:36.873066+00:00
-- url     : https://prove2.me/theorems/9b2bf33e-06dc-509d-858f-b02eeabc281e
-- title:
--   Schrodinger Theta Lattice Translation
-- statement:
--   Definitions and structural lemmas for Schrodinger Theta Lattice Translation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchrodingerThetaLatticeTranslation.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_70.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AveragedIntegralFunctional
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_8b.hex_1f.Thm_Formalism_MainNotions_PrimeDegreeVariant_FamilyFreeObjectInputs_toA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open scoped Classical
noncomputable section
namespace GlobalTheory.LagrInv
variable {F : Type} [Field F] [NumberField F]
def toA {κ : Type} (w : (κ → F) × (κ → F)) : (κ → AF F) × (κ → AF F) :=
  ((fun k => algebraMap F (AF F) (w.1 k)), (fun k => algebraMap F (AF F) (w.2 k)))
end GlobalTheory.LagrInv


