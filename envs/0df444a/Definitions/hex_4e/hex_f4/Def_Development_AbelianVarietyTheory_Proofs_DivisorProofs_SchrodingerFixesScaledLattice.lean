-- Prove2me | Definitions.hex_4e.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerFixesScaledLattice
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerFixesScaledLattice
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T00:39:11.129845+00:00
-- url     : https://prove2.me/theorems/4ef46967-15bd-51bc-8d81-6f67bf106e29
-- title:
--   Schrodinger Fixes Scaled Lattice
-- statement:
--   Definitions and structural lemmas for Schrodinger Fixes Scaled Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchrodingerFixesScaledLattice.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ec.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzFinitePureTensors
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_8f.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTransformRationalTranslateQuasiInvariant
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
import Definitions.hex_0a.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneHermitianIdealCoprime
import Theorems.hex_c3.hex_de.Thm_GlobalTheory_RatRow_phase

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
noncomputable section
namespace GlobalTheory.SmallHeisFix
variable {F : Type} [Field F] [NumberField F]
variable {κ : Type} [Fintype κ]
def wFin (y z : κ → Af F) (a : Af F) : (κ → AF F) × (κ → AF F) :=
  (fun i => pairA F 0 (a * y i), fun i => pairA F 0 (a * z i))
def phase (y z : κ → Af F) (p : Af F × (κ → Af F)) : Af F :=
  p.2 ⬝ᵥ (fun i => p.1 * z i) +
    GlobalTheory.HeisSchA.p2 (⅟(2 : AF F)) * ((fun i => p.1 * y i) ⬝ᵥ (fun i => p.1 * z i))
end GlobalTheory.SmallHeisFix


