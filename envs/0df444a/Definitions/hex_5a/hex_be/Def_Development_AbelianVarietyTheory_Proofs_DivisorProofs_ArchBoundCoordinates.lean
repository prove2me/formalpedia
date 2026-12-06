-- Prove2me | Definitions.hex_5a.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchBoundCoordinates
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchBoundCoordinates
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T00:41:12.904329+00:00
-- url     : https://prove2.me/theorems/5abef974-328e-543f-9fdd-40e61ae21d94
-- title:
--   Arch Bound Coordinates
-- statement:
--   Definitions and structural lemmas for Arch Bound Coordinates, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchBoundCoordinates.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_af.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DHRealAdSmul
import Definitions.hex_f0.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchAt
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_3f.hex_a8.Thm_GlobalTheory_UpqTopology_left_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThetaDecay
open scoped TensorProduct NNReal Matrix
noncomputable section
namespace GlobalTheory.ThetaDecay.Coord
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
def embEquiv (w : InfinitePlace F) :
    letI : Algebra F ℂ := w.embedding.toAlgebra
    EmbOver E w ≃ (E →ₐ[F] ℂ) :=
  letI : Algebra F ℂ := w.embedding.toAlgebra
  { toFun := fun t => { t.1 with commutes' := fun x => RingHom.congr_fun t.2 x }
    invFun := fun s => ⟨s, RingHom.ext s.commutes⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
end GlobalTheory.ThetaDecay.Coord
end


