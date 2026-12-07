-- Prove2me | Definitions.hex_94.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenStabOfDefinite
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenStabOfDefinite
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T01:30:34.666751+00:00
-- url     : https://prove2.me/theorems/94ddc873-ca34-5c46-91e8-ce04247f4025
-- title:
--   Is Open Stab Of Definite
-- statement:
--   Definitions and structural lemmas for Is Open Stab Of Definite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsOpenStabOfDefinite.lean

import Mathlib
import Definitions.hex_a0.hex_6b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsRationalDblCoord_fc0d7e7d8715338f
import Definitions.hex_92.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTopologicalRingAdeleE
import Definitions.hex_ac.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteCompactArchimedeanMaximal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.Eis GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cont
namespace GlobalTheory.DefiniteStab
open Matrix
end GlobalTheory.DefiniteStab
namespace GlobalTheory.DefiniteStab
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end GlobalTheory.DefiniteStab
namespace GlobalTheory.DefiniteStab
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable (F) in

def intFin : Set (AF F) := {a | ∀ v, evFin F v a ∈ v.adicCompletionIntegers F}
variable (F E) in

noncomputable def basA : Module.Basis (Fin (Module.finrank F E)) (AF F) (AE F E) :=
  Algebra.TensorProduct.basis (AF F) (Module.finBasis F E)
end GlobalTheory.DefiniteStab
namespace GlobalTheory.DefiniteStab
end GlobalTheory.DefiniteStab


