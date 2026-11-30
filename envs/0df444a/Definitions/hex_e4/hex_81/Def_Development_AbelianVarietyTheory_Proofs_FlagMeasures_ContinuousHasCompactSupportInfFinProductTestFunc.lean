-- Prove2me | Definitions.hex_e4.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ContinuousHasCompactSupportInfFinProductTestFunc
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ContinuousHasCompactSupportInfFinProductTestFunc
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T23:30:36.363913+00:00
-- url     : https://prove2.me/theorems/e481a653-92e6-53a6-b96b-821705bba371
-- title:
--   Continuous Has Compact Support Inf Fin Product Test Func
-- statement:
--   Definitions and structural lemmas for Continuous Has Compact Support Inf Fin Product Test Func, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ContinuousHasCompactSupportInfFinProductTestFunc.lean

import Mathlib
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_0f.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurableEmbeddingAdelicTupleLocalComponents
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct ENNReal
namespace GlobalTheory.ProdCont
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {d : ℕ} (b : Module.Basis (Fin d) F E) {M n : ℕ}
noncomputable def glueTup (Y : (Fin n → Fin M → Ainf F ⊗[F] E) × (Fin n → Fin M → Af F ⊗[F] E)) :
    Fin n → Fin M → AF F ⊗[F] E :=
  fun a i => (Algebra.TensorProduct.basis (AF F) b).equivFun.symm fun k =>
    pairA F ((Algebra.TensorProduct.basis (Ainf F) b).repr (Y.1 a i) k)
      ((Algebra.TensorProduct.basis (Af F) b).repr (Y.2 a i) k)
end GlobalTheory.ProdCont


