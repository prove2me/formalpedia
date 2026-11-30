-- Prove2me | Definitions.hex_21.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_WittGen
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_WittGen
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T12:43:39.457532+00:00
-- url     : https://prove2.me/theorems/21eb5e05-d57f-5420-8d27-d9b04e27530c
-- title:
--   Witt Gen
-- statement:
--   Definitions and structural lemmas for Witt Gen, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/WittGen.lean

import Definitions.hex_9d.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_WProof
import Definitions.hex_04.hex_7b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_TransitiveOverLocalRings
import Definitions.hex_5f.hex_ca.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_SaturatedSplitLattice
import Definitions.hex_61.hex_bd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_IdxStep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.LocMassTypW
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain Matrix
open scoped TensorProduct
section Gen
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
def cA {σ : E →ₐ[F] E} {v : HeightOneSpectrum (𝓞 F)} (D : SD σ v) {n m : ℕ}
    (Z : Fin m → Fin n → Fv F v ⊗[F] E) (hZ : ∀ a, IntV v (Z a)) :
    Matrix (Fin n) (Fin m) (v.adicCompletionIntegers F) :=
  Matrix.of fun i a => ⟨D.π₁ (Z a i), ((D.hO _).1 (hZ a i)).1⟩
def cB {σ : E →ₐ[F] E} {v : HeightOneSpectrum (𝓞 F)} (D : SD σ v) {n m : ℕ}
    (Z : Fin m → Fin n → Fv F v ⊗[F] E) (hZ : ∀ a, IntV v (Z a)) :
    Matrix (Fin n) (Fin m) (v.adicCompletionIntegers F) :=
  Matrix.of fun i a => ⟨D.π₂ (Z a i), ((D.hO _).1 (hZ a i)).2⟩
end Gen
end PI.LocMassTypW


