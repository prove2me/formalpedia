-- Prove2me | Definitions.hex_99.hex_71.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsDvdCoprimeMulPow
-- name    : Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsDvdCoprimeMulPow
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T16:46:32.92748+00:00
-- url     : https://prove2.me/theorems/9971e927-fd57-5eae-ae6b-d126b6fc61f6
-- title:
--   Exists Dvd Coprime Mul Pow
-- statement:
--   Definitions and structural lemmas for Exists Dvd Coprime Mul Pow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ExistsDvdCoprimeMulPow.lean

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.Ker.DCos
section Generic
variable {R : Type} [CommRing R] {k : ℕ}
def CongH (H : AddSubgroup (Fin k → R)) (M : ℕ) (m : Matrix (Fin k) (Fin k) R) : Prop :=
  (∀ u, u ∈ H ↔ ∃ u₀ ∈ H, u = m *ᵥ u₀) ∧ ∀ u ∈ H, ∃ u' ∈ H, m *ᵥ u - u = M • u'
variable {E : Type} [Field E] [NumberField E]
end Generic
section Adelic
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {k : ℕ}
end Adelic
end GlobalTheory.Ker.DCos
end


