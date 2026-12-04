-- Prove2me | Definitions.hex_f3.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealPlaceCompactTorusClassesCompactWeylCosets
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealPlaceCompactTorusClassesCompactWeylCosets
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T01:29:06.826352+00:00
-- url     : https://prove2.me/theorems/f32a6cb4-b270-5abe-ad5b-c90acb38a5bd
-- title:
--   Real Place Compact Torus Classes Compact Weyl Cosets
-- statement:
--   Definitions and structural lemmas for Real Place Compact Torus Classes Compact Weyl Cosets, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RealPlaceCompactTorusClassesCompactWeylCosets.lean

import Mathlib
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_a2.hex_70.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacter
import Definitions.hex_b9.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactUnitaryTorusRealPlaceTensorEqComplexPowStatement
import Definitions.hex_44.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasurableEmbeddingEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.TrEll.RealClasses
section Mat
variable {r : ℕ}
def permM (y : Equiv.Perm (Fin r)) : Matrix (Fin r) (Fin r) ℂ := fun i j => if i = y j then 1 else 0
end Mat
section Bridge
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {r : ℕ}
  {P : PPol σ r} {w : InfinitePlace F} {τ : EmbOver E w} {J : Matrix (Fin r) (Fin r) E}
  {Ψ : w.Completion ⊗[F] Fld P ≃+* (Fin r → ℂ)}
end Bridge
end GlobalTheory.TrEll.RealClasses


