-- Prove2me | Definitions.hex_8e.hex_26.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicTupleCompactSets
-- name    : CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicTupleCompactSets
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T13:29:41.558061+00:00
-- url     : https://prove2.me/theorems/8e263659-14a6-5396-8725-fbbf6c22cba4
-- title:
--   Adelic Tuple Compact Sets
-- statement:
--   Definitions and structural lemmas for Adelic Tuple Compact Sets, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/AdelicTupleCompactSets.lean

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_3b.hex_30.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRing
import Definitions.hex_14.hex_62.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelesLocallyCompactSecondCountable
import Definitions.hex_92.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
namespace GlobalTheory.CompanionTheory.SW.Cpt
section Adele
variable (F : Type) [Field F] [NumberField F]
def intAd : Set (Af F) := {a | ∀ v, a v ∈ v.adicCompletionIntegers F}
def latN (N : ℕ) : Set (Af F) := {y | (N : Af F) * y ∈ intAd F}
end Adele
section Tens
variable {F E : Type} [Field F] [Field E] [Algebra F E]
end Tens
section Coord
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
def coordA {d n M : ℕ} (b : Module.Basis (Fin d) F E) (X : Fin n → Fin M → AF F ⊗[F] E) :
    Fin n → Fin M → Fin d → AF F :=
  fun a i k => (Algebra.TensorProduct.basis (AF F) b).repr (X a i) k
def sizeA {d n M : ℕ} (Z : Fin n → Fin M → Fin d → AF F) : ℝ :=
  ∑ a, ∑ i, ∑ k, ∑ v : InfinitePlace F, ‖fstA F (Z a i k) v‖
variable (F) in

def boxT (d n M N : ℕ) (r : ℝ) : Set (Fin n → Fin M → Fin d → AF F) :=
  {Z | (∀ a i k, sndA F (Z a i k) ∈ latN F N) ∧ sizeA Z ≤ r}
end Coord
end GlobalTheory.CompanionTheory.SW.Cpt


