-- Prove2me | Definitions.hex_ae.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EqOrConjOfPlaceOf
-- name    : Development_AbelianVarietyTheory_Proofs_HeightProofs_EqOrConjOfPlaceOf
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T13:17:27.498862+00:00
-- url     : https://prove2.me/theorems/aeb0f75b-29c6-532b-adfc-d08dbf9ac282
-- title:
--   Eq Or Conj Of Place Of
-- statement:
--   Definitions and structural lemmas for Eq Or Conj Of Place Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/EqOrConjOfPlaceOf.lean

import Mathlib
import Definitions.hex_6e.hex_d9.Def_Formalism_LocalToGlobal_BesselHermitianTheta_IsAutFunDef
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_65.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_AdelicUnitaryGroups
import Definitions.hex_36.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_EmbRelExistsUnique
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.AutFunCompare
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions Formalism.UG GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups
section Points
variable {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) {M : ℕ}
  (J : Matrix (Fin M) (Fin M) E)
variable {R R' R'' : Type} [CommRing R] [Algebra F R] [CommRing R'] [Algebra F R'] [CommRing R''] [Algebra F R'']
variable [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace R'] [IsTopologicalRing R']
end Points
section Groups
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
  (hc : CMData F E) (V : HSpace E)
def infEmb (τ : E →+* ℂ) : Ainf F ⊗[F] E →+* ℂ :=
  (locMap hc τ).comp (Algebra.TensorProduct.map
    (Pi.evalAlgHom F (fun w : InfinitePlace F => w.Completion) (placeOf F τ) :
      Ainf F →ₐ[F] (placeOf F τ).Completion) (AlgHom.id F E)).toRingHom
def evW (w : InfinitePlace F) : Ainf F →ₐ[F] w.Completion :=
  Pi.evalAlgHom F (fun w : InfinitePlace F => w.Completion) w
open Classical in

def sgW (w : InfinitePlace F) : w.Completion →ₗ[F] Ainf F :=
  LinearMap.single F (fun w : InfinitePlace F => w.Completion) w
end Groups
end GlobalTheory.AutFunCompare


