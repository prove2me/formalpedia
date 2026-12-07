-- Prove2me | solution 2 for GlobalTheory.TrEll.GamAlg.charpoly_mulMat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:30:33.85351+00:00
-- url     : https://prove2.me/submissions/8be56a50-8826-44bf-87fd-9a3a01006d85

import Mathlib
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_32.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TorusElementCharpolyRegularCentralizer
import Theorems.hex_34.hex_1a.Thm_GlobalTheory_TrEll_GamAlg_toMatrix_conj
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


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
noncomputable section
open GlobalTheory GlobalTheory.TrEll GlobalTheory.TrEll.GamAlg
variable {F E : Type} [Field F] [Field E] [Algebra F E] {σ : E →ₐ[F] E} {r : ℕ} (P : PPol σ r)
  (k : Type) [CommRing k] [Algebra F k]
variable {k} {n : ℕ}
namespace GlobalTheory.TrEll.GamAlg
theorem _root_.solution (φ : (k ⊗[F] Fld P) ≃ₗ[k ⊗[F] E] (Fin n → k ⊗[F] E)) (z : k ⊗[F] Fld P) :
    (mulMat φ z).charpoly = (Algebra.lmul (k ⊗[F] E) (k ⊗[F] Fld P) z).charpoly := by
  rw [← LinearMap.charpoly_toMatrix _ ((Pi.basisFun (k ⊗[F] E) (Fin n)).map φ.symm), toMatrix_conj]
  rfl
end GlobalTheory.TrEll.GamAlg
