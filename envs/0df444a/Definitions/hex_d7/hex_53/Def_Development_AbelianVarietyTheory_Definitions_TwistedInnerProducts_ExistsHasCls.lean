-- Prove2me | Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
-- name    : Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T09:46:45.701159+00:00
-- url     : https://prove2.me/theorems/d753b0c5-8abb-54bc-a156-7a617e5d9b78
-- title:
--   Exists Has Cls
-- statement:
--   Definitions and structural lemmas for Exists Has Cls, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/ExistsHasCls.lean

import Mathlib
import Definitions.hex_d2.hex_28.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_EllipticPartTestData
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.AdelicU Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.TrEll
variable {F E : Type} [Field F] [Field E] [Algebra F E] {σ : E →ₐ[F] E} {r n : ℕ} (P : PPol σ r)
def HasCls (k : Type) [CommRing k] [Algebra F k] (J : Matrix (Fin n) (Fin n) E) (γ : HA k σ J) (q : Cls P k) : Prop :=
  ∃ (x : plusUnits P k) (φ : (k ⊗[F] Fld P) ≃ₗ[k ⊗[F] E] (Fin n → k ⊗[F] E)) (h : IsIsom P k J x.1.1 φ),
    QuotientGroup.mk x = q ∧ gam h = γ
def MapsCls {k k' : Type} [CommRing k] [Algebra F k] [CommRing k'] [Algebra F k'] (ψ : k →ₐ[F] k') (q : Cls P k)
    (q' : Cls P k') : Prop :=
  ∃ (x : plusUnits P k) (x' : plusUnits P k'), QuotientGroup.mk x = q ∧ QuotientGroup.mk x' = q' ∧
    x'.1.1 = Algebra.TensorProduct.map ψ (AlgHom.id F (Fld P)) x.1.1
variable [NumberField F] [NumberField E]
def polKernel (J : Matrix (Fin n) (Fin n) E) (f : GAd σ J → ℂ) (x : GAd σ J) : ℂ :=
  ∑ᶠ δ : {δ : GRat σ J // δ.1.1.charpoly = P.1}, f (x⁻¹ * ratEmb σ J δ.1 * x)
end GlobalTheory.TrEll


