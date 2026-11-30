-- Prove2me | Definitions.hex_22.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagRatioTrdeg
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagRatioTrdeg
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T09:13:48.872595+00:00
-- url     : https://prove2.me/theorems/222593b7-16b8-4fb3-9f0e-a4b2277457b8
-- title:
--   PFlag Ratio Trdeg
-- statement:
--   Definitions and structural lemmas for PFlag Ratio Trdeg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagRatioTrdeg.lean

import Mathlib
import Definitions.hex_ad.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagRatioTrdeg
import Definitions.hex_62.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PFlagPivotAlgIndep
import Definitions.hex_ca.hex_a7.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PFlagPivotIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
namespace FlagRatioTrdeg
def genMatPol (F : Type) [Field F] (Ψ : Type) (n : ℕ) (τ : Ψ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Ψ × Fin n × Fin n) F) :=
  Matrix.of fun a b => X (τ, a, b)
abbrev PivotIdxLe (Ψ : Type) (n : ℕ) : Type := Ψ × Σ a : Fin (n - 1), {b : Fin n // (a : ℕ) ≤ b}
theorem embed_inj (F : Type) [Field F] (Ψ : Type) (n : ℕ) (τ : Ψ) :
    Function.Injective ((IsScalarTower.toAlgHom F (MvPolynomial (Ψ × Fin n × Fin n) F) (GenFrac F Ψ n)).comp
      (rename fun p : Fin n × Fin n => (τ, p))) := fun _ _ h =>
  rename_injective _ (Prod.mk_right_injective τ)
    (IsFractionRing.injective (MvPolynomial (Ψ × Fin n × Fin n) F) (GenFrac F Ψ n) h)
def embed (F : Type) [Field F] (Ψ : Type) (n : ℕ) (τ : Ψ) :
    FractionRing (MvPolynomial (Fin n × Fin n) F) →ₐ[F] GenFrac F Ψ n :=
  IsFractionRing.liftAlgHom (embed_inj F Ψ n τ)
def specAll (F : Type) [Field F] (Ψ : Type) (n : ℕ) (q : Ψ × Fin n × Fin n) : GenFrac F Ψ n :=
  embed F Ψ n q.1 (FlagPivotAlgIndep.spec F n q.2)
end FlagRatioTrdeg
end GroundTheory.Heights₂.Heights.LowerBoundFree


