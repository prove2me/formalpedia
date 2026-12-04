-- Prove2me | Definitions.hex_ae.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VanIdealHomog
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VanIdealHomog
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T15:17:07.97815+00:00
-- url     : https://prove2.me/theorems/ae5432b3-bdf8-5e70-8700-e3e7f9080921
-- title:
--   Van Ideal Homog
-- statement:
--   Definitions and structural lemmas for Van Ideal Homog, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/VanIdealHomog.lean

import Mathlib
import Definitions.hex_0b.hex_98.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_FormalAlgebraisation_GEClosedProj
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Out MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (PSpace)
namespace GlobalTheory.CompanionTheory.GE
abbrev PO (R : Type) [CommRing R] (N : ℕ) : Over (Spec (CommRingCat.of R)) :=
  Over.mk (GroundTheory.Arith.SchemeCoh.ProjSpace.toSpecBase R N)
abbrev thickι (R : Type) [CommRing R] (I : Ideal R) (N e : ℕ) :
    (thickObj R I e (PO R N)).left ⟶ PSpace R N :=
  pullback.fst (PO R N).hom (thick R I e)
variable {R : Type} [CommRing R] {N : ℕ}
def HomogIdeal {B : Type} [CommRing B] {n : ℕ} (P : Ideal (MvPolynomial (Fin n) B)) : Prop :=
  ∀ (d : ℕ) (f : MvPolynomial (Fin n) B), f ∈ P → homogeneousComponent d f ∈ P
def KillsForm {Y : Scheme.{0}} (φ : Y ⟶ PSpace R N) (n : ℕ) (f : MvPolynomial (Fin (N + 1)) R)
    (hf : f.IsHomogeneous n) : Prop :=
  ∀ k, (φ.app (GlobalTheory.ProjSpace.chart R N k)).hom
    (GlobalTheory.ProjSpace.formOn (GlobalTheory.ProjSpace.chart R N k) k le_rfl n f hf) = 0
def vanIdeal {Y : Scheme.{0}} (φ : Y ⟶ PSpace R N) : Ideal (MvPolynomial (Fin (N + 1)) R) :=
  Ideal.span {f | ∃ n, ∃ hf : f.IsHomogeneous n, KillsForm φ n f hf}
end GlobalTheory.CompanionTheory.GE


