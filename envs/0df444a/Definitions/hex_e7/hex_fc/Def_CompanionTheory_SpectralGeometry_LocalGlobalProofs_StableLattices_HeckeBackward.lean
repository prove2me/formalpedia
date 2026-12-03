-- Prove2me | Definitions.hex_e7.hex_fc.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HeckeBackward
-- name    : CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HeckeBackward
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T08:17:36.781568+00:00
-- url     : https://prove2.me/theorems/e7fc0b30-b89c-5160-ab16-d6ebc4afa7ac
-- title:
--   Hecke Backward
-- statement:
--   Definitions and structural lemmas for Hecke Backward, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/HeckeBackward.lean

import Mathlib
import Definitions.hex_20.hex_25.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_HeckeAlgebraActions_BackStable
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_9b.hex_0d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_QuantumDeterminantTensorStatement
import Definitions.hex_60.hex_ab.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CayleyHamiltonStatementStatement
import Definitions.hex_39.hex_70.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HeckeNonVanishingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Polynomial
open Formalism.REAL (GlRel qdet qminor Tm)
open Formalism.QuantumDeterminants (capP)
open CompanionTheory.RgExh CompanionTheory.RgExh.Hk
namespace GlobalTheory.CompanionTheory.RgExhHecke.BackProof
section Res
variable {M : Type} [AddCommGroup M] [Module ℂ M] {S : Submodule ℂ M}
def IsRes (S : Submodule ℂ M) (T : Module.End ℂ M) (T' : Module.End ℂ S) : Prop :=
  ∀ f : S, ((T' f : S) : M) = T f
end Res
section Pol
variable {M : Type} [AddCommGroup M] [Module ℂ M]
def IsPol (F : ℂ → Module.End ℂ M) : Prop :=
  ∃ p : (Module.End ℂ M)[X], ∀ x, F x = p.eval₂ (RingHom.id _) (algebraMap ℂ _ x)
end Pol
section Kill
variable {W : Type*} [AddCommGroup W] [Module ℂ W]
end Kill
section Main
variable {n : ℕ} {X : GMod n} {χ : Fin n → ℂ} {s : Fin n}
end Main
end GlobalTheory.CompanionTheory.RgExhHecke.BackProof


