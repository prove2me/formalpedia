-- Prove2me | Definitions.hex_7d.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LocalCoefficientChangeCompare
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_LocalCoefficientChangeCompare
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T07:44:54.940929+00:00
-- url     : https://prove2.me/theorems/7d1dacc8-5c50-40b2-b018-3f6a1ab43730
-- title:
--   Local Coefficient Change Compare
-- statement:
--   Definitions and structural lemmas for Local Coefficient Change Compare, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LocalCoefficientChangeCompare.lean

import Mathlib
import Definitions.hex_49.hex_02.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_LatticeConditions
import Definitions.hex_9c.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CrystallineCocycleTransportConjugation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.IndefiniteRowSideFullHecke.LatticeConditions
namespace GlobalTheory.BlochKatoBaseChangeLe
open Formalism.WeaklyAdmissibleFiltrations GlobalTheory.TwistedSelmerCompare
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l) {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω]
  {Gw : Subgroup (Ω ≃ₐ[E] Ω)}
  {O₀ O : Type} [CommRing O₀] [IsDomain O₀] [Algebra ℤ_[l] O₀] [TopologicalSpace O₀]
  [CommRing O] [IsDomain O] [Algebra ℤ_[l] O] [TopologicalSpace O]
set_option synthInstance.maxHeartbeats 400000 in

def transport (B : LocBridge l E Ω Gw O) (k : ℕ) :
    (↥Gw → KOG O k) →ₛₗ[B.eO.toRingHom]
      (↥(GK B.Kw) → (Fin k → Br.LLw B) ⧸ stdG (Br.Ow B) (Br.LLw B) k) where
  toFun c g := Br.phi B k (c (Br.ι B g))
  map_add' a b := by
    funext g
    exact (Br.phi B k).map_add _ _
  map_smul' c a := by
    funext g
    exact (Br.phi B k).map_smulₛₗ c _
end GlobalTheory.BlochKatoBaseChangeLe
end


