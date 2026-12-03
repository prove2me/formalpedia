-- Prove2me | Definitions.hex_52.hex_a7.Def_Formalism_LocalToGlobal_Columns_CardFilterNeighboursEqPaths
-- name    : Formalism_LocalToGlobal_Columns_CardFilterNeighboursEqPaths
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T08:02:33.848388+00:00
-- url     : https://prove2.me/theorems/52a7baed-2513-50df-8d57-1c54fb80d677
-- title:
--   Card Filter Neighbours Eq Paths
-- statement:
--   Definitions and structural lemmas for Card Filter Neighbours Eq Paths, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CardFilterNeighboursEqPaths.lean

import Definitions.hex_1b.hex_1e.Def_Formalism_LocalToGlobal_Columns_WmpNatCardQuotEqPowFinrank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module
section Paths
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
open Classical in

def decorationPathCount (P Q : Ideal (𝓞 E)) (i j : ℕ) (d f : DecoSet E n ST SG) : ℕ :=
  ((d.heckeNb P i).filter fun e => f ∈ e.heckeNb Q j).card
variable {K : Type} [Field K] [NumberField K] [StarRing K] {S : GSD K}
def DecorationPathSymmetry (E : Type) [Field E] [NumberField E] [StarRing E] (n : ℕ) (ST SG : Finset (HeightOneSpectrum (𝓞 E))) : Prop :=
  ∀ P Q : HeightOneSpectrum (𝓞 E), conjPrime₂ P ≠ P → conjPrime₂ Q ≠ Q →
    (∀ R : ST, R.1 ≠ P ∧ R.1 ≠ conjPrime₂ P) → (∀ w : SG, w.1 ≠ P ∧ w.1 ≠ conjPrime₂ P) →
    (∀ R : ST, R.1 ≠ Q ∧ R.1 ≠ conjPrime₂ Q) → (∀ w : SG, w.1 ≠ Q ∧ w.1 ≠ conjPrime₂ Q) →
    ∀ (i j : ℕ) (d f : DecoSet E n ST SG), decorationPathCount P.asIdeal Q.asIdeal i j d f = decorationPathCount Q.asIdeal P.asIdeal j i d f
end Paths
end Formalism.L2.Col


