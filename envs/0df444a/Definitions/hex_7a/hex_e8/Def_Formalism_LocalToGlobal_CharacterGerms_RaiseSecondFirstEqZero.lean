-- Prove2me | Definitions.hex_7a.hex_e8.Def_Formalism_LocalToGlobal_CharacterGerms_RaiseSecondFirstEqZero
-- name    : Formalism_LocalToGlobal_CharacterGerms_RaiseSecondFirstEqZero
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T23:01:40.458269+00:00
-- url     : https://prove2.me/theorems/7ae860d2-9b43-55bb-87b8-7aed5bc86c32
-- title:
--   Raise Second First Eq Zero
-- statement:
--   Definitions and structural lemmas for Raise Second First Eq Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RaiseSecondFirstEqZero.lean

import Definitions.hex_8f.hex_ca.Def_Formalism_LocalToGlobal_CharacterGerms_CanonicalGaugeFirstPartialLawEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
namespace Formalism.L2.FormalSeriesBounds
namespace CocycleCoordinateParts
open PartialDerivEval CocycleIdentity
section Exps
variable {dd : ℕ}
def xup (α : Fin 1 × Fin dd →₀ ℕ) : Fin 2 × Fin dd →₀ ℕ := α.mapDomain fun p => ((0 : Fin 2), p.2)
def zup2 (β : Fin dd →₀ ℕ) : Fin 2 × Fin dd →₀ ℕ := β.mapDomain fun j => ((1 : Fin 2), j)
def zup (β : Fin dd →₀ ℕ) : Fin 3 × Fin dd →₀ ℕ := β.mapDomain fun j => ((2 : Fin 3), j)
def xpart (d : Fin 2 × Fin dd →₀ ℕ) : Fin 1 × Fin dd →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun p => d ((0 : Fin 2), p.2)
def zpart (d : Fin 2 × Fin dd →₀ ℕ) : Fin dd →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j => d ((1 : Fin 2), j)
def lpart (α : Fin 3 × Fin dd →₀ ℕ) : Fin 2 × Fin dd →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun p => α (Fin.castSucc p.1, p.2)
def zpart3 (α : Fin 3 × Fin dd →₀ ℕ) : Fin dd →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j => α ((2 : Fin 3), j)
end Exps
section Ser
variable {C : Type} [Field C] [CharZero C] {dd : ℕ}
def slice (β : Fin dd →₀ ℕ) (F : PS C 2 dd) : PS C 1 dd := fun α => coeff (xup α + zup2 β) F
end Ser
section Kill
variable {C : Type} [Field C] [CharZero C] {dd : ℕ}
variable {V : VF C} {O : Type} [CommRing O] [StarRing O] (Y : FBChart C V O dd)
end Kill
section Closed
end Closed
end CocycleCoordinateParts
end Formalism.L2.FormalSeriesBounds


