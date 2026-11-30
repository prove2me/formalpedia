-- Prove2me | Definitions.hex_9a.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_DataAtPointN3
-- name    : Formalism_LocalToGlobal_ProjectiveLattices_DataAtPointN3
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T06:52:28.619047+00:00
-- url     : https://prove2.me/theorems/9ab5e0cd-9c39-4c85-9e28-6413757b6602
-- title:
--   Data At Point N3
-- statement:
--   Definitions and structural lemmas for Data At Point N3, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/DataAtPointN3.lean

import Definitions.hex_23.hex_61.Def_Formalism_LocalToGlobal_ProjectiveLattices_TowerOfAt
import Definitions.hex_47.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAtSymm
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out
open Formalism.MainNotions.DIV.Cons (SCF intO)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
structure DatAt (Y : Model Xo c β) {p : ℕ} {C : SCF p} (P : PointsOfFlagModel.PtC Y C) : Type 1 where
  R : Type
  [ring : CommRing R]
  [dom : IsDomain R]
  [loc : IsLocalRing R]
  [ch0 : CharZero R]
  noeth : IsNoetherianRing R
  normal : IsIntegrallyClosed R
  complete : IsAdicComplete (maximalIdeal R) R
  ι : Sp R ⟶ Y.X
  f : R →+* intO ↥C.S
  f_loc : ∀ a ∈ maximalIdeal R, ‖((f a : intO ↥C.S) : ↥C.S)‖ < 1
  fac : spMap f ≫ ι = P.yt
  t : SAB H (Sp R)
  m : SABMap t Y.t ι
  U : PELUnif (maximalIdeal R) t
  unitOn : ∀ y, PsiUnitOn U.D.toPre y (ι ⁻¹' abLocus Y.t.G)
  tors : U.TorsionIso
attribute [instance] DatAt.ring DatAt.dom DatAt.loc DatAt.ch0
namespace DatAt
variable {Y : Model Xo c β} {p : ℕ} {C : SCF p} {P : PointsOfFlagModel.PtC Y C}
abbrev Ylat (A : DatAt Y P) : Type := A.U.D.toPre.X
def beta (A : DatAt Y P) (a b : A.Ylat) : ℝ :=
  betaAt A.U.D.toPre ((intO ↥C.S).subtype.comp A.f) p a b
end DatAt
end Formalism.L2.Pj


