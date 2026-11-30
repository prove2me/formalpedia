-- Prove2me | Definitions.hex_37.hex_8c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BddGood
-- name    : Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BddGood
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T11:01:28.983169+00:00
-- url     : https://prove2.me/theorems/378cf4d8-88d1-51d7-b1d3-f0e8d7a4677f
-- title:
--   Bdd Good
-- statement:
--   Definitions and structural lemmas for Bdd Good, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/BddGood.lean

import Definitions.hex_9c.hex_41.Def_Formalism_LocalToGlobal_ProjectiveLattices_VAtVNeBot
import Definitions.hex_3e.hex_34.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClass
import Definitions.hex_ca.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftLaSpec
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.GoodPts
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l}
def Good {T : CDVR} {io : c.F →+* T.Fr} (y : IntFr Xo c T io) : Prop :=
  letI := io.toAlgebra
  ∃ (G : SAB H (Sp T.V)) (t' : SAB H (Sp T.Fr)) (_ : SABMap t' Xo.univ.t y.1.x)
    (_ : SABMap t' G (spMap (algebraMap T.V T.Fr))), IsProper G.G.hom
def InV (T : CDVR) (x : T.Fr) : Prop := x ∈ (algebraMap T.V T.Fr).range
variable (Xo c)
def BddGood (la : HeightOneSpectrum (𝓞 c.F)) (κ : c.F) (f : Rul Xo c) : Prop :=
  ∀ (T : CDVR) (io : c.F →+* T.Fr) (e : ℕ), OverLa la T.V io e →
    ∀ y : IntFr Xo c T io, y.IsAlg → Good y → InV T (io κ * evI y f)
def BddAll (la : HeightOneSpectrum (𝓞 c.F)) (κ : c.F) (f : Rul Xo c) : Prop :=
  ∀ (T : CDVR) (io : c.F →+* T.Fr) (e : ℕ), OverLa la T.V io e →
    ∀ y : IntFr Xo c T io, y.IsAlg → InV T (io κ * evI y f)
def supSet (la : HeightOneSpectrum (𝓞 c.F)) (W : Submodule c.F (Rul Xo c)) : Set (Rul Xo c) :=
  {f | f ∈ W ∧ BddAll Xo c la 1 f}
end GlobalTheory.GoodPts


