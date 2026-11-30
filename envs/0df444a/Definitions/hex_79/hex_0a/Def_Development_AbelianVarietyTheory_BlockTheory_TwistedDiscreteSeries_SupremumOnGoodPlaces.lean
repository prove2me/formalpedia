-- Prove2me | Definitions.hex_79.hex_0a.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SupremumOnGoodPlaces
-- name    : Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SupremumOnGoodPlaces
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T15:35:34.916412+00:00
-- url     : https://prove2.me/theorems/790a4e20-1cce-5c86-b05b-6b1134b5ceef
-- title:
--   Supremum On Good Places
-- statement:
--   Definitions and structural lemmas for Supremum On Good Places, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/SupremumOnGoodPlaces.lean

import Mathlib
import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.SupremumOnGoodPlaces
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
section Good
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} (Xo : Moduli Dw l) (c : Coeff l)
def HasGoodRed (T : CDVR) (x : Sp T.Fr ⟶ Xo.X) : Prop :=
  ∃ (𝒜 : Over (Sp T.V)) (_ : GrpObj 𝒜) (A : Over (Sp T.Fr)) (_ : GrpObj A)
    (φ₁ : A.left ⟶ 𝒜.left) (φ₂ : A.left ⟶ Xo.univ.t.G.left),
    IsAbelianScheme 𝒜 ∧ IsGrpPullback A 𝒜 (spMap (algebraMap T.V T.Fr)) φ₁ ∧ IsGrpPullback A Xo.univ.t.G x φ₂
def goodAlg (T : CDVR) (ι : c.F →+* T.Fr) (y : IntFr Xo c T ι) : Prop :=
  letI := ι.toAlgebra
  y.IsAlg ∧ HasGoodRed Xo T y.1.x
end Good
variable {D : D7}
def GeAtGood (T : Core D) (j : ℕ) (la : HeightOneSpectrum (𝓞 T.Q.c.F)) (b : ℝ) (f : T.R j) : Prop :=
  ∀ (W : CDVR) (ι : T.Q.c.F →+* W.Fr) (e : ℕ), OverLa la W.V ι e →
    ∀ y : IntFr (T.Q.Xo j) T.Q.c W ι, goodAlg (T.Q.Xo j) T.Q.c W ι y → (b : EReal) ≤ nval W.V e (evI y f)
def TransferAt (T : Core D) (j : ℕ) (b : ℝ) : Prop :=
  ∀ (a : (D.host.E →+* ℂ) × ℕ → ℕ) (n : ℕ), Dom a n → ∀ f ∈ T.cuspA j a n,
    ∀ la : HeightOneSpectrum (𝓞 T.Q.c.F), GeAtGood T j la b f → ∀ y : T.PtM j la, (b : EReal) ≤ y.1 f
def SupOnGood : Prop :=
  ∀ (D : D7) (T : Core D), LawsM T → ∀ j, InR D j → TransferAt T j 0
def SupOnGoodReal : Prop :=
  ∀ (D : D7) (T : Core D), LawsM T → ∀ j, InR D j → ∀ b : ℝ, TransferAt T j b
end GlobalTheory.IndefiniteRowSideFullHecke.SupremumOnGoodPlaces


