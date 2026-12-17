-- Prove2me | Definitions.hex_c4.hex_82.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConsMatch
-- name    : Development_AutomorphicArithmetic_LocalEmbeddings_ConsMatch
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T18:00:15.73703+00:00
-- url     : https://prove2.me/theorems/c482590e-aa30-5e28-9ed5-5e9126333a6a
-- title:
--   Cons Match
-- statement:
--   Definitions and structural lemmas for Cons Match, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/ConsMatch.lean

import Mathlib
import Definitions.hex_34.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdmissibleRepresentationFactorisation
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback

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
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.Toroidal GlobalTheory.ShFam
open GlobalTheory.IndefiniteRowSideFullHecke.RelativeGroupHatForm (IsOver PullsBack)
namespace GlobalTheory.ConsGeo
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}
  {O : Type} [CommRing O] {β : O →+* i₀.c.F}
def incl (Z : Mdl Y i₀) : i₀.c.F →+* Z.i.c.F := (IntermediateField.inclusion Z.le).toRingHom
structure Lev (Z : Mdl Y i₀) (T : Model (Xo i₀.l) i₀.c β) : Type where

  r : (Xo Z.i.l).XF Z.i.c ⟶ (Xo i₀.l).XF i₀.c

  ν : SABMap (Y Z.i).oF.t T.oF.t r

  snd : r ≫ pullback.snd _ _ = pullback.snd _ _ ≫ spMap (incl Z)

  fst : ∃ π : (Xo Z.i.l).X ⟶ (Xo i₀.l).X, IsOver Z.dvd _ _ π ∧ PullsBack _ _ π ∧
    r ≫ pullback.fst _ _ = pullback.fst _ _ ≫ π
variable {Z : Mdl Y i₀} {T : Model (Xo i₀.l) i₀.c β} {F : Type} [Field F] {e : F ≃+* i₀.c.F}
def Match (L : Lev Z T) (C : FlagCpt T e) {k : Type} [Field k] (w : Sp k ⟶ Z.X) (q : Sp k ⟶ C.Y.X) : Prop :=
  ∃ (y : Sp k ⟶ (Xo Z.i.l).XF Z.i.c) (v : Vecs Dw (Y Z.i).oF.t k) (φ : i₀.c.F →+* k)
    (g : EigFrame T φ (q ≫ C.π ≫ genι T)),
    w ≫ Z.π = y ≫ (Y Z.i).j ∧ q ≫ C.π = y ≫ L.r ≫ T.jQ ∧ (∀ τ i, IsTanAtG (Y Z.i).oF.t y (v τ i)) ∧
      Z.FlagAt w (fun τ i => v τ i ≫ (Y Z.i).m.φ) ∧ C.Carries q g ∧ ∀ τ i, g.v τ i = v τ i ≫ L.ν.φ ≫ T.m.φ
end GlobalTheory.ConsGeo
end


