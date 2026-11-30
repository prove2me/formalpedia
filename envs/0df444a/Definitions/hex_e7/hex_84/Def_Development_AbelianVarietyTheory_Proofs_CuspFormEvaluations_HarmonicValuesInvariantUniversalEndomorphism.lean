-- Prove2me | Definitions.hex_e7.hex_84.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HarmonicValuesInvariantUniversalEndomorphism
-- name    : Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HarmonicValuesInvariantUniversalEndomorphism
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T08:37:38.537798+00:00
-- url     : https://prove2.me/theorems/e784542b-4d93-4d90-a9f6-8514b1aaaaa4
-- title:
--   Harmonic Values Invariant Universal Endomorphism
-- statement:
--   Definitions and structural lemmas for Harmonic Values Invariant Universal Endomorphism, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/HarmonicValuesInvariantUniversalEndomorphism.lean

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_80.hex_d5.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsLevMove
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_a9.hex_40.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndBC
import Definitions.hex_cb.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsAdjointnessSeriesOfFrames
import Definitions.hex_08.hex_55.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermDPf
import Definitions.hex_77.hex_6c.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndBCNab
import Definitions.hex_05.hex_68.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PrimUniqPf
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_42.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_NonemptyCubicalPull
import Definitions.hex_be.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsNatCastSmulCoeffIsIntegral
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_3c.hex_fd.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mul_left_congr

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.ChartPush
section General
variable {X X' Y Z : Scheme.{0}} {L : LB X} {L' : LB X'} {Φ : X' ⟶ X} {K : Type} [Fintype K]
def om (w : LB.Iso L' (L.pull Φ)) (z : Z) (J : (Z ⟶ X) → L.ι) (J' : (Z ⟶ X') → L'.ι) (x : Z ⟶ X') :
    (Z.presheaf.stalk z)ˣ := Geo.Tor.gw w x z (J (x ≫ Φ)) (J' x)
end General
def lam {A U : Type} [CommGroup A] [CommGroup U] (h : A → U) (a b : A) : U := h (a * b) * (h a)⁻¹ * (h b)⁻¹ * h 1
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X X' : Scheme.{0}} {t : SAB H X}
  {t' : SAB H X'} {ρ : X' ⟶ X} (ν : SABMap t' t ρ)
variable {ν} {w : LB.Iso t'.PP.L (t.PP.L.pull ν.cm.F)}
section Val
variable {Z : Scheme.{0}} {z : Z} {J : (Z ⟶ t.G.left) → t.PP.L.ι} {J' : (Z ⟶ t'.G.left) → t'.PP.L.ι}
  (hJ : Good t.PP.L z J) (hJ' : Good t'.PP.L z J')
include hJ hJ'
abbrev AdT (t : SAB H X) (c : 𝓞 E) : Type := LB.Gen (LB.LinComb t.PP.L
      (Sum.elim (cφG t ![fst t.G t.G, snd t.G t.G ≫ t.act.act (H.bar c)])
        (cφG t ![fst t.G t.G ≫ t.act.act c, snd t.G t.G])) (Sum.elim (cε 2) fun I => -cε 2 I))
end Val
section Chart
open GlobalTheory.FrameAdjSeries
variable {S : Type} [CommRing S] {x0 : Sp S ⟶ X} {x0' : Sp S ⟶ X'}
variable (ν) in

def pu (h0 : x0' ≫ ρ = x0) (A : Type) [CommRing A] [Algebra S A] : (overAt x0' A ⟶ t'.G) →* (overAt x0 A ⟶ t.G) :=
  have e : (overAt x0' A).hom ≫ ρ = (overAt x0 A).hom := (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h0)
  MonoidHom.mk' (fun a => Over.homMk (a.left ≫ ν.φ) ((Over.w (pushPt ν.cart.1.w a)).trans e)) fun a b =>
    Over.OverMorphism.ext ((ν.cart.2 _ a b (pushPt ν.cart.1.w a) (pushPt ν.cart.1.w b) rfl rfl).symm.trans
      (mul_left_congr e _ _ _ _ rfl rfl))
variable {d : ℕ} {F : Fin d → MvPowerSeries (Fin 2 × Fin d) S} {act : 𝓞 E → Fin d → MvPowerSeries (Fin 1 × Fin d) S}
  {κ : Type} [Fintype κ] {tg : κ → (Sp (DualNumber S) ⟶ t'.G.left)} {uvec : κ → Fin d → S}
  {x' : ∀ m, jOG x0' d m 1 ⟶ t'.G} {x : ∀ m, jOG x0 d m 1 ⟶ t.G}
variable (w) in

def FrRel (e' : ∀ m, FrTyG t' x0' d x' m) (e : ∀ m, FrTyG t x0 d x m) : Prop :=
  ∀ (m : ℕ) (Z : Scheme.{0}) (r : Z ⟶ Sp (Jet S (Fin 2 × Fin d) m)) (z : Z) J J', Good t.PP.L z J → Good t'.PP.L z J' →
    val (L := t.PP.L) (φ := cφG t ![jptG t x0 d x m (0 : Fin 2), jptG t x0 d x m (1 : Fin 2)]) (ε := cε 2) (e m) r z J =
      (∏ I : ULift.{0} (Finset (Fin 2)), om w z J J'
        (r ≫ cφG t' ![jptG t' x0' d x' m (0 : Fin 2), jptG t' x0' d x' m (1 : Fin 2)] I) ^ cε 2 I) *
      val (L := t'.PP.L) (φ := cφG t' ![jptG t' x0' d x' m (0 : Fin 2), jptG t' x0' d x' m (1 : Fin 2)]) (ε := cε 2)
        (e' m) r z J'
variable {e' : ∀ m, FrTyG t' x0' d x' m} {e : ∀ m, FrTyG t x0 d x m}
variable {wP : PrimTyG t} {wP' : PrimTyG t'}
abbrev sv (t : SAB H X) {k : ℤ} {T : Over X} (s : LB.Sec (LPow t.G t.PP.L k T)) {Z : Scheme.{0}} (r : Z ⟶ (T ⊗ t.G).left)
    (z : Z) (J : (Z ⟶ t.G.left) → t.PP.L.ι) : Z.presheaf.stalk z :=
  sval (L := t.PP.L) (φ := fun _ : Fin 1 => (snd T t.G).left) (ε := fun _ => k) s r z J
end Chart
section Main
variable {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} [StarRing (𝓞 E)]
  {S : Type} [CommRing S] [Algebra c.F S] [Algebra ℚ S]
end Main
end GlobalTheory.ChartPush


