-- Prove2me | Definitions.hex_7b.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_ExistsSecTie
-- name    : Development_AbelianVarietyTheory_Definitions_TorusSections_ExistsSecTie
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T08:50:42.925409+00:00
-- url     : https://prove2.me/theorems/7b5ef7e2-d803-5261-be75-ae720ce9b473
-- title:
--   Exists Sec Tie
-- statement:
--   Definitions and structural lemmas for Exists Sec Tie, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TorusSections/ExistsSecTie.lean

import Mathlib
import Definitions.hex_62.hex_29.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_IsNullVal
import Definitions.hex_ae.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_AllDV
import Definitions.hex_62.hex_df.Def_Formalism_LocalToGlobal_ProjectiveLattices_ChartDirectionsIntegral
import Definitions.hex_e7.hex_84.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HarmonicValuesInvariantUniversalEndomorphism
import Definitions.hex_ef.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPolAVPullbackOfIsLocalRing
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LinearIndependentOfIsExtension
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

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
namespace GlobalTheory.EtaVal
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
structure IntSec (Xo : Moduli Dw l) (V : Type) [CommRing V] [IsDomain V] (x : Sp (FractionRing V) ⟶ Xo.X)
    (s : LB.Sec (PPx x)) (G : SAB H (Sp V)) where
  t' : SAB H (Sp (FractionRing V))
  m1 : SABMap t' Xo.univ.t x
  m2 : SABMap t' G (spMap (algebraMap V (FractionRing V)))
  θ : LB.Sec G.PP.L
  w1 : LB.Iso t'.PP.L (Xo.univ.t.PP.L.pull m1.φ)
  w2 : LB.Iso t'.PP.L (G.PP.L.pull m2.φ)
  σ : LB.Sec t'.PP.L
  s1 : LB.Sec (Xo.univ.t.PP.L.pull m1.φ)
  θ2 : LB.Sec (G.PP.L.pull m2.φ)
  rig1 : RigIso m1 w1
  rig2 : RigIso m2 w2
  maps1 : IsoMaps w1 σ s1
  maps2 : IsoMaps w2 σ θ2
  pull : PullSec m2.φ θ θ2
  gen1 : ∀ g : t'.G.left ⟶ Gx x, g ≫ (snd (Over.mk x) Xo.univ.t.G).left = m1.φ →
    g ≫ (fst (Over.mk x) Xo.univ.t.G).left = t'.G.hom →
    ∀ j (h : (Xo.univ.t.PP.L.pull m1.φ).U j ≤ g ⁻¹ᵁ (PPx x).U (fun _ => j PUnit.unit)),
      s1.f j = (g.appLE _ _ h).hom (s.f (fun _ => j PUnit.unit))
def IntSec.ofIntData {Xo : Moduli Dw l} {c : Coeff l} {T : CDVR} {io : c.F →+* T.Fr}
    {y : letI := io.toAlgebra; FrPt Xo c T.Fr} (I : IntData Xo c T io y) :
    letI := io.toAlgebra; IntSec Xo T.V y.x y.s I.G :=
  letI := io.toAlgebra
  ⟨I.t', I.m1, I.m2, I.θ, I.w1, I.w2, I.σ, I.s1, I.θ2, I.rig1, I.rig2, I.maps1, I.maps2, I.pull, I.gen1⟩
structure Fib (Xo : Moduli Dw l) {K : Type} [Field K] (x : Sp K ⟶ Xo.X) (A : PolAV (Spec (CommRingCat.of K))) where
  φ : A.A.left ⟶ Xo.univ.t.G.left
  cart : IsGrpPullback A.A Xo.univ.t.G x φ
  ω : LB.Iso A.L (Xo.univ.t.PP.L.pull φ)
  ωgen : ω.IsGen
  ρ : LB.Gen (A.L.pull (eSec A.A))
  ρgen : ρ.IsGen
  rig : ∀ (z : Spec (CommRingCat.of K)) (JA) (J), Good A.L z JA → Good Xo.univ.t.PP.L z J →
    gw ω (eSec A.A) z (J (x ≫ eSec Xo.univ.t.G)) (JA (eSec A.A)) *
        val (L := A.L) (φ := fun _ : PUnit => eSec A.A) (ε := fun _ => 1) ρ (𝟙 _) z JA =
      val (L := Xo.univ.t.PP.L) (φ := fun _ : PUnit => eSec Xo.univ.t.G) (ε := fun _ => 1) Xo.univ.t.PP.rig x z J
section
variable {Xo : Moduli Dw l} {R : Type} [CommRing R] [IsDomain R] {x : Sp (FractionRing R) ⟶ Xo.X}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {F : Type} [Field F] [Algebra (FractionRing R) F]
def Fib.SecTie (Φ : Fib Xo x A) (xF : Sp F ⟶ Xo.X) (s : LB.Sec (PPx xF)) (th : GlobalTheory.UT.SecA A F 1) : Prop :=
  xF = jFK (R := R) F ≫ x ∧
  ∀ (Z : Scheme.{0}) (r : Z ⟶ (TFK (R := R) F ⊗ A.A).left) (r' : Z ⟶ Gx xF),
    r' ≫ (snd (Over.mk xF) Xo.univ.t.G).left = r ≫ (snd (TFK (R := R) F) A.A).left ≫ Φ.φ →
    r' ≫ (fst (Over.mk xF) Xo.univ.t.G).left = r ≫ (fst (TFK (R := R) F) A.A).left →
    ∀ (z : Z) (JA) (J), Good A.L z JA → Good Xo.univ.t.PP.L z J →
      sval (L := Xo.univ.t.PP.L) (φ := fun _ : Fin 1 => (snd (Over.mk xF) Xo.univ.t.G).left) (ε := fun _ => 1) s r' z J =
        (gw Φ.ω (r ≫ (snd (TFK (R := R) F) A.A).left) z (J (r' ≫ (snd (Over.mk xF) Xo.univ.t.G).left))
          (JA (r ≫ (snd (TFK (R := R) F) A.A).left))).val * GlobalTheory.UT.sA th r z JA
end
def IntTh {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I}
    {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G]
    (U : UnifPre I D A G) {F : Type} [Field F] [Algebra (FractionRing R) F] (w : GlobalTheory.UT.W0 U)
    (th : GlobalTheory.UT.SecA A F 1) : Prop :=
  w.IsGen ∧ ∃ σ : LB.Sec (LB.LinComb U.LG.L (K := Fin 1) (fun _ => 𝟙 G.left) (fun _ => ((1 : ℕ) : ℤ))),
    ∀ (Z : Scheme.{0}) (r : Z ⟶ (TFK (R := R) F ⊗ (Over.pullback (jK R)).obj G).left) (z : Z) (JA) (JG),
      Good A.L z JA → Good U.LG.L z JG →
      sval σ (r ≫ (snd (TFK (R := R) F) ((Over.pullback (jK R)).obj G)).left ≫ pullback.fst G.hom (jK R)) z JG =
        (gw w (r ≫ (snd (TFK (R := R) F) ((Over.pullback (jK R)).obj G)).left) z
          (JG ((r ≫ (snd (TFK (R := R) F) ((Over.pullback (jK R)).obj G)).left ≫ pullback.fst G.hom (jK R)) ≫ 𝟙 _))
          (fun _ => JA ((r ≫ (U.genF F).left) ≫ (snd (TFK (R := R) F) A.A).left))).val *
          GlobalTheory.UT.sA th (r ≫ (U.genF F).left) z JA
example {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I}
    {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G]
    (U : UnifPre I D A G) {F : Type} [Field F] [Algebra (FractionRing R) F] (w : GlobalTheory.UT.W0 U) (hw : w.IsGen) :
    IntTh U (F := F) w ⟨fun _ => 0, fun _ _ => by simp⟩ := by
  refine ⟨hw, ⟨fun _ => 0, fun _ _ => by simp⟩, fun Z r z JA JG hA hG => ?_⟩
  have g0 : ∀ {X Y : Scheme.{0}} (f : Y ⟶ X) (y : Y) (V : X.Opens), gs f y V 0 = 0 := fun f y V => by
    unfold gs
    split_ifs
    · rw [map_zero, map_zero]
    · rfl
  exact (g0 _ _ _).trans ((congrArg (_ * ·) (g0 _ _ _)).trans (mul_zero _)).symm
end GlobalTheory.EtaVal


