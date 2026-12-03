-- Prove2me | Definitions.hex_9b.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_GmCharPow
-- name    : Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_GmCharPow
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T07:52:33.873349+00:00
-- url     : https://prove2.me/theorems/9b7ed21f-727b-5b11-8c2b-ef3c078a2cde
-- title:
--   Gm Char Pow
-- statement:
--   Definitions and structural lemmas for Gm Char Pow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/GmCharPow.lean

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_46.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadraticAlgebraValuation
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_f8.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_RatioTrans
import Definitions.hex_73.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBoxMaps
import Definitions.hex_23.hex_23.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IsPowGrpBaseChange
import Definitions.hex_f7.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IsMonHomOfComm
import Definitions.hex_89.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_PowExt
import Definitions.hex_1e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsIsPowGrpSplitTorus
import Definitions.hex_3c.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGrpPullbackThick
import Definitions.hex_a3.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GtCoordCompatOfPow
import Theorems.hex_a3.hex_71.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_O__comp_24bcd133e28a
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
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
namespace GlobalTheory.PowTorusCoord
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.TorusCoordPull GlobalTheory.PowLevelCompat GlobalTheory.SplitTorusPow
section Char
variable {S : Scheme.{0}} {X X' : Type} [AddCommGroup X] [AddCommGroup X']
end Char
section Pow
variable {R : Type} [CommRing R] [IsDomain R] {j : ℕ} {D D' : DegPre R} (pD : IsPowDeg D' D j)
theorem cPoint_proj (T : Over (Spec (CommRingCat.of R))) (χ : D'.X) (i : Fin j) :
    cP D' T χ ≫ pD.pw.pr i = cP D T (pD.xe χ i) := by
  rw [cP, cP, Category.assoc, pD.c_pr]
variable {T T' : Over (Spec (CommRingCat.of R))} (p : T ⟶ D.P.A) (p' : T' ⟶ D'.P.A) (ρ : Fin j → (T' ⟶ T))
  (hp : ∀ i, p' ≫ pD.pw.pr i = ρ i ≫ p)
include hp in
theorem Oφ_proj (x : D'.X) (i : Fin j) (κ : Fin 4) :
    D'.Oφ p' x κ ≫ (pD.pw.pr i).left = (ρ i).left ≫ D.Oφ p (pD.xe x i) κ := by
  haveI := pD.pw.hom i
  refine Eq.trans ?_ (WeightPf.Oφ_comp (ρ i) p (pD.xe x i) κ).symm
  rw [← hp]
  fin_cases κ
  · refine congrArg (fun q : T' ⟶ D.P.A => q.left)
      (?_ : (p' * cP D' _ x) ≫ pD.pw.pr i = (p' ≫ pD.pw.pr i) * cP D _ (pD.xe x i))
    rw [MonObj.mul_comp, cPoint_proj]
  · exact congrArg (fun q : T' ⟶ D.P.A => q.left) (cPoint_proj pD _ x i)
  · rfl
  · exact congrArg (fun q : T' ⟶ D.P.A => q.left) (MonObj.one_comp (pD.pw.pr i))
def omg {Z : Scheme.{0}} (y : Z) (J : (Z ⟶ D.P.A.left) → D.P.L.ι) (J' : (Z ⟶ D'.P.A.left) → D'.P.L.ι)
    (ψ : Z ⟶ D'.P.A.left) : (Z.presheaf.stalk y)ˣ :=
  bw pD.w ψ y (fun i => J (ψ ≫ (pD.pw.pr i).left)) (J' ψ)
def BoxMaps (x : D'.X) (a : LB.Gen (LB.LinComb D'.P.L (D'.Oφ p' x) Oinvε))
    (t : ∀ i, LB.Gen (LB.LinComb D.P.L (D.Oφ p (pD.xe x i)) Oinvε)) : Prop :=
  LB.Gen.Maps (LB.linCombIso pD.w _ Oinvε) a (GeneratorPullback.boxGen D.P.L (fun i => (pD.pw.pr i).left) _ Oinvε
    (fun i => GeneratorPullback.pullAlong D.P.L (pD.pw.pr i).left (ρ i).left _ Oinvε _ (Oφ_proj pD p p' ρ hp x i) (t i)))
end Pow
section Clauses
variable {R : Type} [CommRing R] [IsDomain R] {j : ℕ} {D D' : DegPre R} (pD : IsPowDeg D' D j)
  {S : Scheme.{0}} {s : S ⟶ Spec (CommRingCat.of R)} {G G' : Over S} [GrpObj G] [GrpObj G']
  (p : (Over.map s).obj G ⟶ D.P.A) (p' : (Over.map s).obj G' ⟶ D'.P.A) (σ : Fin j → (G' ⟶ G))
  (hσ : ∀ i, IsMonHom (σ i)) (hp : ∀ i, p' ≫ pD.pw.pr i = (Over.map s).map (σ i) ≫ p) {χ : D'.X}
  {a : LB.Gen (LB.LinComb D'.P.L (D'.Oφ p' χ) Oinvε)}
  {t : ∀ i, LB.Gen (LB.LinComb D.P.L (D.Oφ p (pD.xe χ i)) Oinvε)}
  (H : BoxMaps pD p p' (fun i => (Over.map s).map (σ i)) hp χ a t)
end Clauses
end GlobalTheory.PowTorusCoord


