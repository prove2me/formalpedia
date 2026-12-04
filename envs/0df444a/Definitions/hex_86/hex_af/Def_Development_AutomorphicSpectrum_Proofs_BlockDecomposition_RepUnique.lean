-- Prove2me | Definitions.hex_86.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RepUnique
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RepUnique
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T17:47:46.313163+00:00
-- url     : https://prove2.me/theorems/86af4e62-e9ec-5afa-9c53-696556d38d4a
-- title:
--   Rep Unique
-- statement:
--   Definitions and structural lemmas for Rep Unique, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RepUnique.lean

import Mathlib
import Definitions.hex_c5.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_LocDefs
import Definitions.hex_01.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_GlobSerreSt
import Definitions.hex_c0.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DFormMem
import Definitions.hex_c5.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormAlternating
import Definitions.hex_d2.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrameFormRespectsFiltration
import Definitions.hex_e2.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrameFormCoboundaryRelation
import Definitions.hex_82.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SheafFiltrationProperty
import Definitions.hex_57.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartIsGood
import Definitions.hex_87.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartDividedPowersGradedConstant
import Definitions.hex_cb.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsChartFromCoordinates
import Theorems.hex_59.hex_ef.Thm_CrystallineSemistableComparison_Pb_ks_in

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory.CatH (face toLast)
noncomputable section
namespace GlobalTheory.CompanionTheory.ConeLocal
section Rep
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {A : C ⥤ CommAlgCat.{0} R}
end Rep
end GlobalTheory.CompanionTheory.ConeLocal
noncomputable section
namespace GlobalTheory.CompanionTheory.ConeLocal
section Res
variable {b : Base} {L : b.Fun}
def resQ {Q Q' : ObjectProperty (Thick L)} (h : Q' ≤ Q) {k : ℕ} (f : CH.Cn (CH.modF (sP Q).A) k) :
    CH.Cn (CH.modF (sP Q').A) k :=
  fun s => f (s ⋙ ObjectProperty.ιOfLE h)
end Res
section Frames
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {Φ : PDF R C}
def Taylor (Fil : ℤ → IdF Φ.A) {d : ℕ} (E : Frame Φ d) (p : Fin d → Φ.A.obj E.D → Φ.A.obj E.D) : Prop :=
  ∀ (T : C) (u v : E.D ⟶ T) (x : Φ.A.obj E.D),
    (Φ.A.map u).hom x - (Φ.A.map v).hom x - ∑ k, E.τ k v u * (Φ.A.map v).hom (p k x) ∈ (Fil 2).S T
def sgn {m d : ℕ} (I : Idx m d) (J : Fin m → Fin d) : ℤ :=
  ∑ π : Equiv.Perm (Fin m), if J = I.1 ∘ π then (Equiv.Perm.sign π : ℤ) else 0
end Frames
section Loc
variable {K : Type} [CommRing K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K))
def IsLoc (s : ℕ) {W : X.Opens} {d : ℕ} (t : Fin d → Γ(X, W)) (E : Frame (sP (KS q s {W})) d)
    (ε : Γ(X, W) ≃+* (sP (KS q s {W})).A.obj E.D) : Prop :=
  E.GrConst (sFil (KS q s {W})) ∧
  (∀ x, x ∈ (sFil (KS q s {W}) 1).S E.D → x = 0) ∧
  (∀ a : K, ε (strV q W a) = algebraMap K ((sP (KS q s {W})).A.obj E.D) a) ∧
  (∀ (T : (KS q s {W}).FullSubcategory) (u : E.D ⟶ T) (g : Γ(X, W)),
    ev T.obj (ks_in q s W _ T.property) g = Ideal.Quotient.mk T.obj.J (((sP (KS q s {W})).A.map u).hom (ε g))) ∧
  ∀ (i : Fin d) {T : (KS q s {W}).FullSubcategory} (u v : E.D ⟶ T),
    E.τ i u v = ((sP (KS q s {W})).A.map v).hom (ε (t i)) - ((sP (KS q s {W})).A.map u).hom (ε (t i))
end Loc
end GlobalTheory.CompanionTheory.ConeLocal


