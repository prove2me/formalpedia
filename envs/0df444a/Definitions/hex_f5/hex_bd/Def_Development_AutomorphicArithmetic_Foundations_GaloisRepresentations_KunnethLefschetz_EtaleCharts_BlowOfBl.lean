-- Prove2me | Definitions.hex_f5.hex_bd.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_BlowOfBl
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_BlowOfBl
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T20:17:53.325265+00:00
-- url     : https://prove2.me/theorems/f5bd7bf4-c683-5e13-bca1-3ad6663e6c95
-- title:
--   Blow Of Bl
-- statement:
--   Definitions and structural lemmas for Blow Of Bl, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/KunnethLefschetz/EtaleCharts/BlowOfBl.lean

import Mathlib
import Definitions.hex_d4.hex_d4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_FinCover
import Definitions.hex_ea.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_HodgeTateSurjectivePositiveDim
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_ee.hex_2c.Thm_GroundTheory_PAdicHodge_Moves_inv
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c
import Theorems.hex_f5.hex_6c.Thm_P2M_UpperTheory_Reformulated_B_MinpolyProductMap_map_minpoly_eq_prod__9725ff92c9ad
import Theorems.hex_53.hex_fa.Thm_P2M_UpperTheory_Reformulated_B_Qe30_transfer_of_comp_subtype__a00e7277f14f
import Theorems.hex_55.hex_d6.Thm_P2M_UpperTheory_Reformulated_B_Qp1_exists_limit_of_approx__0e8cc604b966
import Theorems.hex_37.hex_96.Thm_P2M_UpperTheory_Reformulated_B_RamificationLowerIndex_ramificationIndex_mul_lowerIndex_restrictNormalHom__56df8d42432e
import Theorems.hex_b2.hex_2c.Thm_P2M_UpperTheory_Reformulated_B_Ydb5_existsUnique_fixedPoint__f2868b5b329d
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry UpperTheory.Gal.DifferentialFormSections ReciprocityTheory.ChartRestriction.G.Geo.Tor CrystallineSemistableComparison CrystallineSemistableComparison.Onto
namespace UpperTheory.Gal.KunnethLefschetz.G
def LineEx : Prop := ∀ {Y T : Scheme.{0}} (j : T ⟶ Y) [IsClosedImmersion j],
  (∀ y : Y, ∃ (V : Y.Opens) (s : Γ(Y, V)), y ∈ V ∧ IsAffineOpen V ∧ s ∈ nonZeroDivisors Γ(Y, V) ∧ RingHom.ker (j.app V).hom = Ideal.span {s}) →
  ∃ (D : E.LineData Y) (f : ∀ {V : Scheme.{0}} (_ : V ⟶ D.Y), Γ(V, ⊤)),
    (∀ {V' V : Scheme.{0}} (g : V' ⟶ V) (a : V ⟶ D.Y), f (g ≫ a) = g.appTop.hom (f a)) ∧
    (∀ {V : Scheme.{0}} (a b : V ⟶ D.Y) (h : a ≫ D.f = b ≫ D.f), f a = (D.u a b h : Γ(V, ⊤)) * f b) ∧
    (∀ {V : Scheme.{0}} (a : V ⟶ D.Y), (∀ v : V, (a ≫ D.f) v ∉ Set.range j) → IsUnit (f a)) ∧ sSup (Pb.𝒱D D) = ⊤ ∧ Etale D.f ∧
    ∀ (V : Y.Opens) (s : Γ(Y, V)), IsAffineOpen V → s ∈ nonZeroDivisors Γ(Y, V) → RingHom.ker (j.app V).hom = Ideal.span {s} →
      ∃ σ : (V : Scheme.{0}) ⟶ D.Y, σ ≫ D.f = V.ι ∧ f σ = V.topIso.inv.hom s
def BlowOfBl : Prop := ∀ (R : Type) [CommRing R] [IsNoetherianRing R] {Z W : Sch R} (d : ℕ) [IsProper Z.hom]
  [SmoothOfRelativeDimension d Z.hom] (π : W ⟶ XX Z), IsBl π →
    ∃ D : E.LineData W.left, Etale D.f ∧ Nonempty (Blow (XX Z).hom (dg Z).left π.left D d)
def BlowBC : Prop := ∀ (K K' : Type) [CommRing K] [CommRing K'] (φ : K →+* K') {W Z Y W' Z' Y' : Scheme.{0}}
  (q : Z ⟶ Spec (CommRingCat.of K)) (i : W ⟶ Z) (π : Y ⟶ Z) (D : E.LineData Y) (d : ℕ) (q' : Z' ⟶ Spec (CommRingCat.of K'))
  (i' : W' ⟶ Z') (π' : Y' ⟶ Z') (a : Z' ⟶ Z) (b : W' ⟶ W) (c : Y' ⟶ Y),
  IsPullback a q' q (Spec.map (CommRingCat.ofHom φ)) → IsPullback b i' i a → IsPullback c π' π a →
    Nonempty (Blow q i π D d) → Nonempty (Blow q' i' π' (D.pb c) d)
def PresBC : Prop := ∀ {Y Z Y' Z' : Scheme.{0}} (π : Y ⟶ Z) (π' : Y' ⟶ Z') (a : Z' ⟶ Z) (c : Y' ⟶ Y), IsPullback c π' π a →
  ∀ (V : Z.Opens) (C : Y.Opens) (h : C ≤ π ⁻¹ᵁ V), IsAffineOpen V → IsAffineOpen C → IsAffineOpen (a ⁻¹ᵁ V) →
  ∀ (h' : c ⁻¹ᵁ C ≤ π' ⁻¹ᵁ (a ⁻¹ᵁ V)) (σ : Type) (u : σ → Γ(Y, C)) (S : Set (MvPolynomial σ Γ(Z, V))),
    Function.Surjective (MvPolynomial.eval₂Hom (π.appLE V C h).hom u) → RingHom.ker (MvPolynomial.eval₂Hom (π.appLE V C h).hom u) = Ideal.span S →
    IsAffineOpen (c ⁻¹ᵁ C) ∧ Function.Surjective (MvPolynomial.eval₂Hom (π'.appLE (a ⁻¹ᵁ V) (c ⁻¹ᵁ C) h').hom fun s => (c.app C).hom (u s)) ∧
      RingHom.ker (MvPolynomial.eval₂Hom (π'.appLE (a ⁻¹ᵁ V) (c ⁻¹ᵁ C) h').hom fun s => (c.app C).hom (u s)) =
        Ideal.span (MvPolynomial.map (a.app V).hom '' S)
def CoordBC : Prop := ∀ (K K' : Type) [CommRing K] [CommRing K'] (φ : K →+* K') {Z Z' : Scheme.{0}} (q : Z ⟶ Spec (CommRingCat.of K))
  (q' : Z' ⟶ Spec (CommRingCat.of K')) (a : Z' ⟶ Z), IsPullback a q' q (Spec.map (CommRingCat.ofHom φ)) → ∀ (V : Z.Opens), IsAffineOpen V →
  ∀ (σ : Type) (x : σ → Γ(Z, V)), (MvPolynomial.eval₂Hom (Pb.strV q V) x).Etale →
    IsAffineOpen (a ⁻¹ᵁ V) ∧ (MvPolynomial.eval₂Hom (Pb.strV q' (a ⁻¹ᵁ V)) fun s => (a.app V).hom (x s)).Etale
def OKDvr : Prop := ∀ (l : ℕ) [Fact l.Prime] (K : IntermediateField ℚ_[l] (PadicAlgCl l)) [FiniteDimensional ℚ_[l] K],
  IsNoetherianRing (OK l K)
def SmSst : Prop := ∀ (O : Type) [CommRing O] (ϖ : O) {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of O)) [Smooth p],
  GlobalTheory.Et.IsStrictlySemistable ϖ p
end UpperTheory.Gal.KunnethLefschetz.G


