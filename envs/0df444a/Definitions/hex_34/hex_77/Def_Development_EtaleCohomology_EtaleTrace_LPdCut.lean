-- Prove2me | Definitions.hex_34.hex_77.Def_Development_EtaleCohomology_EtaleTrace_LPdCut
-- name    : Development_EtaleCohomology_EtaleTrace_LPdCut
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T19:30:24.152042+00:00
-- url     : https://prove2.me/theorems/3477b137-3f76-5369-bda5-56befdd09074
-- title:
--   LPd Cut
-- statement:
--   Definitions and structural lemmas for LPd Cut, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/LPdCut.lean

import Definitions.hex_70.hex_a1.Def_Development_EtaleCohomology_EtaleTrace_LadicH0LocallyConstant
import Definitions.hex_ef.hex_35.Def_Development_EtaleCohomology_KummerTheory_InjSlice
import Definitions.hex_d4.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwistPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
attribute [local instance] MvPolynomial.gradedAlgebra
namespace LateralTheory.EtaleTrace.LPdCut
def Dp (k : Type) [Field k] (N : ℕ) (i : Fin (N + 1)) : (PN k N).Opens :=
  Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k) (MvPolynomial.X i)
def Std (k : Type) [Field k] (N : ℕ) : (PN k N).Opens := ⨆ j : Fin N, Dp k N j.succ
def ZariskiLocallyAffineLine {U Y : Scheme.{0}} (f : U ⟶ Y) : Prop := ∀ y : Y, ∃ (A : Type) (_ : CommRing A)
  (j : Spec (CommRingCat.of A) ⟶ Y) (j' : Spec (CommRingCat.of (Polynomial A)) ⟶ U), IsOpenImmersion j ∧ y ∈ Set.range j ∧
    IsPullback j' (Spec.map (CommRingCat.ofHom (Polynomial.C : A →+* Polynomial A))) f j
def LChart : Prop := ∀ (k : Type) [Field k] (N : ℕ) (i : Fin (N + 1)),
  ∃ j : Spec (CommRingCat.of (MvPolynomial (Fin N) k)) ⟶ PN k N, IsOpenImmersion j ∧
    j ≫ PNto k N = Spec.map (CommRingCat.ofHom (MvPolynomial.C : k →+* MvPolynomial (Fin N) k)) ∧
    Set.range j = (Dp k N i : Set (PN k N))
def LProper : Prop := ∀ (k : Type) [Field k] (N : ℕ), IsProper (PNto k N)
def LSmooth : Prop := ∀ (k : Type) [Field k] (N : ℕ), SmoothOfRelativeDimension N (PNto k N)
def LIntegral : Prop := ∀ (k : Type) [Field k] (N : ℕ), IsIntegral (PN k N)
def LMove : Prop := ∀ (k : Type) [Field k] (N : ℕ) (t : Pt (PNto k N)),
  ∃ g : PN k N ⟶ PN k N, IsIso g ∧ ((g ⁻¹ᵁ Std k N : (PN k N).Opens) : Set (PN k N)) = (Set.range t.1)ᶜ
def LProjn : Prop := ∀ (k : Type) [Field k] (e : ℕ), ∃ f : (Std k (e + 1)).toScheme ⟶ PN k e, ZariskiLocallyAffineLine f
def AffineLineTwistInvariance : Prop := B3 → C4 → ∀ (q : ℕ) [NeZero q] {U Y : Scheme.{0}} (f : U ⟶ Y), ZariskiLocallyAffineLine f → IsUnit (q : Γ(Y, ⊤)) →
  ∀ i : ℤ, Eqv _ (sch.map f) (tw q i)
def LEmpty : Prop := A5 → A9 → ∀ (R : Type) [CommRing R] (X : Scheme.{0}), IsEmpty X → ∀ (F : Shv R) (n : ℤ),
  Subsingleton (H R (sch.obj X) F n)
def LLoc : Prop := Base → ∀ (R : Type) [CommRing R] (X : Scheme.{0}) (F G : Shv R)
  (e : ∀ U : Scheme.{0}, (U ⟶ X) → (Sec F U ≃ₗ[ULift.{1} R] Sec G U)),
  (∀ {V U : Scheme.{0}} (g : V ⟶ U) (x : U ⟶ X) (s : Sec F U), e V (g ≫ x) (Sec.res g s) = Sec.res g (e U x s)) →
  ∀ n : ℤ, Nonempty (H R (sch.obj X) F n ≃+ H R (sch.obj X) G n)
def LLim : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Spc) (n i : ℤ), (∀ j, Nonempty (Ht (l ^ j) E n i ≃+ ZMod (l ^ j))) →
  (∀ j, Function.Surjective (red (l ^ (j + 1)) (l ^ j) E n i)) → Nontrivial (HQ l E n i)
end LateralTheory.EtaleTrace.LPdCut
end


