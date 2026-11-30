-- Prove2me | Definitions.hex_44.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BaseSizes
-- name    : Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BaseSizes
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T07:05:07.018032+00:00
-- url     : https://prove2.me/theorems/44aa583c-ce4a-48e6-87be-b6230dabb5d8
-- title:
--   Base Sizes
-- statement:
--   Definitions and structural lemmas for Base Sizes, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/BaseSizes.lean

import Mathlib
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
open scoped ENNReal
namespace GlobalTheory.IndefiniteRowSideFullHecke.BaseSizes
def nlen (O : Type) [CommRing O] (l : ℕ) (M : Type) [AddCommGroup M] [Module O M] : ℝ≥0∞ :=
  ((Module.length O M : ℕ∞) : ℝ≥0∞) / ((Module.length O (O ⧸ Ideal.span {(l : O)}) : ℕ∞) : ℝ≥0∞)
def vO (O : Type) [CommRing O] (l : ℕ) (x : O) : ℝ≥0∞ := nlen O l (O ⧸ Ideal.span {x})
section Exc
variable {D : D7} (L : SizeData₂ D)
def sgPlus : ℤ := ⌊2 * L.sc.b / LevelStarExponents.lStar L⌋
def baseSizes : Set ℝ :=
  {W | W = L.sc.b ∨ W = L.sc.w'' D.R.n ∨
    ∃ t : D.host.TT, W = (L.bT t : ℝ) + ((⌊L.sc.b' / L.sc.x⌋ : ℤ) : ℝ)}
def window (W : ℝ) : Set ℤ :=
  {n | W + (-L.etaSz - 2 * (sgPlus L : ℝ) - 3) ≤ (n : ℝ) ∧
    (n : ℝ) ≤ W + (L.Sc + L.etaSz + L.etaSz + 2 * (sgPlus L : ℝ) + 4)}
def Exc : Set ℕ :=
  {l | l.Prime ∧ LevelStarExponents.lStar L < (l : ℝ) ∧ ∃ W ∈ baseSizes L, ∃ n ∈ window L W, (l : ℤ) ∣ n}
end Exc
section HidaSetting
variable (D : D7) (i : D.nd.Loc)
def liftIx : Fin D.R.m := ⟨D.nd.j i - 1, by have := D.nd.j_range i; omega⟩
def param (ρ : D.what₂.Tau) : Multiset ℚ :=
  (Finset.univ : Finset (Fin (D.R.k - 1))).val.map (fun a => (D.hc ρ).v a) +
  (Finset.univ : Finset (Fin D.R.m)).val.map (fun a => -(D.hc ρ).b a) +
  (Finset.Icc 1 D.R.t).val.map
    (fun c : ℕ => -(D.hc ρ).e (liftIx D i) + ((D.R.t : ℚ) + 1) / 2 - (c : ℚ))
def embSide (ρ : D.what₂.Tau) (s : Bool) : D.host.E →+* ℂ :=
  if s then D.host.emb ((D.eTau ρ : D.R.Psi) : D.R.GG)
  else ComplexEmbedding.conjugate (D.host.emb ((D.eTau ρ : D.R.Psi) : D.R.GG))
def WeightTie : Prop :=
  ∃ s : Bool, ∀ ρ : D.what₂.Tau, ∃ c : ℚ,
    D.naut.infWt i (embSide D ρ s) = (param D i ρ).map (fun p => ((p + c : ℚ) : ℂ)) ∧
    D.naut.infWt i (embSide D ρ (!s)) = (param D i ρ).map (fun p => ((-(p + c) : ℚ) : ℂ))
def IsRankRPart (rπ : GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)) (ρ : GE D.nd →* GL (Fin D.R.r) (D.nd.O i)) : Prop :=
  Continuous (fun g => ((ρ g : GL (Fin D.R.r) (D.nd.O i)) : Matrix (Fin D.R.r) (Fin D.R.r) (D.nd.O i))) ∧
  ∃ e : (Fin D.R.nV → KK D.nd i) ≃ₗ[KK D.nd i] ((Fin D.R.r → KK D.nd i) × (Fin D.R.t → KK D.nd i)),
    ∀ (g : GE D.nd) (u : Fin D.R.nV → KK D.nd i),
      e ((((rπ g : GL (Fin D.R.nV) (D.nd.O i)) : Matrix (Fin D.R.nV) (Fin D.R.nV) (D.nd.O i)).map
          (toK D.nd i)).mulVec u) =
        ((((ρ g : GL (Fin D.R.r) (D.nd.O i)) : Matrix (Fin D.R.r) (Fin D.R.r) (D.nd.O i)).map
            (toK D.nd i)).mulVec (e u).1,
          fun c : Fin D.R.t =>
            toK D.nd i ((D.nd.chi i ((c : ℕ) + 1) g : (D.nd.O i)ˣ) : D.nd.O i) * (e u).2 c)
def vCC (π : D.nd.X i) : ℝ≥0∞ :=
  ⨅ f ∈ D.nd.cc i, vO (D.nd.O i) (D.nd.l i) (((f : D.nd.T i) : D.nd.X i → D.nd.O i) π)
def sPi (π : D.nd.X i) (ρ : GE D.nd →* GL (Fin D.R.r) (D.nd.O i)) : ℝ≥0∞ :=
  nlen (D.nd.O i) (D.nd.l i) ↥(Br.selPi D.loc D.nbr i (fun _ => ρ) π)
def shaSum : ℝ≥0∞ :=
  ∑ e ∈ Finset.Ioo 0 D.R.t, ((Formalism.GaloisCohomology.shaLen (D.nd.ldat (D.nd.l i)) (e : ℤ) : ℕ∞) : ℝ≥0∞)
def vClass : ℝ≥0∞ := (padicValNat (D.nd.l i) (NumberField.classNumber D.host.E) : ℝ≥0∞)
def zetaP (P : HeightOneSpectrum (𝓞 D.host.E)) : D.nd.O i :=
  ((D.ntw.psiL i (D.nd.gam0 i P) : (D.nd.O i)ˣ) : D.nd.O i)
def epsQ : ℝ≥0∞ :=
  (D.R.t : ℝ≥0∞) * ∑ P ∈ D.nd.Q i, vO (D.nd.O i) (D.nd.l i) (zetaP D i P - 1)
end HidaSetting
def CongBound_at (D : D7) (L : SizeData₂ D) : Prop :=
  ∀ i : D.nd.Loc,
    LevelStarExponents.lStar L < (D.nd.l i : ℝ) → (∀ k, D.nd.l i ≠ D.host.g k) → D.nd.l i ∉ Exc L →
    WeightTie D i → HG D.nd D.naut i →
    ∀ r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)), GoodR D.nd i r →
    ∀ π ∈ D.nd.Z i, ∀ ρ : GE D.nd →* GL (Fin D.R.r) (D.nd.O i), IsRankRPart D i (r π) ρ →
      vCC D i π ≤ sPi D i π ρ + shaSum D i + vClass D i + epsQ D i
def CongBoundF {eps : ℝ} (Fm : FamP eps) : Prop :=
  ∃ x0 : ℝ, ∀ x ≥ x0, ∀ a : Fm.Ix x, CongBound_at (Fm.D x a) (Fm.L x a)
def CongBound (𝒞 : FamClass) : Prop := Closed 𝒞 (fun Fm _ => CongBoundF Fm)
end GlobalTheory.IndefiniteRowSideFullHecke.BaseSizes
end


