-- Prove2me | Definitions.hex_5c.hex_d5.Def_Formalism_AdmissibleDesigns_HigherColumnInvariantsBound
-- name    : Formalism_AdmissibleDesigns_HigherColumnInvariantsBound
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-02T18:36:13.442796+00:00
-- url     : https://prove2.me/theorems/5cd50b2c-4ad1-587b-a613-a235a2d6acdc
-- title:
--   Higher Column Invariants Bound
-- statement:
--   Definitions and structural lemmas for Higher Column Invariants Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/HigherColumnInvariantsBound.lean

import Definitions.hex_90.hex_e4.Def_Formalism_AdmissibleDesigns_NonemptyPl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Formalism.BasicNotions Classical
namespace Formalism.MainNotions.N.K
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Formalism.MainNotions Formalism.MainNotions.N
section Arith
def qU (e : ℕ) (x : ℕ∞) : ℚ := (x.toNat : ℚ) / e
end Arith
section Rec
variable {D : D7} (i : D.nd.Loc) (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i)
  (dc : TruncatedSeriesCountingIdentities.Decl D i)
open Formalism.MainNotions.N.Glob Formalism.BasicNotions.Loc
def eON : ℕ∞ := Module.length (D.nd.O i) (D.nd.O i ⧸ Ideal.span {((D.nd.l i : ℕ) : D.nd.O i)})
def jN (n : ℕ) : ℕ :=
  if h : plOf i dc n ∈ placesOver D.host.E (D.nd.l i) then Br.jW D.loc D.nbr i (plOf i dc n) h ρ π else 0
def e'N (e' : HeightOneSpectrum (𝓞 D.host.E) → ℕ) (n : ℕ) : ℕ := e' (plOf i dc n)
def sN : ℕ∞ := Module.length (D.nd.O i) ↥(Br.selPi D.loc D.nbr i ρ π)
def ShaN (e : ℕ) : ℕ∞ := eON i * Formalism.GaloisCohomology.shaLen (D.nd.ldat (D.nd.l i)) (e : ℤ)
def twistInvariantsLength (w : HeightOneSpectrum (𝓞 D.host.E)) : ℕ∞ :=
  Module.length (D.nd.O i) ↥(Representation.invariants ((Br.WKO i ρ π).comp (decS D.nd w)))
def invLen (w : HeightOneSpectrum (𝓞 D.host.E)) (e : ℕ) : ℕ∞ :=
  Module.length (D.nd.O i) ↥(Representation.invariants ((KOtw D.nd i (e : ℤ)).comp (decS D.nd w)))
def invariantsLengthSup : ℕ∞ := (dc.col ×ˢ Finset.Ioo 0 D.R.t).sup fun p => invLen i p.1 p.2
def zetaN (n : ℕ) : D.nd.O i := D.nd.zeta i (plOf i dc n)
def LeTwistInvariantsAtColumns (h0d : ℕ → ℕ∞) : Prop := ∀ n ∈ colsN i dc, h0d n ≤ twistInvariantsLength i ρ π (plOf i dc n)
def TieRow (rowLen : ℕ → ℕ∞) (lenRow : HeightOneSpectrum (𝓞 D.host.E) → ℚ) : Prop :=
  ∀ n ∈ rowsN i dc, rowLen n ≠ ⊤ ∧ ((rowLen n).toNat : ℚ) ≤ ((eON i).toNat : ℚ) * lenRow (plOf i dc n)
def FiniteTwistInvariants : Prop := ∀ w ∈ dc.col, twistInvariantsLength i ρ π w < ⊤
def FiniteCharacterInvariants : Prop := ∀ w ∈ dc.col, ∀ e ∈ Finset.Ioo 0 D.R.t, invLen i w e < ⊤
def ZetaNe : Prop := ∀ v ∈ D.nd.Q i, D.nd.zeta i v ≠ 1
end Rec
section Sel
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology Finset
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {A T' G : Type} [Ring A] [Algebra O A] [CommRing T'] [Algebra T' A] [Group G] [TopologicalSpace G]
def selRho (M : Type) [AddCommGroup M] [Module A M] [Module O M] [SMulCommClass A O M]
    (r : G →* A) (χ : G →* T'ˣ) {ι : Type} [Fintype ι] [DecidableEq ι]
    (colIdx : ι → ℕ) (D : ℕ → Subgroup G) (what₂ : Finset ℕ)
    (F : ∀ w, Submodule O (H1z (resRep (uRep O (M := M) r χ) (D w))))
    {Vo : Type} (Io : Vo → Subgroup G) : Submodule O (H1z (uRep O (M := M) r χ)) :=
  (lcH1 (uRep O (M := M) r χ) ⊓ ⨅ v, unrH1 (uRep O (M := M) r χ) (Io v)) ⊓
    ⨅ w ∈ what₂ ∪ univ.image colIdx, (F w).comap (resH1 (uRep O (M := M) r χ) (D w))
def selChi (M : Type) [AddCommGroup M] [Module A M] [Module O M] [SMulCommClass A O M]
    (r : G →* A) (χ : G →* T'ˣ) {ι : Type} [Fintype ι] [DecidableEq ι]
    (colIdx : ι → ℕ) (D : ℕ → Subgroup G) (what₂ qs : Finset ℕ)
    (F : ∀ w, Submodule O (H1z (resRep (uRep O (M := M) r χ) (D w))))
    {Vo VS : Type} (Io : Vo → Subgroup G) (IS : VS → Subgroup G) : Submodule O (H1z (uRep O (M := M) r χ)) :=
  (lcH1 (uRep O (M := M) r χ) ⊓ (⨅ v, unrH1 (uRep O (M := M) r χ) (Io v)) ⊓
      ⨅ v, unrH1 (uRep O (M := M) r χ) (IS v)) ⊓
    ⨅ w ∈ what₂ ∪ qs ∪ univ.image colIdx, (F w).comap (resH1 (uRep O (M := M) r χ) (D w))
def InjTie {H H' : Type} [AddCommGroup H] [Module O H] [AddCommGroup H'] [Module O H']
    (S : Submodule O H) (S' : Submodule O H') : Prop :=
  ∃ f : ↥S →ₗ[O] ↥S', Function.Injective f
end Sel
section SelRec
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology
variable {D : D7} (i : D.nd.Loc) (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i)
  {A T' G : Type} [Ring A] [Algebra (D.nd.O i) A] [CommRing T'] [Algebra T' A] [Group G] [TopologicalSpace G]
def TieSel1 (M : Type) [AddCommGroup M] [Module A M] [Module (D.nd.O i) M] [SMulCommClass A (D.nd.O i) M]
    (r : G →* A) (χ : G →* T'ˣ) {ι : Type} [Fintype ι] [DecidableEq ι]
    (colIdx : ι → ℕ) (Dw : ℕ → Subgroup G) (what₂ : Finset ℕ)
    (F : ∀ w, Submodule (D.nd.O i) (H1z (resRep (uRep (D.nd.O i) (M := M) r χ) (Dw w))))
    {Vo : Type} (Io : Vo → Subgroup G) : Prop :=
  InjTie (selRho M r χ colIdx Dw what₂ F Io) (Br.selPi D.loc D.nbr i ρ π)
def TieSel2 (M : Type) [AddCommGroup M] [Module A M] [Module (D.nd.O i) M] [SMulCommClass A (D.nd.O i) M]
    (r : G →* A) (χ : G →* T'ˣ) {ι : Type} [Fintype ι] [DecidableEq ι]
    (colIdx : ι → ℕ) (Dw : ℕ → Subgroup G) (what₂ qs : Finset ℕ)
    (F : ∀ w, Submodule (D.nd.O i) (H1z (resRep (uRep (D.nd.O i) (M := M) r χ) (Dw w))))
    {Vo VS : Type} (Io : Vo → Subgroup G) (IS : VS → Subgroup G) (c : ℕ) : Prop :=
  Module.length (D.nd.O i) ↥(selChi M r χ colIdx Dw what₂ qs F Io IS) ≤ ShaN i (c - 1)
end SelRec
section N9Rec
variable {D : D7} (i : D.nd.Loc) (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i)
  (dc : TruncatedSeriesCountingIdentities.Decl D i)
open Formalism.MainNotions.N.Glob Formalism.BasicNotions.Loc
end N9Rec
section N9Main
variable {D : D7} (i : D.nd.Loc) (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i)
  (dc : TruncatedSeriesCountingIdentities.Decl D i)
open Formalism.MainNotions.N.Glob Formalism.BasicNotions.Loc
end N9Main
section N9Cor
variable {D : D7} (i : D.nd.Loc) (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i)
  (dc : TruncatedSeriesCountingIdentities.Decl D i)
open Formalism.MainNotions.N.Glob Formalism.BasicNotions.Loc
def SelmerLengthInequality (lenRow : HeightOneSpectrum (𝓞 D.host.E) → ℚ) (e' : HeightOneSpectrum (𝓞 D.host.E) → ℕ)
    (cB : ℕ) : Prop :=
  ∃ (rowLen h0d : ℕ → ℕ∞) (vδ : ℕ∞) (Nn : ℕ),
    vδ = eON i * ((∑ k ∈ Finset.Ioo 0 D.R.t, (D.nd.s0 i + padicValNat (D.nd.l i) k) : ℕ) : ℕ∞) ∧
    Nn = D.R.r ∧
    Module.length (D.nd.O i) (D.nd.O i ⧸ ccAt (D.nd.T i) (D.nd.Z i) π) ≤
      ∑ w ∈ rowsN i dc, rowLen w +
        ∑ w ∈ Finset.univ.image (colIdx i dc), (eON i * (e'N i dc e' w : ℕ∞) +
          (jN i ρ π dc w : ℕ∞) * (eON i * (e'N i dc e' w : ℕ∞) + vδ) + 2 * vδ + h0d w) + sN i ρ π +
        ∑ e ∈ Finset.Ioo 0 D.R.t, ShaN i e +
        eON i * (padicValNat (D.nd.l i) (classNumber D.host.E) : ℕ∞) +
        (D.R.t : ℕ∞) * eON i * (cB : ℕ∞) * ∑ w ∈ rowsN i dc, ((ReciprocityTheory.Gal.locDeg (plOf i dc w) : ℕ∞) + 2) +
        4 * ((Nn : ℕ∞) + D.R.t) * (((Finset.univ.image (colIdx i dc)).card : ℕ∞) + 1) * vδ +
        (D.R.t : ℕ∞) * ((Finset.univ.image (colIdx i dc)).card : ℕ∞) * invariantsLengthSup i dc +
        (D.R.t : ℕ∞) * ∑ w ∈ qsN i dc, IsDiscreteValuationRing.addVal (D.nd.O i) (zetaN i dc w - 1) ∧
    TieRow i dc rowLen lenRow ∧ LeTwistInvariantsAtColumns i ρ π dc h0d
end N9Cor
end Formalism.MainNotions.N.K
end


