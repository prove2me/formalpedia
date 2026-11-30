-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.ZLat.GlobalTheory.CompanionTheory.Ar.Flat.ZLat.finite_and_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:31:34.544231+00:00
-- url     : https://prove2.me/submissions/d7a84cd8-d363-4f6f-861a-a0db6384842a

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_98.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkSpecializes
import Definitions.hex_12.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkClosedPointToGermTop
import Definitions.hex_81.hex_50.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenPtSpecializesOfSpecializes
import Definitions.hex_ff.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemRegAtOfCodimOne
import Definitions.hex_6a.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DvrOrderExistsUnitEqUnitMulZpowIff
import Definitions.hex_aa.hex_92.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SurjectiveOfDualHomomorphismKernelKilled
import Definitions.hex_f1.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsMaxRatioCleared
import Definitions.hex_be.hex_08.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_NormalNoethLocalDimOneIsDVR
import Definitions.hex_13.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsRegularSectionGenerator
import Theorems.hex_1e.hex_66.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ZUnit_inv
import Theorems.hex_12.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_Flat_cpt_open_integral
import Theorems.hex_a4.hex_fd.Thm_GlobalTheory_CompanionTheory_Ar_Flat_finite_codim_one_zero_set_and_exists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.ZLat
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
open GlobalTheory.CompanionTheory.Ar.Flat.ZLat.GlobalTheory GlobalTheory.CompanionTheory.Ar.Flat.ZLat.GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar.Flat.ZLat.GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat.ZLat.GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.ZLat.GlobalTheory.CompanionTheory.Ar.Flat.ZLat
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
namespace GlobalTheory.CompanionTheory.Ar.Flat.ZLat.GlobalTheory.CompanionTheory.Ar.Flat.ZLat
theorem _root_.solution [IsLocallyNoetherian X] [CompactSpace X] (h : IsCptGen ξ) {R : Type} [CommRing R]
    (s : X ⟶ Spec (CommRingCat.of R)) (o : R) (ho : o ∉ (s (genPt ξ)).asIdeal) :
    {p : Cpt ξ | o ∈ (s p.1).asIdeal ∧ ringKrullDim (X.presheaf.stalk p.1) = 1}.Finite ∧
    ∀ q : Cpt ξ, o ∈ (s q.1).asIdeal →
      ∃ p : Cpt ξ, o ∈ (s p.1).asIdeal ∧ ringKrullDim (X.presheaf.stalk p.1) = 1 := by
  obtain ⟨U, hU, hcl, hint⟩ := GlobalTheory.CompanionTheory.Ar.Flat.cpt_open_integral X Ω ξ h
  haveI := hint
  haveI : CompactSpace U := isCompact_iff_compactSpace.mp hcl.isCompact
  haveI : IsNoetherian U.toScheme := { }
  let g : U.toScheme ⟶ Spec (CommRingCat.of R) := U.ι ≫ s
  let w : Γ(U.toScheme, ⊤) := (Scheme.Hom.app g ⊤).hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom o)
  have hb : ∀ x : U.toScheme, x ∉ U.toScheme.basicOpen w ↔ o ∈ (s x.1).asIdeal := by
    intro x
    have e := Scheme.preimage_basicOpen g ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom o)
    rw [basicOpen_eq_of_affine] at e
    have e1 : x ∈ U.toScheme.basicOpen w ↔ g x ∈ PrimeSpectrum.basicOpen o := by
      change x ∈ U.toScheme.basicOpen ((Scheme.Hom.app g ⊤).hom _) ↔ _
      rw [← e]
      rfl
    have hgx : g x = s x.1 := by simp [g]; rfl
    have e2 : s x.1 ∈ PrimeSpectrum.basicOpen o ↔ o ∉ (s x.1).asIdeal :=
      PrimeSpectrum.mem_basicOpen o (s x.1)
    rw [e1, hgx]
    exact (not_congr e2).trans not_not
  have hd : ∀ x : U.toScheme, ringKrullDim (U.toScheme.presheaf.stalk x) =
      ringKrullDim (X.presheaf.stalk x.1) := fun x =>
    ringKrullDim_eq_of_ringEquiv (Scheme.Opens.stalkIso U x).commRingCatIsoToRingEquiv
  have hw : w ≠ 0 := by
    intro e
    have h0 : (⟨genPt ξ, (hU _).2 specializes_rfl⟩ : U.toScheme) ∉ U.toScheme.basicOpen w := by
      rw [e, Scheme.basicOpen_zero]
      exact fun hh => (hh : False)
    exact ho ((hb _).1 h0)
  obtain ⟨hfin, hex⟩ := finite_codim_one_zero_set_and_exists U.toScheme w hw
  let f : Cpt ξ → U.toScheme := fun p => ⟨p.1, (hU p.1).2 p.2⟩
  refine ⟨?_, ?_⟩
  · refine (hfin.preimage (f := f) (fun a _ b _ e =>
      Subtype.ext (show a.1 = b.1 from congrArg (fun z : U.toScheme => (z.1 : X)) e))).subset ?_
    rintro p ⟨h1, h2⟩
    exact ⟨(hb _).2 h1, (hd _).trans h2⟩
  · intro q hq
    obtain ⟨x, hx, hx1, -⟩ := hex (f q) ((hb _).2 hq)
    exact ⟨⟨x.1, (hU _).1 x.2⟩, (hb x).1 hx, (hd x).symm.trans hx1⟩
end GlobalTheory.CompanionTheory.Ar.Flat.ZLat.GlobalTheory.CompanionTheory.Ar.Flat.ZLat
