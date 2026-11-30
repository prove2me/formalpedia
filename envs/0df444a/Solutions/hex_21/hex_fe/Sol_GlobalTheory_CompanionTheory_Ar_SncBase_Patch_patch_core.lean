-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.SncBase.Patch.patch_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:36:14.397464+00:00
-- url     : https://prove2.me/submissions/33c54483-bc2c-4de2-a6ea-ed44d4acc103

import Mathlib
import Definitions.hex_9b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSncPatchRat
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_34.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncChartOfSmoothCoords
import Definitions.hex_b8.hex_76.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIsLocalRingIsFractionRingStalk
import Definitions.hex_77.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncPatchAtEachComponent
import Theorems.hex_43.hex_64.Thm_GlobalTheory_CompanionTheory_Ar_SncBase_Patch_mem_asIdeal_iff
import Theorems.hex_c1.hex_c2.Thm_GlobalTheory_CompanionTheory_Ar_SncBase_Patch_specializes_fromSpec
import Theorems.hex_b7.hex_46.Thm_GlobalTheory_CompanionTheory_Ar_SncBase_Patch_coords_rat
import Theorems.hex_ae.hex_26.Thm_P2M_GlobalTheory_CompanionTheory_Ar_SncBase_Patch_smooth_secAlgebra__16e119edfc0b
import Theorems.hex_54.hex_fa.Thm_GlobalTheory_CompanionTheory_Ar_SncBase_Patch_isLocAt_of_point
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_45.hex_a1.Thm_GlobalTheory_CompanionTheory_Ar_SncRes_coords_of_formallyEtale
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncBase
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncBase GlobalTheory.CompanionTheory.Ar.SncBase.Patch
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
namespace GlobalTheory.CompanionTheory.Ar.SncBase.Patch
theorem _root_.solution {F : Type} [Field F] [NumberField F] {W : Scheme.{0}} (sW : W ⟶ Sp F) (e : ℕ) (T : Set W)
    [CharZero Ω] (ξ : Sp Ω ⟶ W) (hξ : IsCptGen ξ) (hsm : SmoothOfRelativeDimension e sW)
    (hreg : ∀ p q : Cpt ξ, regAt ξ p = regAt ξ q → p = q) {V : W.Opens} (hV : IsAffineOpen V)
    (z : Fin e → Γ(W, V)) (k : ℕ) (hk : k ≤ e) (hz : ReciprocityTheory.ChartRestriction.G.Geo.ResK.IsCoords sW V z)
    (hT : (V : Set W) ∩ T = {y | y ∈ V ∧ ∃ i : Fin e, (i : ℕ) < k ∧ y ∉ W.basicOpen (z i)})
    (g : Γ(W, V)) (hη : genPt ξ ∈ W.basicOpen g) (hinj : Function.Injective (ev ξ _ hη))
    (p' : Cpt ξ) (hp : p'.1 ∈ W.basicOpen g) :
    ∃ (A : Subalgebra ℚ Ω) (z : Fin e → A) (n : ℕ) (q : Ideal A),
      IsSncPatch (Set.range (regAt ξ)) (regAt ξ '' {p | p.1 ∈ T}) e A z n ∧ q.IsPrime ∧
        IsLocAt A q (regAt ξ p') := by
  have hD : IsAffineOpen (W.basicOpen g) := hV.basicOpen g
  have hDV : W.basicOpen g ≤ V := W.basicOpen_le g
  letI iVF := ReciprocityTheory.ChartRestriction.G.Geo.ResK.secAlgebra sW V
  letI iDF := ReciprocityTheory.ChartRestriction.G.Geo.ResK.secAlgebra sW (W.basicOpen g)
  letI iVQ : Algebra ℚ Γ(W, V) := ((algebraMap F Γ(W, V)).comp (algebraMap ℚ F)).toAlgebra
  letI iDQ : Algebra ℚ Γ(W, W.basicOpen g) :=
    ((algebraMap F Γ(W, W.basicOpen g)).comp (algebraMap ℚ F)).toAlgebra
  haveI : IsScalarTower ℚ F Γ(W, V) := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower ℚ F Γ(W, W.basicOpen g) := IsScalarTower.of_algebraMap_eq' rfl
  haveI hFe : Algebra.FormallyEtale ℚ F := Algebra.FormallyEtale.of_isSeparable ℚ F
  haveI hFs : Algebra.Smooth ℚ F := ⟨inferInstance, Algebra.FinitePresentation.of_finiteType.1 inferInstance⟩
  haveI hsF : Algebra.Smooth F Γ(W, W.basicOpen g) := smooth_secAlgebra' sW e hsm hD
  haveI hsQ : Algebra.Smooth ℚ Γ(W, W.basicOpen g) := Algebra.Smooth.comp ℚ F _
  let ψ := ev ξ (W.basicOpen g) hη
  let A : Subalgebra ℚ Ω := (RingHom.toRatAlgHom ψ).range
  have hψ : ∀ x, ψ x ∈ A := fun x => ⟨x, rfl⟩
  let φ : Γ(W, W.basicOpen g) ≃+* A := RingEquiv.ofBijective (ψ.codRestrict A hψ) (by
    refine ⟨fun a b hab => hinj (congrArg Subtype.val hab), fun s => ?_⟩
    obtain ⟨x, hx⟩ := s.2
    exact ⟨x, Subtype.ext hx⟩)
  have hφ : ∀ x, (φ x : Ω) = ev ξ (W.basicOpen g) hη x := fun _ => rfl
  have hsmooth : Algebra.Smooth ℚ A := Algebra.Smooth.of_equiv φ.toRatAlgEquiv

  obtain ⟨c0, c0'⟩ := coords_rat (F := F) (R := Γ(W, V)) z hz.1 hz.2
  haveI := hV.isLocalization_basicOpen g
  haveI : Algebra.FormallyEtale Γ(W, V) Γ(W, W.basicOpen g) :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers g)
  haveI : IsScalarTower ℚ Γ(W, V) Γ(W, W.basicOpen g) :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  obtain ⟨c1, c2⟩ := SncRes.coords_of_formallyEtale (R := Γ(W, V)) (S := Γ(W, W.basicOpen g)) z c0 c0'
  letI iS : Algebra Γ(W, W.basicOpen g) A := φ.toRingHom.toAlgebra
  haveI : Algebra.FormallyEtale Γ(W, W.basicOpen g) A :=
    Algebra.FormallyEtale.of_equiv (AlgEquiv.ofRingEquiv (f := φ) fun _ => rfl)
  haveI : IsScalarTower ℚ Γ(W, W.basicOpen g) A :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  obtain ⟨d1, d2⟩ := SncRes.coords_of_formallyEtale (R := Γ(W, W.basicOpen g)) (S := A) _ c1 c2
  have hPp : hD.fromSpec (hD.primeIdealOf ⟨p'.1, hp⟩) = p'.1 := hD.fromSpec_primeIdealOf _
  refine ⟨A, _, k, (hD.primeIdealOf ⟨p'.1, hp⟩).asIdeal.comap φ.symm.toRingHom,
    ⟨(Subalgebra.fg_iff_finiteType A).2 inferInstance, hsmooth, hk, d1, d2, fun q hq => ?_⟩,
    Ideal.comap_isPrime _ _, ?_⟩
  · have hq' : (q.comap φ.toRingHom).IsPrime := Ideal.comap_isPrime _ _
    let P : PrimeSpectrum Γ(W, W.basicOpen g) := ⟨_, hq'⟩
    let t : Cpt ξ := ⟨hD.fromSpec P, specializes_fromSpec hξ hD hη hinj P⟩
    have htD : t.1 ∈ W.basicOpen g := hD.fromSpec_preimage_self.ge (Set.mem_univ P)
    have hmem : ∀ x, φ x ∈ q ↔ t.1 ∉ W.basicOpen x := fun x => mem_asIdeal_iff hD P x
    have htV : t.1 ∈ V := hDV htD
    refine ⟨regAt ξ t, ⟨t, rfl⟩, isLocAt_of_point hD hη A φ hφ q t htD hmem, ?_⟩
    have hzt : ∀ i, algebraMap Γ(W, W.basicOpen g) A (algebraMap Γ(W, V) Γ(W, W.basicOpen g) (z i)) ∈ q ↔
        t.1 ∉ W.basicOpen (z i) := fun i => by
      refine (hmem _).trans (not_congr ?_)
      have := W.basicOpen_res (z i) (homOfLE hDV).op
      rw [show algebraMap Γ(W, V) Γ(W, W.basicOpen g) (z i) =
        (W.presheaf.map (homOfLE hDV).op).hom (z i) from rfl, this]
      exact ⟨fun h => h.2, fun h => ⟨htD, h⟩⟩
    have hTt : t.1 ∈ T ↔ ∃ i : Fin e, (i : ℕ) < k ∧ t.1 ∉ W.basicOpen (z i) := by
      have h1 : t.1 ∈ (V : Set W) ∩ T ↔ t.1 ∈ T := ⟨fun h => h.2, fun h => ⟨htV, h⟩⟩
      rw [← h1, hT]
      exact ⟨fun h => h.2, fun h => ⟨htV, h⟩⟩
    constructor
    · rintro ⟨s, hs, hst⟩
      have : s = t := hreg _ _ hst
      obtain ⟨i, hi, hit⟩ := hTt.1 (this ▸ hs)
      exact ⟨i, hi, (hzt i).2 hit⟩
    · rintro ⟨i, hi, hit⟩
      exact ⟨t, hTt.2 ⟨i, hi, (hzt i).1 hit⟩, rfl⟩
  · refine isLocAt_of_point hD hη A φ hφ _ p' hp fun x => ?_
    have h1 := mem_asIdeal_iff hD (hD.primeIdealOf ⟨p'.1, hp⟩) x
    rw [hPp] at h1
    refine Iff.trans ?_ h1
    rw [Ideal.mem_comap, show φ.symm.toRingHom (φ x) = x from φ.symm_apply_apply x]
end GlobalTheory.CompanionTheory.Ar.SncBase.Patch
