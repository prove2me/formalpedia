-- Prove2me | solution 1 for UpperTheory.V.Ws.cmplEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:58:11.191561+00:00
-- url     : https://prove2.me/submissions/3cf70304-879d-4dbe-b33b-9489cd83faef

import Definitions.hex_98.hex_2f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RedIdeal
import Definitions.hex_df.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_SpaceMap
import Definitions.hex_b9.hex_43.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CmplPt
import Definitions.hex_4f.hex_3f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoRes
import Definitions.hex_44.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_CmplEx
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_4e.hex_4b.Thm_UpperTheory_V_Alg_co_res
import Theorems.hex_4c.hex_15.Thm_UpperTheory_V_Ws_Space_cont_map
import Theorems.hex_fe.hex_be.Thm_UpperTheory_V_Ws_Space_hom_ext
import Theorems.hex_03.hex_56.Thm_UpperTheory_V_Ws_Space_noeth
import Theorems.hex_91.hex_2f.Thm_UpperTheory_V_Ws_Space_pair_map
import Theorems.hex_8b.hex_1b.Thm_UpperTheory_V_Ws_cmplPt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom



set_option autoImplicit false
open IsLocalRing Polynomial UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
namespace UpperTheory.V.Ws
theorem _root_.solution :
    ∀ {O Γ : Type} [CommRing O] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [TotallyDisconnectedSpace Γ] (Φ : Fr O Γ) (l : ℕ) [Fact l.Prime] {Λ : Type} [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [Finite (ResidueField Λ)] (a : O →+* Λ), Φ.Std l a → ∀ (X : Space Φ a) (x : X.A →ₐ[Λ] ResidueField Λ), Φ.IsRes ((residue Λ).comp a) (X.P.map (x : X.A →+* ResidueField Λ)) →
      ∃ (R : Type) (_ : CommRing R) (_ : Algebra Λ R) (_ : IsCO Λ R) (f : X.A →ₐ[Λ] R),
        Φ.IsDef a (X.P.map (x : X.A →+* ResidueField Λ)) (X.P.map (f : X.A →+* R)) ∧ (f : X.A →+* R).Flat ∧ (res Λ R).comp f = x := by
  intro O Γ _ _ _ _ _ _ Φ l _ Λ _ _ _ _ _ a hstd X x hres
  haveI := X.noeth
  haveI := (co_res Λ).1
  obtain ⟨R, _, _, _, f, hflat, hfx, huniv⟩ := cmplPt x
  have hmap : ∀ {S T : Type} [CommRing S] [Algebra Λ S] [CommRing T] [Algebra Λ T]
      (u : X.A →ₐ[Λ] S) (h : S →ₐ[Λ] T),
      (X.P.map (u : X.A →+* S)).map (h : S →+* T) = X.P.map ((h.comp u : X.A →ₐ[Λ] T) : X.A →+* T) :=
    fun _ _ => rfl
  refine ⟨R, inferInstance, inferInstance, inferInstance, f, ⟨⟨X.pair_map f, X.cont_map f, ?_⟩, ?_⟩, hflat, hfx⟩
  · rw [hmap, hfx]
  · intro R' _ _ _ P' hP'
    obtain ⟨g, hg⟩ := X.univ R' _ P' hres hP'
    have hgx : (res Λ R').comp g = x := by
      apply X.hom_ext
      rw [← hmap, hg, hP'.red]
    obtain ⟨h, hh, hu⟩ := huniv R' g hgx
    refine ⟨h, ?_, fun h' hh' => hu h' ?_⟩
    · dsimp only
      rw [hmap, hh, hg]
    · dsimp only at hh' ⊢
      apply X.hom_ext
      rw [← hmap, hh', hg]
end UpperTheory.V.Ws
