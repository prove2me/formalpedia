-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KFin.Iwasawa.isEvenInt_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:53:37.764628+00:00
-- url     : https://prove2.me/submissions/66a7443c-ba52-4d65-b214-71a6774d7b63

import Mathlib
import Definitions.hex_b0.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsHermRingRat
import Definitions.hex_31.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MaxEvenLatticeFlagTransitiveLocal
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.KFin
open Formalism.UG (cT)
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KFin GlobalTheory.CompanionTheory.KFin.Iwasawa
variable {R : Type} [CommRing R] (c : R →+* R) (𝔬 : Subring R)
namespace GlobalTheory.CompanionTheory.KFin.Iwasawa
theorem _root_.solution {V : Type} [AddCommGroup V] [Module R V] {h : V → V → R} (e : V ≃ₗ[R] V)
    (he : ∀ x y, h (e x) (e y) = h x y) {L : Submodule 𝔬 V} (hL : IsEvenInt c 𝔬 h L) :
    IsEvenInt c 𝔬 h (L.map (e.toLinearMap.restrictScalars 𝔬)) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    change h (e x) (e y) ∈ 𝔬
    rw [he]
    exact hL.1 x hx y hy
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨a, ha, e'⟩ := hL.2 x hx
    refine ⟨a, ha, ?_⟩
    change h (e x) (e x) = _
    rw [he, e']
end GlobalTheory.CompanionTheory.KFin.Iwasawa
