-- Prove2me | solution 1 for GlobalTheory.QuotCoord.sizeQ_eq_size
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:54:25.307046+00:00
-- url     : https://prove2.me/submissions/91e9c4d7-4bbf-4ff2-823b-0b3e91709195

import Mathlib
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_83.hex_17.Def_Formalism_RealPlaceAnalysis_Complexify
import Definitions.hex_bc.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_QuotientLatticeRealizedIsometrically
import Theorems.hex_1e.hex_58.Thm_Formalism_F_degQuot
import Theorems.hex_d5.hex_10.Thm_Formalism_HN_HeightGram_zl_mono
import Theorems.hex_30.hex_1b.Thm_Formalism_HN_PlaceOperatorNorms_norm_sq_realize
import Theorems.hex_df.hex_5f.Thm_Formalism_HN_QuotientRealization_covol_eq_of_norm_eq
import Theorems.hex_0a.hex_a7.Thm_Formalism_HN_QuotientRealization_proj_norm_sq
import Theorems.hex_40.hex_14.Thm_Formalism_HN_QuotientRealization_zl_mono
import Theorems.hex_c3.hex_98.Thm_Formalism_HN_plLat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.HN Formalism.HermitianLatticesTheory Matrix NumberField Finset
open GlobalTheory GlobalTheory.QuotCoord
open QuotientRealization
variable {K : Type} [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K] {n m : ℕ}
namespace GlobalTheory.QuotCoord
theorem _root_.solution (X : InfinitePlace K → Matrix (Fin n) (Fin n) ℂ) (hX : ∀ w, IsUnit (X w).det)
    (X' : InfinitePlace K → Matrix (Fin m) (Fin m) ℂ) (hX' : ∀ w, IsUnit (X' w).det)
    (q : Matrix (Fin m) (Fin n) K) (A S N : Submodule (𝓞 K) (Fin n → K)) (hA : A.FG)
    (hSat : IsSat (realize (Pi.basisFun K (Fin n)) X) A S) (hSN : S ≤ N) (hNA : N ≤ A)
    (hker : ∀ y ∈ Submodule.span K (A : Set (Fin n → K)),
      q *ᵥ y = 0 ↔ y ∈ Submodule.span K (S : Set (Fin n → K)))
    (hnorm : ∀ w, ∀ y ∈ A, normAt (Pi.basisFun K (Fin m)) X' w (q *ᵥ y) =
      ‖(pv (Pi.basisFun K (Fin n)) X (Submodule.span K (S : Set (Fin n → K))) w)ᗮ.starProjection
        (WithLp.toLp 2 (fcoord (Pi.basisFun K (Fin n)) X w y))‖) :
    sizeQ (Pi.basisFun K (Fin n)) X N S = size (Pi.basisFun K (Fin m)) X'
      (N.map ((Matrix.toLin' q).restrictScalars (𝓞 K))) := by
  classical
  set U := Submodule.span K (S : Set (Fin n → K)) with hU
  set b := Pi.basisFun K (Fin n)
  set b'' := Pi.basisFun K (Fin m)
  have hNfg : N.FG := Submodule.FG.of_le hA hNA
  set N'' := N.map ((Matrix.toLin' q).restrictScalars (𝓞 K)) with hN''
  have hUle : U ≤ Submodule.span K (N : Set (Fin n → K)) := Submodule.span_mono hSN
  have hrk : rkK N'' + rkK S = rkK N := by
    have hspan : Submodule.span K (N'' : Set (Fin m → K)) =
        (Submodule.span K (N : Set (Fin n → K))).map (Matrix.toLin' q) := by
      rw [hN'', Submodule.map_coe]
      exact Submodule.span_image (Matrix.toLin' q)
    let W := Submodule.span K (N : Set (Fin n → K))
    let fW : W →ₗ[K] (Fin m → K) := Matrix.toLin' q ∘ₗ W.subtype
    have h1 := LinearMap.finrank_range_add_finrank_ker fW
    have hr : LinearMap.range fW = W.map (Matrix.toLin' q) := by
      rw [LinearMap.range_comp, Submodule.range_subtype]
    have hk : LinearMap.ker fW = U.comap W.subtype := by
      ext y
      exact hker y (Submodule.span_mono hNA y.2)
    rw [hr, hk, (Submodule.comapSubtypeEquivOfLe hUle).finrank_eq] at h1
    unfold rkK
    rw [hspan]
    exact h1
  have hrkR : ((rkK N : ℝ) - rkK S) = rkK N'' := by
    rw [← hrk]; push_cast; ring
  let ρ := realize b X
  let ρ'' := realize b'' X'
  have hNlat := plLat K _ _ b X hX N hNfg
  have hN''lat := plLat K _ _ b'' X' hX' N'' (hNfg.map _)
  have : DiscreteTopology (zl ρ N) := hNlat.1.2
  have hsatN : Formalism.F.IsSaturated (zl ρ N) (zl ρ S) :=
    ⟨zl_mono ρ hSN, fun x hx hxs => hSat.2.2 x (zl_mono ρ hNA hx) hxs⟩
  have : DiscreteTopology (Formalism.F.quot (zl ρ N) (zl ρ S)) :=
    (Formalism.F.degQuot _ _ _ inferInstance hsatN).1
  have : DiscreteTopology (zl ρ'' N'') := hN''lat.1.2
  let W := Submodule.span ℝ (zl ρ S : Set (EuclideanSpace ℝ (InfinitePlace K × Fin n × Fin 2)))
  let f : N →+ EuclideanSpace ℝ (InfinitePlace K × Fin n × Fin 2) :=
    (Wᗮ.starProjection.toLinearMap.toAddMonoidHom).comp (ρ.comp N.subtype.toAddMonoidHom)
  let g : N →+ EuclideanSpace ℝ (InfinitePlace K × Fin m × Fin 2) :=
    ρ''.comp (((Matrix.toLin' q).toAddMonoidHom).comp N.subtype.toAddMonoidHom)
  have h1 : ∀ y, y ∈ Formalism.F.quot (zl ρ N) (zl ρ S) ↔ ∃ m : N, f m = y := by
    intro y
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
    · rintro ⟨⟨x, hx⟩, rfl⟩
      exact ⟨ρ x, ⟨x, hx, rfl⟩, rfl⟩
  have h2 : ∀ y, y ∈ zl ρ'' N'' ↔ ∃ m : N, g m = y := by
    intro y
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
    · rintro ⟨⟨x, hx⟩, rfl⟩
      exact ⟨Matrix.toLin' q x, ⟨x, hx, rfl⟩, rfl⟩
  have hn : ∀ m, ‖f m‖ = ‖g m‖ := by
    rintro ⟨x, hx⟩
    have hsq : ‖f ⟨x, hx⟩‖ ^ 2 = ‖g ⟨x, hx⟩‖ ^ 2 := by
      show ‖Wᗮ.starProjection (ρ x)‖ ^ 2 = ‖ρ'' (q *ᵥ x)‖ ^ 2
      rw [proj_norm_sq b X S x, PlaceOperatorNorms.norm_sq_realize]
      simp only [hnorm _ x (hNA hx)]
      rfl
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq
  have hcov := covol_eq_of_norm_eq f g _ _ h1 h2 hn
  have hht : htQ b X N S = ht b'' X' N'' := by
    unfold htQ ht
    rw [hcov, hrkR, ← Nat.cast_mul, Real.rpow_natCast]
  unfold sizeQ size
  rw [hht, hrkR]
end GlobalTheory.QuotCoord
