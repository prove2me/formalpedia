-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_exists_coordMap_9df7ee33df0d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:08:03.287152+00:00
-- url     : https://prove2.me/submissions/8c0fad53-b7c5-45cc-aeda-0e387c5e8359

import Mathlib
import Definitions.hex_a2.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinFullFlagRestrictLoc
import Definitions.hex_d1.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinFullFlagRestrictFibre
import Theorems.hex_26.hex_84.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_resMap_apply_7413009be642
import Theorems.hex_c8.hex_f8.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_stalk_coords_d51a0958292b
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_c0.hex_69.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_rs_zero_ee2625e99caf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
noncomputable section
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles.FlagRestrict
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo TensorProduct
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable {Ω : Type*} [Field Ω] [Algebra O Ω]
variable {x : (Σ k, ι k) → Ω} {Q : Ideal (MRingOver (kap O) ι)} [Q.IsPrime]
variable {N : ℕ} {V : Type*} [AddCommGroup V] [Module Ω V] {B : ChartBundle O (mseg x) N V}
variable (hPQ : redIdeal O (mcIdeal O x) ≤ Q) {s : ∀ k, ι k} (hs : mseg (genPt (kap O) Q) s ≠ 0) {f : Ω}
  (hf : f ∈ chartRing O (mseg x) s) (hf0 : rs x Q f ≠ 0) {b : Fin N → V}
  (hlat : ∀ e, (∃ n : ℕ, f ^ n • e ∈ B.lat s) ↔ ∃ a : Fin N → Ω,
    (∀ q, ∃ n : ℕ, f ^ n * a q ∈ chartRing O (mseg x) s) ∧ e = ∑ q, a q • b q)
include hPQ hs hf hf0 hlat
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles.FlagRestrict
theorem _root_.solution (bas : Module.Basis (Fin N) Ω V) (hbas : ∀ q, bas q = b q) :
    ∃ φ : resFibre O x Q B →ₗ[FractionRing (MRingOver (kap O) ι ⧸ Q)]
        (Fin N → FractionRing (MRingOver (kap O) ι ⧸ Q)),
      ∀ m : stalk O x Q B, φ (resMap O x Q B m) = fun q => rs x Q (bas.equivFun m q) := by
  have hmem : ∀ (m : stalk O x Q B) q, bas.equivFun m q ∈ locAlg x Q := by
    intro m q
    obtain ⟨a, ha, hm⟩ := stalk_coords hPQ hs hf hf0 hlat m.2
    have : bas.equivFun m = a := by
      rw [hm, show ∑ q, a q • b q = bas.equivFun.symm a by
        rw [Module.Basis.equivFun_symm_apply]; simp only [hbas], LinearEquiv.apply_symm_apply]
    rw [this]
    exact ha q
  let ψ : stalk O x Q B →+ (Fin N → FractionRing (MRingOver (kap O) ι ⧸ Q)) :=
    { toFun := fun m q => rs x Q (bas.equivFun m q)
      map_zero' := by funext q; simp [rs_zero hPQ]
      map_add' := fun m m' => by
        funext q
        simp only [AddSubgroup.coe_add, map_add, Pi.add_apply]
        exact rs_add hPQ (hmem m q) (hmem m' q) }
  let Φ₀ : FractionRing (MRingOver (kap O) ι ⧸ Q) ⊗[ℤ] stalk O x Q B →ₗ[ℤ]
      (Fin N → FractionRing (MRingOver (kap O) ι ⧸ Q)) :=
    TensorProduct.lift (LinearMap.mk₂ ℤ (fun r m => r • ψ m) (fun r r' m => add_smul r r' (ψ m))
      (fun c r m => smul_assoc c r (ψ m)) (fun r m m' => by rw [map_add, smul_add])
      (fun c r m => by rw [map_zsmul, smul_comm]))
  have hΦ₀ : ∀ r m, Φ₀ (r ⊗ₜ m) = r • ψ m := fun r m => TensorProduct.lift.tmul r m
  let Φ : FractionRing (MRingOver (kap O) ι ⧸ Q) ⊗[ℤ] stalk O x Q B →ₗ[FractionRing (MRingOver (kap O) ι ⧸ Q)]
      (Fin N → FractionRing (MRingOver (kap O) ι ⧸ Q)) :=
    { toFun := Φ₀
      map_add' := map_add Φ₀
      map_smul' := fun c t => by
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul r m => rw [TensorProduct.smul_tmul', hΦ₀, hΦ₀, smul_eq_mul, mul_smul]; rfl
        | add u v hu hv => rw [smul_add, map_add, map_add, hu, hv, smul_add] }
  have hΦ : ∀ r m, Φ (r ⊗ₜ m) = r • ψ m := hΦ₀
  have hker : Submodule.span _ (resRel O x Q B) ≤ LinearMap.ker Φ := by
    rw [Submodule.span_le]
    rintro _ ⟨F, G, hFG, m, m', hm', rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hΦ, one_smul]
    rw [sub_eq_zero]
    funext q
    change resOf O Q F G * rs x Q (bas.equivFun m q) = rs x Q (bas.equivFun m' q)
    rw [hm', map_smul, Pi.smul_apply, smul_eq_mul, rs_mul hPQ (mem_locAlg hPQ hFG) (hmem m q), rs_frac hPQ hFG]
  refine ⟨(Submodule.span _ (resRel O x Q B)).liftQ Φ hker, fun m => ?_⟩
  rw [resMap_apply, Submodule.mkQ_apply, Submodule.liftQ_apply, hΦ, one_smul]
  rfl
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles.FlagRestrict
