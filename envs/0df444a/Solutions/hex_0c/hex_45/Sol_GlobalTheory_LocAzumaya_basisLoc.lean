-- Prove2me | solution 1 for GlobalTheory.LocAzumaya.basisLoc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:56:07.077159+00:00
-- url     : https://prove2.me/submissions/731b41e6-0750-4154-971e-d239d8f2d856

import Mathlib
import Definitions.hex_a3.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentreCompat
import Definitions.hex_72.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsScalarTowerCenAlgebra
import Definitions.hex_03.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CycleListPermInvariant
import Definitions.hex_67.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveIffIsUnitDet
import Definitions.hex_de.hex_54.Def_GroundTheory_Brauer_IsBrauerEquivalentIffNonemptyAlgEquiv
import Definitions.hex_dd.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOrderTensorPadicIsAzumayaAlmostAll
import Theorems.hex_46.hex_fd.Thm_GlobalTheory_LocAzumaya_exists_den_coords
import Theorems.hex_61.hex_e5.Thm_GlobalTheory_LocAzumaya_exists_coords_of_mem_locOrder
import Theorems.hex_35.hex_cd.Thm_GlobalTheory_LocAzumaya_exists_coordProj
import Theorems.hex_b0.hex_bb.Thm_GlobalTheory_SepModel_tmul_mem_cenOrder
import Theorems.hex_53.hex_1f.Thm_GroundTheory_Brauer_tensorCSA_carrier
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Brauer.tensorCSA_carrier



set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open GlobalTheory.LKInvGood Module
open GlobalTheory GlobalTheory.LocAzumaya
namespace GlobalTheory.LocAzumaya
theorem _root_.solution : ∀ (F B : Type) [Field F] [NumberField F] [Ring B] [Algebra F B] [Algebra ℚ B]
    [IsScalarTower ℚ F B] (Λ : Subring B)
    (hΛ : ∀ a : NumberField.RingOfIntegers F, algebraMap F B (a : F) ∈ Λ), Module.Finite ℤ Λ →
    ∀ (ι : Type) [Fintype ι] (e : Module.Basis ι F B), (∀ i, e i ∈ Λ) →
    ∃ D : ℕ, 0 < D ∧ ∀ (ℓ : ℕ) [Fact ℓ.Prime], ¬ ℓ ∣ D →
      letI := GlobalTheory.LocMatrix.cenAlgebra ℓ F B Λ hΛ
      ∃ f : Module.Basis ι (cenOrder ℓ F) (locOrder ℓ Λ),
        (∀ i, (f i : ℚ_[ℓ] ⊗[ℚ] B) = (1 : ℚ_[ℓ]) ⊗ₜ[ℚ] e i) ∧
        ∀ (y : locOrder ℓ Λ) (b : B), (y : ℚ_[ℓ] ⊗[ℚ] B) = (1 : ℚ_[ℓ]) ⊗ₜ[ℚ] b →
          ∀ k, ((f.repr y k : cenOrder ℓ F) : ℚ_[ℓ] ⊗[ℚ] F) = (1 : ℚ_[ℓ]) ⊗ₜ[ℚ] e.repr b k := by
  intro F B _ _ _ _ _ _ Λ hΛ hfin ι _ e he
  classical
  obtain ⟨D, hD, hDint⟩ := exists_den_coords F B Λ hfin ι e
  refine ⟨D, hD, fun ℓ _ hℓ => ?_⟩
  letI := GlobalTheory.LocMatrix.cenAlgebra ℓ F B Λ hΛ
  have hco : ∀ x ∈ Λ, ∀ k, (1 : ℚ_[ℓ]) ⊗ₜ[ℚ] e.repr x k ∈ cenOrder ℓ F :=
    fun x hx k => GlobalTheory.SepModel.tmul_mem_cenOrder ℓ hℓ (hDint x hx k)
  have hv : ∀ i, (1 : ℚ_[ℓ]) ⊗ₜ[ℚ] e i ∈ locOrder ℓ Λ := fun i => Algebra.subset_adjoin ⟨_, he i, rfl⟩
  let v : ι → locOrder ℓ Λ := fun i => ⟨_, hv i⟩
  have hsmul : ∀ (c : cenOrder ℓ F) (y : locOrder ℓ Λ),
      ((c • y : locOrder ℓ Λ) : ℚ_[ℓ] ⊗[ℚ] B) = cenMap ℓ F B c * y := fun c y => rfl
  have hsum : ∀ c : ι → cenOrder ℓ F, ((∑ i, c i • v i : locOrder ℓ Λ) : ℚ_[ℓ] ⊗[ℚ] B) =
      ∑ i, cenMap ℓ F B (c i) * ((1 : ℚ_[ℓ]) ⊗ₜ[ℚ] e i) := by
    intro c
    rw [AddSubmonoidClass.coe_finsetSum]
    simp only [hsmul, v]
  have hcoef : ∀ (c : ι → cenOrder ℓ F) (b : B),
      ((∑ i, c i • v i : locOrder ℓ Λ) : ℚ_[ℓ] ⊗[ℚ] B) = (1 : ℚ_[ℓ]) ⊗ₜ[ℚ] b →
      ∀ k, ((c k : cenOrder ℓ F) : ℚ_[ℓ] ⊗[ℚ] F) = (1 : ℚ_[ℓ]) ⊗ₜ[ℚ] e.repr b k := by
    intro c b h k
    obtain ⟨π, hπ1, hπ2⟩ := exists_coordProj ℓ F B e k
    have h' := congrArg π h
    rw [hsum, map_sum, hπ1] at h'
    simp only [hπ2, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h'
    exact h'
  have hli : LinearIndependent (cenOrder ℓ F) v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    have h0 : ((∑ i, c i • v i : locOrder ℓ Λ) : ℚ_[ℓ] ⊗[ℚ] B) = (1 : ℚ_[ℓ]) ⊗ₜ[ℚ] (0 : B) := by
      rw [hc, TensorProduct.tmul_zero]; rfl
    have := hcoef c 0 h0 k
    apply Subtype.ext
    simpa using this
  have hsp : ⊤ ≤ Submodule.span (cenOrder ℓ F) (Set.range v) := by
    rintro y -
    obtain ⟨c, hc, hy⟩ := exists_coords_of_mem_locOrder ℓ F B Λ ι e he hco y y.2
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun i => ⟨c i, hc i⟩, Subtype.ext ?_⟩
    rw [hsum, hy]
  let f := Basis.mk hli hsp
  have hfv : ∀ i, f i = v i := fun i => Basis.mk_apply hli hsp i
  refine ⟨f, fun i => by rw [hfv], fun y b hy k => ?_⟩
  apply hcoef (fun i => f.repr y i) b _ k
  have hs := f.sum_repr y
  simp only [hfv] at hs
  rw [hs, hy]
end GlobalTheory.LocAzumaya
