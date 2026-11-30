-- Prove2me | Definitions.hex_57.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapTmulOne
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapTmulOne
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T19:07:36.034752+00:00
-- url     : https://prove2.me/theorems/578a72a2-e31a-57e5-8ec5-4c828cf2240d
-- title:
--   Algebra Map Tmul One
-- statement:
--   Definitions and structural lemmas for Algebra Map Tmul One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgebraMapTmulOne.lean

import Mathlib
import Definitions.hex_34.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapMaximalIdealEqOrigin
import Definitions.hex_a5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodIffEtaleAt
import Definitions.hex_a6.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomExtTensor
import Theorems.hex_e3.hex_88.Thm_GlobalTheory_RingHomTensorExtensionality_ringHom_ext_tensor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.KeyOriginTransport
section Lift
variable {R A B C : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing C] [Algebra R A]
  [Algebra R B]
def tensorLift (u : A →+* C) (v : B →+* C) (h : u.comp (algebraMap R A) = v.comp (algebraMap R B)) :
    A ⊗[R] B →+* C :=
  letI : Algebra R C := (v.comp (algebraMap R B)).toAlgebra
  (Algebra.TensorProduct.productMap
    (⟨u, fun r => by
        show u (algebraMap R A r) = v (algebraMap R B r)
        exact congrArg (fun w : R →+* C => w r) h⟩ : A →ₐ[R] C)
    (⟨v, fun _ => rfl⟩ : B →ₐ[R] C)).toRingHom
theorem tensorLift_tmul (u : A →+* C) (v : B →+* C)
    (h : u.comp (algebraMap R A) = v.comp (algebraMap R B)) (a : A) (b : B) :
    tensorLift u v h (a ⊗ₜ[R] b) = u a * v b := by
  simp [tensorLift, Algebra.TensorProduct.productMap_apply_tmul]
theorem ringHom_ext {g h : A ⊗[R] B →+* C} (h1 : ∀ a : A, g (a ⊗ₜ[R] (1 : B)) = h (a ⊗ₜ[R] (1 : B)))
    (h2 : ∀ b : B, g ((1 : A) ⊗ₜ[R] b) = h ((1 : A) ⊗ₜ[R] b)) : g = h := by
  first
  | exact @_root_.GlobalTheory.RingHomTensorExtensionality.ringHom_ext_tensor
  | exact _root_.GlobalTheory.RingHomTensorExtensionality.ringHom_ext_tensor
  | (apply _root_.GlobalTheory.RingHomTensorExtensionality.ringHom_ext_tensor <;> assumption)
  | (intros; apply _root_.GlobalTheory.RingHomTensorExtensionality.ringHom_ext_tensor <;> assumption)
  | (intros; apply @_root_.GlobalTheory.RingHomTensorExtensionality.ringHom_ext_tensor <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.RingHomTensorExtensionality.ringHom_ext_tensor ..)
theorem algebraMap_tmul_one (r : R) :
    (algebraMap R A r) ⊗ₜ[R] (1 : B) = (1 : A) ⊗ₜ[R] (algebraMap R B r) := by
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
end Lift
end GlobalTheory.KeyOriginTransport
namespace GlobalTheory.KeyOriginTransport
open GlobalTheory.KeyOriginBC
section FirstIso
variable {R₁ B₁ S₁ K₁ B DA : Type} [CommRing R₁] [CommRing B₁] [CommRing S₁] [CommRing K₁]
  [CommRing B] [CommRing DA] [Algebra R₁ B₁] [Algebra R₁ S₁] [Algebra S₁ K₁] [Algebra B DA]
  [Algebra B K₁] (β : B →+* B₁)
abbrev ov (b : B₁) : Over β := b
theorem algebraMap_bc (b : B₁) :
    algebraMap B₁ (BC β DA) b = ov β b ⊗ₜ[B] (1 : DA) := rfl
theorem tmul_one_bc (b : B) :
    ov β (β b) ⊗ₜ[B] (1 : DA) = (1 : Over β) ⊗ₜ[B] algebraMap B DA b :=
  algebraMap_tmul_one (A := Over β) b
def vE (ι : B₁ →+* K₁) (hBK : algebraMap B K₁ = ι.comp β) : BC β DA →+* K₁ ⊗[B] DA :=
  tensorLift (R := B) (A := Over β) (Algebra.TensorProduct.includeLeftRingHom.comp ι : B₁ →+* K₁ ⊗[B] DA)
    (Algebra.TensorProduct.includeRight : DA →ₐ[B] K₁ ⊗[B] DA).toRingHom (by
      apply RingHom.ext; intro b
      show ι (β b) ⊗ₜ[B] (1 : DA) = (1 : K₁) ⊗ₜ[B] algebraMap B DA b
      rw [← RingHom.comp_apply ι β, ← hBK]
      exact algebraMap_tmul_one b)
theorem vE_tmul (ι : B₁ →+* K₁) (hBK : algebraMap B K₁ = ι.comp β) (b : B₁) (d : DA) :
    vE β ι hBK (ov β b ⊗ₜ[B] d) = ι b ⊗ₜ[B] d := by
  unfold vE
  refine (tensorLift_tmul (R := B) (A := Over β) _ _ _ b d).trans ?_
  show (ι b ⊗ₜ[B] (1 : DA)) * ((1 : K₁) ⊗ₜ[B] d) = _
  simp [Algebra.TensorProduct.tmul_mul_tmul]
def fwd₁ [Algebra R₁ (BC β DA)] (ι : B₁ →+* K₁) (hBK : algebraMap B K₁ = ι.comp β)
    (hD : algebraMap R₁ (BC β DA) = (algebraMap B₁ (BC β DA)).comp (algebraMap R₁ B₁))
    (hι : ι.comp (algebraMap R₁ B₁) = (algebraMap S₁ K₁).comp (algebraMap R₁ S₁)) :
    S₁ ⊗[R₁] BC β DA →+* K₁ ⊗[B] DA :=
  tensorLift (Algebra.TensorProduct.includeLeftRingHom.comp (algebraMap S₁ K₁)) (vE β ι hBK) (by
    apply RingHom.ext; intro r
    rw [RingHom.comp_apply, RingHom.comp_apply, hD]
    simp only [RingHom.comp_apply]
    rw [algebraMap_bc, vE_tmul, ← RingHom.comp_apply ι, hι, RingHom.comp_apply]
    rfl)
theorem fwd₁_tmul [Algebra R₁ (BC β DA)] (ι : B₁ →+* K₁) (hBK : algebraMap B K₁ = ι.comp β)
    (hD : algebraMap R₁ (BC β DA) = (algebraMap B₁ (BC β DA)).comp (algebraMap R₁ B₁))
    (hι : ι.comp (algebraMap R₁ B₁) = (algebraMap S₁ K₁).comp (algebraMap R₁ S₁)) (s : S₁) (z : BC β DA) :
    fwd₁ β ι hBK hD hι (s ⊗ₜ[R₁] z) = (algebraMap S₁ K₁ s ⊗ₜ[B] (1 : DA)) * vE β ι hBK z := by
  unfold fwd₁
  exact tensorLift_tmul _ _ _ s z
def uT [Algebra R₁ (BC β DA)] [IsFractionRing S₁ K₁]
    (hunit : ∀ s ∈ nonZeroDivisors S₁, IsUnit (s ⊗ₜ[R₁] (1 : BC β DA))) :
    K₁ →+* S₁ ⊗[R₁] BC β DA :=
  IsLocalization.lift (M := nonZeroDivisors S₁) (g := Algebra.TensorProduct.includeLeftRingHom)
    (fun s => hunit s.1 s.2)
theorem uT_algebraMap [Algebra R₁ (BC β DA)] [IsFractionRing S₁ K₁]
    (hunit : ∀ s ∈ nonZeroDivisors S₁, IsUnit (s ⊗ₜ[R₁] (1 : BC β DA))) (s : S₁) :
    uT (K₁ := K₁) β hunit (algebraMap S₁ K₁ s) = s ⊗ₜ[R₁] (1 : BC β DA) := by
  unfold uT
  exact IsLocalization.lift_eq _ _
theorem uT_comp_ι [Algebra R₁ (BC β DA)] [IsFractionRing S₁ K₁]
    (hunit : ∀ s ∈ nonZeroDivisors S₁, IsUnit (s ⊗ₜ[R₁] (1 : BC β DA))) (ι : B₁ →+* K₁)
    (hD : algebraMap R₁ (BC β DA) = (algebraMap B₁ (BC β DA)).comp (algebraMap R₁ B₁))
    (hι : ι.comp (algebraMap R₁ B₁) = (algebraMap S₁ K₁).comp (algebraMap R₁ S₁))
    (N : Submonoid R₁) [IsLocalization N B₁] :
    (uT β hunit).comp ι =
      (Algebra.TensorProduct.includeRight : BC β DA →ₐ[R₁] S₁ ⊗[R₁] BC β DA).toRingHom.comp
        (algebraMap B₁ (BC β DA)) := by
  apply IsLocalization.ringHom_ext N
  apply RingHom.ext; intro r
  simp only [RingHom.comp_apply]
  rw [← RingHom.comp_apply ι, hι, RingHom.comp_apply, uT_algebraMap, ← RingHom.comp_apply _ (algebraMap R₁ B₁), ← hD]
  exact algebraMap_tmul_one r
end FirstIso
end GlobalTheory.KeyOriginTransport
namespace GlobalTheory.KeyOriginTransport
open GlobalTheory.KeyOriginBC
section FirstIso2
variable {R₁ B₁ S₁ K₁ B DA : Type} [CommRing R₁] [CommRing B₁] [CommRing S₁] [CommRing K₁]
  [CommRing B] [CommRing DA] [Algebra R₁ B₁] [Algebra R₁ S₁] [Algebra S₁ K₁] [Algebra B DA]
  [Algebra B K₁] (β : B →+* B₁) [Algebra R₁ (BC β DA)] [IsFractionRing S₁ K₁]
  (ι : B₁ →+* K₁) (hBK : algebraMap B K₁ = ι.comp β)
  (hD : algebraMap R₁ (BC β DA) = (algebraMap B₁ (BC β DA)).comp (algebraMap R₁ B₁))
  (hι : ι.comp (algebraMap R₁ B₁) = (algebraMap S₁ K₁).comp (algebraMap R₁ S₁))
  (hunit : ∀ s ∈ nonZeroDivisors S₁, IsUnit (s ⊗ₜ[R₁] (1 : BC β DA)))
  (N : Submonoid R₁) [IsLocalization N B₁]
def bwd₁ : K₁ ⊗[B] DA →+* S₁ ⊗[R₁] BC β DA :=
  tensorLift (R := B) (uT β hunit)
    ((Algebra.TensorProduct.includeRight : BC β DA →ₐ[R₁] S₁ ⊗[R₁] BC β DA).toRingHom.comp
      (Algebra.TensorProduct.includeRight : DA →ₐ[B] BC β DA).toRingHom) (by
    apply RingHom.ext; intro b
    rw [RingHom.comp_apply, hBK, RingHom.comp_apply, ← RingHom.comp_apply (uT β hunit) ι,
      uT_comp_ι β hunit ι hD hι N]
    show (1 : S₁) ⊗ₜ[R₁] (algebraMap B₁ (BC β DA) (β b)) =
      (1 : S₁) ⊗ₜ[R₁] ((1 : Over β) ⊗ₜ[B] algebraMap B DA b)
    rw [algebraMap_bc, tmul_one_bc])
omit [IsFractionRing S₁ K₁] [Algebra S₁ K₁] [Algebra B K₁] in
theorem one_tmul_one_bc : ((1 : S₁) ⊗ₜ[R₁] ((1 : Over β) ⊗ₜ[B] (1 : DA)) : S₁ ⊗[R₁] BC β DA) = 1 := by
  rw [← Algebra.TensorProduct.one_def, ← Algebra.TensorProduct.one_def]
theorem bwd₁_tmul (k : K₁) (d : DA) :
    bwd₁ β ι hBK hD hι hunit N (k ⊗ₜ[B] d) =
      uT β hunit k * ((1 : S₁) ⊗ₜ[R₁] ((1 : Over β) ⊗ₜ[B] d)) := by
  unfold bwd₁
  exact tensorLift_tmul _ _ _ k d
theorem fwd₁_comp_uT :
    (fwd₁ β ι hBK hD hι).comp (uT β hunit) = Algebra.TensorProduct.includeLeftRingHom := by
  apply IsLocalization.ringHom_ext (nonZeroDivisors S₁)
  apply RingHom.ext; intro s
  rw [RingHom.comp_apply, RingHom.comp_apply, uT_algebraMap, fwd₁_tmul, map_one, mul_one]
  rfl
theorem bwd₁_comp_vE :
    (bwd₁ β ι hBK hD hι hunit N).comp (vE β ι hBK) =
      (Algebra.TensorProduct.includeRight : BC β DA →ₐ[R₁] S₁ ⊗[R₁] BC β DA).toRingHom := by
  apply ringHom_ext (A := Over β)
  · intro (a : B₁)
    change (bwd₁ β ι hBK hD hι hunit N) ((vE β ι hBK) (ov β a ⊗ₜ[B] (1 : DA))) = _
    rw [vE_tmul, bwd₁_tmul, ← RingHom.comp_apply (uT β hunit) ι,
      uT_comp_ι β hunit ι hD hι N]
    show (1 : S₁) ⊗ₜ[R₁] (algebraMap B₁ (BC β DA) a) * ((1 : S₁) ⊗ₜ[R₁] ((1 : Over β) ⊗ₜ[B] (1 : DA))) = _
    rw [algebraMap_bc]
    simp [Algebra.TensorProduct.tmul_mul_tmul]
  · intro d
    rw [RingHom.comp_apply, show (1 : Over β) = ov β 1 from rfl, vE_tmul, map_one, bwd₁_tmul, map_one, one_mul]
    rfl
def equiv₁ : S₁ ⊗[R₁] BC β DA ≃+* K₁ ⊗[B] DA :=
  RingEquiv.ofRingHom (fwd₁ β ι hBK hD hι) (bwd₁ β ι hBK hD hι hunit N) (by
    apply ringHom_ext
    · intro a
      rw [RingHom.comp_apply, bwd₁_tmul, one_tmul_one_bc, mul_one,
        ← RingHom.comp_apply, fwd₁_comp_uT]
      rfl
    · intro d
      rw [RingHom.comp_apply, bwd₁_tmul, map_one, one_mul, fwd₁_tmul, map_one,
        show (1 : Over β) = ov β 1 from rfl, vE_tmul, map_one]
      simp [Algebra.TensorProduct.tmul_mul_tmul]) (by
    apply ringHom_ext
    · intro s
      rw [RingHom.comp_apply, fwd₁_tmul, map_one, mul_one, bwd₁_tmul, one_tmul_one_bc, mul_one,
        uT_algebraMap]
      rfl
    · intro z
      rw [RingHom.comp_apply, fwd₁_tmul, map_one, ← Algebra.TensorProduct.one_def, one_mul,
        ← RingHom.comp_apply, bwd₁_comp_vE]
      rfl)
end FirstIso2
end GlobalTheory.KeyOriginTransport
namespace GlobalTheory.KeyOriginTransport
open GlobalTheory.KeyOriginBC
section SecondIso
variable {K K₁ B DA : Type} [CommRing K] [CommRing K₁] [CommRing B] [CommRing DA] [Algebra K K₁]
  [Algebra B DA] [Algebra B K₁] (γ : B →+* K) (hBK : algebraMap B K₁ = (algebraMap K K₁).comp γ)
def fwd₂ : K₁ ⊗[K] BC γ DA →+* K₁ ⊗[B] DA :=
  tensorLift Algebra.TensorProduct.includeLeftRingHom (vE γ (algebraMap K K₁) hBK) (by
    apply RingHom.ext; intro k
    rw [RingHom.comp_apply, RingHom.comp_apply, algebraMap_bc, vE_tmul]
    rfl)
theorem fwd₂_tmul (a : K₁) (z : BC γ DA) :
    fwd₂ γ hBK (a ⊗ₜ[K] z) = (a ⊗ₜ[B] (1 : DA)) * vE γ (algebraMap K K₁) hBK z := by
  unfold fwd₂
  exact tensorLift_tmul _ _ _ a z
def bwd₂ : K₁ ⊗[B] DA →+* K₁ ⊗[K] BC γ DA :=
  tensorLift (R := B) Algebra.TensorProduct.includeLeftRingHom
    ((Algebra.TensorProduct.includeRight : BC γ DA →ₐ[K] K₁ ⊗[K] BC γ DA).toRingHom.comp
      (Algebra.TensorProduct.includeRight : DA →ₐ[B] BC γ DA).toRingHom) (by
    apply RingHom.ext; intro b
    rw [RingHom.comp_apply, hBK, RingHom.comp_apply]
    show algebraMap K K₁ (γ b) ⊗ₜ[K] (1 : BC γ DA) = (1 : K₁) ⊗ₜ[K] ((1 : Over γ) ⊗ₜ[B] algebraMap B DA b)
    rw [algebraMap_tmul_one, algebraMap_bc, tmul_one_bc])
theorem bwd₂_tmul (a : K₁) (d : DA) :
    bwd₂ γ hBK (a ⊗ₜ[B] d) = (a ⊗ₜ[K] (1 : BC γ DA)) * ((1 : K₁) ⊗ₜ[K] ((1 : Over γ) ⊗ₜ[B] d)) := by
  unfold bwd₂
  exact tensorLift_tmul _ _ _ a d
theorem bwd₂_comp_vE :
    (bwd₂ γ hBK).comp (vE γ (algebraMap K K₁) hBK) =
      (Algebra.TensorProduct.includeRight : BC γ DA →ₐ[K] K₁ ⊗[K] BC γ DA).toRingHom := by
  apply ringHom_ext (A := Over γ)
  · intro (a : K)
    change (bwd₂ γ hBK) ((vE γ (algebraMap K K₁) hBK) (ov γ a ⊗ₜ[B] (1 : DA))) = _
    rw [vE_tmul, bwd₂_tmul, one_tmul_one_bc, mul_one, algebraMap_tmul_one, algebraMap_bc]
    rfl
  · intro d
    rw [RingHom.comp_apply, show (1 : Over γ) = ov γ 1 from rfl, vE_tmul, map_one, bwd₂_tmul,
      ← Algebra.TensorProduct.one_def, one_mul]
    rfl
def equiv₂ : K₁ ⊗[K] BC γ DA ≃+* K₁ ⊗[B] DA :=
  RingEquiv.ofRingHom (fwd₂ γ hBK) (bwd₂ γ hBK) (by
    apply ringHom_ext
    · intro a
      rw [RingHom.comp_apply, bwd₂_tmul, one_tmul_one_bc, mul_one, fwd₂_tmul, map_one, mul_one]
      rfl
    · intro d
      rw [RingHom.comp_apply, bwd₂_tmul, ← Algebra.TensorProduct.one_def, one_mul, fwd₂_tmul,
        show (1 : Over γ) = ov γ 1 from rfl, vE_tmul, map_one]
      simp [Algebra.TensorProduct.tmul_mul_tmul]) (by
    apply ringHom_ext
    · intro a
      rw [RingHom.comp_apply, fwd₂_tmul, map_one, mul_one, bwd₂_tmul, one_tmul_one_bc, mul_one]
      rfl
    · intro z
      rw [RingHom.comp_apply, fwd₂_tmul, ← Algebra.TensorProduct.one_def, one_mul,
        ← RingHom.comp_apply, bwd₂_comp_vE]
      rfl)
end SecondIso
end GlobalTheory.KeyOriginTransport
namespace GlobalTheory.KeyOriginTransport
open GlobalTheory.KeyOriginBC
end GlobalTheory.KeyOriginTransport
namespace GlobalTheory.KeyOriginTransport
open GlobalTheory.KeyOriginBC
end GlobalTheory.KeyOriginTransport


