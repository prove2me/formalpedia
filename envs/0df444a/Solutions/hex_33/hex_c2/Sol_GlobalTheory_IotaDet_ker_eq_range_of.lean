-- Prove2me | solution 1 for GlobalTheory.IotaDet.ker_eq_range_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:47:32.188505+00:00
-- url     : https://prove2.me/submissions/5a40309d-6068-4ff5-aad6-fdd3ed86cc70

import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_c3.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FontaineAinfLocalDomainXiAdicOrderStatement
import Definitions.hex_14.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulMemRange
import Definitions.hex_9c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharmatrixBlockDiagonal
import Definitions.hex_57.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TiltLatticeBoundSecond
import Theorems.hex_48.hex_e1.Thm_GlobalTheory_Sandwich_HodgeTateBound_range_le_ker
import Theorems.hex_e8.hex_47.Thm_GlobalTheory_Sandwich_HodgeTateBound_smul_mem_range


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open WittVector Ideal Matrix GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps
open GlobalTheory GlobalTheory.IotaDet
namespace GlobalTheory.IotaDet
theorem _root_.solution {A O C : Type} [CommRing A] [IsDomain A] [CommRing O] [Field C] [Algebra O C]
    [IsFractionRing O C] {h : ℕ} (θ : A →+* O) (hs : Function.Surjective θ) {ξ ν μ : A}
    (hker : RingHom.ker θ = Ideal.span {ξ}) (hξ : ξ ≠ 0) (hν : θ ν ≠ 0) (hμ : ξ * ν = μ)
    {F G : Matrix (Fin h) (Fin h) A} (hFG : F * G = μ • (1 : Matrix (Fin h) (Fin h) A))
    (hGF : G * F = μ • (1 : Matrix (Fin h) (Fin h) A)) :
    LinearMap.ker (Matrix.toLin' (G.map ((algebraMap O C).comp θ))) =
      LinearMap.range (Matrix.toLin' (F.map ((algebraMap O C).comp θ))) := by
  have hinj : Function.Injective (algebraMap O C) := IsFractionRing.injective O C
  haveI : Nontrivial O := (algebraMap O C).domain_nontrivial
  have hθξ : θ ξ = 0 := by
    rw [← RingHom.mem_ker, hker]; exact Ideal.mem_span_singleton_self _
  apply le_antisymm
  · intro f hf
    obtain ⟨c, hc⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors O) f
    choose g hg using hc
    have hc0 : algebraMap O C c ≠ 0 := fun h0 =>
      nonZeroDivisors.coe_ne_zero c (hinj (by rw [h0, map_zero]))
    have hgf : (algebraMap O C) ∘ g = algebraMap O C c • f := by
      funext i; simp [hg i, Algebra.smul_def]
    have mv : ∀ (X : Matrix (Fin h) (Fin h) A) (z : Fin h → O),
        (algebraMap O C) ∘ (Matrix.toLin' (X.map θ) z) =
          Matrix.toLin' (X.map ((algebraMap O C).comp θ)) ((algebraMap O C) ∘ z) := by
      intro X z; funext i
      rw [Function.comp_apply, Matrix.toLin'_apply, Matrix.toLin'_apply, RingHom.map_mulVec,
        Matrix.map_map]
      rfl
    have hg0 : g ∈ LinearMap.ker (Matrix.toLin' (G.map θ)) := by
      rw [LinearMap.mem_ker] at hf ⊢
      funext i
      apply hinj
      have := congrFun (mv G g) i
      rw [hgf, map_smul, hf] at this
      simpa using this
    obtain ⟨z, hz⟩ := HodgeTateBound.smul_mem_range θ hs hker hξ hμ hFG g hg0
    have hν0 : algebraMap O C (θ ν) ≠ 0 := fun h0 => hν (hinj (by rw [h0, map_zero]))
    refine ⟨(algebraMap O C (θ ν) * algebraMap O C c)⁻¹ • ((algebraMap O C) ∘ z), ?_⟩
    rw [map_smul, ← mv, hz]
    have : (algebraMap O C) ∘ (θ ν • g) = algebraMap O C (θ ν) • ((algebraMap O C) ∘ g) := by
      funext i; simp
    rw [this, hgf, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ (mul_ne_zero hν0 hc0), one_smul]
  · exact HodgeTateBound.range_le_ker _ (by rw [← hμ]; simp [hθξ]) hGF
end GlobalTheory.IotaDet
