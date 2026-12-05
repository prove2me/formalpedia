-- Prove2me | solution 1 for GlobalTheory.LevelHecke.PairToLevel.stabFun_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T22:49:38.244826+00:00
-- url     : https://prove2.me/submissions/fbd60eeb-a40f-4e70-a87e-704421d52017

import Mathlib
import Definitions.hex_36.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GlESymmApply
import Definitions.hex_2e.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryCompletionMapsDualLattices
import Definitions.hex_86.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DualLatticeBidual
import Definitions.hex_7c.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassLatticeSupPrimeDualLocalizationEq
import Definitions.hex_de.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalUnitaryPairToPairComponentMemLocalLevel
import Theorems.hex_85.hex_37.Thm_GlobalTheory_LevelHecke_PairToLevel_span_fun
import Theorems.hex_4d.hex_49.Thm_GlobalTheory_LevelHecke_PairToLevel_unit_fun
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_8e.hex_8a.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rlv_incl_smul
import Theorems.hex_c5.hex_d3.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rlv_latS_mulLat
import Theorems.hex_aa.hex_3b.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rlv_map_inv_mul
import Theorems.hex_bb.hex_6e.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rlv_mulLat_inv
import Theorems.hex_75.hex_5f.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rlv_unit
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.L2.Forms Formalism.UG Formalism.L2.GlobalTheoryTheory.LocalLatticeBases NumberField IsDedekindDomain Matrix GlobalTheory.LevelHecke
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LevelHecke GlobalTheory.LevelHecke.PairToLevel
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000
namespace GlobalTheory.LevelHecke.PairToLevel
theorem _root_.solution {n : ℕ} (v : HeightOneSpectrum (𝓞 F)) {L1 L2 : Submodule (𝓞 E) (Fin n → E)}
    {M : Type} [AddCommGroup M] [Module (intV E v) M]
    (Λ : Submodule (intV E v) (Fin n → E ⊗[F] v.adicCompletion F)) (f : Λ →ₗ[intV E v] M)
    (y1 y2 : GL (Fin n) (E ⊗[F] v.adicCompletion F))
    (hy1 : ∀ x, x ∈ latS (F := F) (v.adicCompletion F) (intV E v) L1 ↔ (y1⁻¹).1 *ᵥ x ∈ Λ)
    (hy2 : ∀ x, x ∈ latS (F := F) (v.adicCompletion F) (intV E v) L2 ↔ (y2⁻¹).1 *ᵥ x ∈ Λ)
    (g : GL (Fin n) E)
    (hle : latS (F := F) (v.adicCompletion F) (intV E v) (mulLat g.1 L2) ≤
      latS (F := F) (v.adicCompletion F) (intV E v) L1)
    (hge : latS (F := F) (v.adicCompletion F) (intV E v) L1 ≤
      latS (F := F) (v.adicCompletion F) (intV E v) (mulLat g.1 L2))
    (hf : ∀ z ∈ L2, ∃ r : 𝓞 F, r ∉ v.asIdeal ∧ ∃ h1 h2,
      f ⟨(y1⁻¹).1 *ᵥ (fun a => inclE (F := F) (v.adicCompletion F) ((g.1 *ᵥ (algebraMap (𝓞 F) (𝓞 E) r • z)) a)), h1⟩ =
      f ⟨(y2⁻¹).1 *ᵥ (fun a => inclE (F := F) (v.adicCompletion F) ((algebraMap (𝓞 F) (𝓞 E) r • z) a)), h2⟩) :
    y1⁻¹ * bc (inclE (F := F) (v.adicCompletion F)) g * y2 ∈ stabFun Λ f := by
  have hG : ∀ x, (y1⁻¹ * bc (inclE (F := F) (v.adicCompletion F)) g * y2).1 *ᵥ x =
      (y1⁻¹).1 *ᵥ ((g.1.map (inclE (F := F) (v.adicCompletion F))) *ᵥ (y2.1 *ᵥ x)) := by
    intro x
    rw [Units.val_mul, Units.val_mul, ← mulVec_mulVec, ← mulVec_mulVec]
    rfl
  have hc : ∀ w, (y2⁻¹).1 *ᵥ (y2.1 *ᵥ w) = w := by
    intro w
    rw [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]
  have hY2 : ∀ w, w ∈ Λ ↔ y2.1 *ᵥ w ∈ latS (F := F) (v.adicCompletion F) (intV E v) L2 := by
    intro w
    rw [hy2, hc]
  refine ⟨fun x => ?_, fun x => ?_⟩
  · rw [hG]
    constructor
    · intro hx
      exact (hy1 _).1 (hle (rlv_latS_mulLat v _ L2 _ ((hY2 x).1 hx)))
    · intro hx
      have h1 := (hy1 _).2 hx
      have h2 := rlv_latS_mulLat v (g⁻¹).1 _ _ (hge h1)
      rw [rlv_mulLat_inv, rlv_map_inv_mul] at h2
      exact (hY2 x).2 h2
  · have hx2 : y2.1 *ᵥ x.1 ∈ Submodule.span (intV E v)
        ((fun x i => inclE (F := F) (v.adicCompletion F) (x i)) '' (L2 : Set (Fin n → E))) := by
      have := (hY2 x.1).1 x.2
      unfold latS at this
      exact this
    have key := span_fun Λ f ((y1⁻¹).1 * g.1.map (inclE (F := F) (v.adicCompletion F))) (y2⁻¹).1
      ((fun (x : Fin n → E) (i : Fin n) => inclE (F := F) (v.adicCompletion F) (x i)) '' (L2 : Set (Fin n → E))) ?_ (y2.1 *ᵥ x.1) hx2
    · obtain ⟨h1, h2, key⟩ := key
      convert key using 2
      · apply Subtype.ext
        show (y1⁻¹ * bc (inclE (F := F) (v.adicCompletion F)) g * y2).1 *ᵥ x.1 = _
        rw [hG, mulVec_mulVec]
      · exact Subtype.ext (hc _).symm
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨r, hr, h1, h2, hf⟩ := hf z hz
      obtain ⟨s, hs, hsr⟩ := rlv_unit (E := E) v r hr
      refine unit_fun Λ f _ _ _
        (fun a => inclE (F := F) (v.adicCompletion F) ((algebraMap (𝓞 F) (𝓞 E) r • z) a)) ⟨s, hs⟩ ?_ ?_
      · funext i
        show inclE (F := F) (v.adicCompletion F) (z i) = s * inclE (F := F) (v.adicCompletion F) (((algebraMap (𝓞 F) (𝓞 E) r) • z) i)
        rw [Pi.smul_apply, rlv_incl_smul]
        calc inclE (F := F) (v.adicCompletion F) (z i) = inclE (F := F) (v.adicCompletion F) (z i) * 1 := (mul_one _).symm
          _ = _ := by rw [← hsr]; ring
      · have e : ((y1⁻¹).1 * g.1.map (inclE (F := F) (v.adicCompletion F))) *ᵥ
            (fun a => inclE (F := F) (v.adicCompletion F) ((algebraMap (𝓞 F) (𝓞 E) r • z) a)) =
            (y1⁻¹).1 *ᵥ (fun a => inclE (F := F) (v.adicCompletion F) ((g.1 *ᵥ (algebraMap (𝓞 F) (𝓞 E) r • z)) a)) := by
          rw [← mulVec_mulVec]
          congr 1
          funext i
          exact (RingHom.map_mulVec _ _ _ _).symm
        refine ⟨e ▸ h1, h2, ?_⟩
        rw [← hf]
        congr 1
        exact Subtype.ext e
end GlobalTheory.LevelHecke.PairToLevel
