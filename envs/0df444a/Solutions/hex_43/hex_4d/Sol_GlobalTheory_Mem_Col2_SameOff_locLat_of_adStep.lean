-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.SameOff.locLat_of_adStep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T13:16:34.817403+00:00
-- url     : https://prove2.me/submissions/38703e2a-eaa1-4730-98e4-00aa96e7ff07

import Mathlib
import Definitions.hex_aa.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemSmulLk
import Definitions.hex_4e.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemStabGLAdeleIff
import Definitions.hex_a3.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdelicLatticeCompletionLocalGlobal
import Definitions.hex_f3.hex_09.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EmbHInjective
import Definitions.hex_aa.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MulVecMemLocLatIffOfFrame
import Definitions.hex_00.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMulEqInteger
import Definitions.hex_92.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicConjugateCharacterStandardForms
import Theorems.hex_32.hex_a9.Thm_GlobalTheory_Mem_Col2_SameOff_mem_latS_mulLat
import Theorems.hex_42.hex_4a.Thm_GlobalTheory_Mem_Col2_SameOff_mem_locLat_iff_adelic
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_c1.hex_a3.Thm_Formalism_UG_P_afsplit_inj
import Theorems.hex_55.hex_b5.Thm_Formalism_UG_P_afsplit_prV_IE_ne
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_bb.hex_5f.Thm_GlobalTheory_LatticeStabLocal_prV_mulVec
import Theorems.hex_03.hex_fd.Thm_GlobalTheory_ThetaMove_Dom_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.HAt Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.SameOff
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
namespace GlobalTheory.Mem.Col2.SameOff
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (U : Subgroup (GL (Fin n) (E ⊗[F] FiniteAdeleRing (𝓞 F) F))) (Lb lat lat' : Submodule (𝓞 E) (Fin n → E)) (y y' : GL (Fin n) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) (γ : GL (Fin n) E) (v w : HeightOneSpectrum (𝓞 F)), Module.Finite (𝓞 E) Lb → Module.Finite (𝓞 E) lat → Module.Finite (𝓞 E) lat' → (∀ κ ∈ U, ∀ X : Fin n → E ⊗[F] FiniteAdeleRing (𝓞 F) F, X ∈ Formalism.UG.latS (F := F) (FiniteAdeleRing (𝓞 F) F) (Formalism.UG.tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (Formalism.UG.intOE E) (Formalism.UG.intAd F)) Lb ↔ (κ : Matrix (Fin n) (Fin n) _) *ᵥ X ∈ Formalism.UG.latS (F := F) (FiniteAdeleRing (𝓞 F) F) (Formalism.UG.tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (Formalism.UG.intOE E) (Formalism.UG.intAd F)) Lb) → (∀ X : Fin n → E ⊗[F] FiniteAdeleRing (𝓞 F) F, X ∈ Formalism.UG.latS (F := F) (FiniteAdeleRing (𝓞 F) F) (Formalism.UG.tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (Formalism.UG.intOE E) (Formalism.UG.intAd F)) lat ↔ (y⁻¹).1 *ᵥ X ∈ Formalism.UG.latS (F := F) (FiniteAdeleRing (𝓞 F) F) (Formalism.UG.tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (Formalism.UG.intOE E) (Formalism.UG.intAd F)) Lb) → (∀ X : Fin n → E ⊗[F] FiniteAdeleRing (𝓞 F) F, X ∈ Formalism.UG.latS (F := F) (FiniteAdeleRing (𝓞 F) F) (Formalism.UG.tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (Formalism.UG.intOE E) (Formalism.UG.intAd F)) lat' ↔ (y'⁻¹).1 *ᵥ X ∈ Formalism.UG.latS (F := F) (FiniteAdeleRing (𝓞 F) F) (Formalism.UG.tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (Formalism.UG.intOE E) (Formalism.UG.intAd F)) Lb) → Formalism.L2.Herm.AdStep σ J U y y' γ v → w ≠ v → ∀ z : Fin n → E ⊗[F] w.adicCompletion F, z ∈ GlobalTheory.IndefiniteRowSideFullHecke.SplittingProjection.locLat w (Formalism.L2.Forms.mulLat γ.1 lat') ↔ z ∈ GlobalTheory.IndefiniteRowSideFullHecke.SplittingProjection.locLat w lat := by
  intro F E _ _ _ _ _ σ n J U Lb lat lat' y y' γ v w hLb hl hl' hU hy hy' hS hw z
  obtain ⟨κ, hκ, η, -, hη, e⟩ := hS
  have hfin : Module.Finite (𝓞 E) (Formalism.L2.Forms.mulLat γ.1 lat') :=
    Module.Finite.iff_fg.2 ((Module.Finite.iff_fg.1 hl').map _)
  rw [mem_locLat_iff_adelic w _ hfin, mem_locLat_iff_adelic w _ hl, mem_latS_mulLat, hy, hy', hU κ hκ]
  set X : Fin n → E ⊗[F] FiniteAdeleRing (𝓞 F) F := fun i => Formalism.UG.P.afsplitIE w (z i) with hX
  have e1 : κ * y'⁻¹ * (Formalism.UG.bc (Formalism.UG.inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) γ)⁻¹ = η⁻¹ * y⁻¹ := by
    rw [mul_assoc, ← _root_.mul_inv_rev, e]; group
  have e2 : (η⁻¹).1 *ᵥ ((y⁻¹).1 *ᵥ X) = (y⁻¹).1 *ᵥ X := by
    funext i
    rw [← sub_eq_zero]
    refine Formalism.UG.P.afsplit_inj _ fun p => ?_
    rw [map_sub, sub_eq_zero]
    refine (congrFun (GlobalTheory.LatticeStabLocal.prV_mulVec p _ _) i).trans ?_
    by_cases hp : p = w
    · subst hp
      have h1 : (η⁻¹).1.map (prV (E := E) p) = (Formalism.UG.bc (prV (E := E) p) η⁻¹).1 := rfl
      rw [h1, map_inv, hη p hw, inv_one, Units.val_one, Matrix.one_mulVec]
    · have h0 : (fun i => prV (E := E) p (((y⁻¹).1 *ᵥ X) i)) = 0 := by
        rw [GlobalTheory.LatticeStabLocal.prV_mulVec, show (fun i => prV (E := E) p (X i)) = 0 from
          funext fun i => Formalism.UG.P.afsplit_prV_IE_ne w p hp _, Matrix.mulVec_zero]
      rw [h0, Matrix.mulVec_zero]
      exact (congrFun h0 i).symm
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Units.val_mul, ← Units.val_mul, e1, Units.val_mul,
    ← Matrix.mulVec_mulVec, e2]
end GlobalTheory.Mem.Col2.SameOff
