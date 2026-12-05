-- Prove2me | solution 1 for GlobalTheory.T.twistedCentralizer_eq_map_normOneTorus
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:20:34.643855+00:00
-- url     : https://prove2.me/submissions/f51d66da-bbfd-4d15-9277-f68ac7c50be2

import Mathlib
import Definitions.hex_7a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedCentralizerEqMapNormOneTorus
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_44.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulHomInjective
import Definitions.hex_64.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedCentralizerEqMapNormOneTorusStatement
import Theorems.hex_9a.hex_b3.Thm_GlobalTheory_TwOrbCent_crd_zero
import Theorems.hex_d1.hex_7b.Thm_GlobalTheory_TwOrbCent_isometry_eq_mul
import Theorems.hex_5f.hex_88.Thm_GlobalTheory_TwOrbCent_mem_twCent_iff
import Theorems.hex_54.hex_a5.Thm_GlobalTheory_TwOrbCent_ofCrd_add
import Theorems.hex_b3.hex_85.Thm_GlobalTheory_TwOrbCent_sf_crd
import Theorems.hex_08.hex_cf.Thm_GlobalTheory_TwOrbLat_crd_add
import Theorems.hex_e2.hex_f3.Thm_GlobalTheory_TwOrbLat_crd_injective
import Theorems.hex_1c.hex_e3.Thm_GlobalTheory_TwOrbLat_crd_mul
import Theorems.hex_88.hex_9c.Thm_GlobalTheory_TwOrbLat_crd_ofCrd
import Theorems.hex_8f.hex_e1.Thm_GlobalTheory_TwOrbLat_crd_smul
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
namespace GlobalTheory.TwOrbCent
open GlobalTheory.UnitLemma GlobalTheory.TwOrbLat
theorem twCent_eq_map : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (w : Pl E), ¬ IsSplitAt w → ∀ (K : GlobalTheory.UnitLemma.UQ) (e : K.E ≃+* w.adicCompletion E), (∀ x, e (K.c x) = cj w (e x)) → ∀ (a : ℕ) (B : GlobalTheory.UnitLemma.InvAlg K), B.P.Separable → ∀ (β : B.Aˣ) (ε : B.A), (ε = 1 ∨ ε = -1) → B.σ (β : B.A) = β * (ε * B.g) → ∀ (b : Module.Basis (Fin a) K.E B.A) (δ : GLw a w), (∀ i j, ((δ.val * GlobalTheory.Tw.Phi a (w.adicCompletion E))⁻¹)ᵀ i j = e (B.herm β (b i) (b j))) → twCent (thL a w) δ = B.T.map (GlobalTheory.TwOrbLat.mulGL e b) := by
  intro E _ _ _ w hw K e he a B hP β ε hε hβ b δ hG
  have hth : thL a w = thetaGL a (cj w) := by
    unfold thL
    rw [if_neg hw]
  rw [hth]
  have hs := sf_crd e b (cj w) he _ (β : B.A) hG
  ext g
  rw [mem_twCent_iff, Subgroup.mem_map]
  constructor
  · intro hg
    let φ : B.A →+ B.A :=
      { toFun := fun y => ofCrd e b (g.val *ᵥ crd e b y)
        map_zero' := by
          apply crd_injective e b
          rw [crd_ofCrd, crd_zero, Matrix.mulVec_zero]
        map_add' := fun y z => by
          rw [crd_add, Matrix.mulVec_add, ofCrd_add] }
    have hcφ : ∀ y, crd e b (φ y) = g.val *ᵥ crd e b y := fun y => crd_ofCrd e b _
    have hsm : ∀ (c : K.E) y, φ (c • y) = c • φ y := by
      intro c y
      apply crd_injective e b
      rw [hcφ, crd_smul, crd_smul, hcφ, Matrix.mulVec_smul]
    have hsurj : Function.Surjective φ := by
      intro y'
      refine ⟨ofCrd e b ((g⁻¹ : GLw a w).val *ᵥ crd e b y'), ?_⟩
      apply crd_injective e b
      rw [hcφ, crd_ofCrd, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
    have hφ : ∀ y z, B.herm β (φ y) (φ z) = B.herm β y z := by
      intro y z
      apply e.injective
      rw [← hs, ← hs, hcφ, hcφ, hg]
    obtain ⟨h1, h2⟩ := isometry_eq_mul B hP β ε hε hβ φ hsm hsurj hφ
    refine ⟨Units.mkOfMulEqOne (φ 1) (B.σ (φ 1)) h1, h1, ?_⟩
    apply Units.ext
    change mulHom e b (φ 1) = g.val
    apply Matrix.toLin'.injective
    refine LinearMap.ext fun v => ?_
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← crd_ofCrd e b v, ← crd_mul, ← h2, hcφ]
  · rintro ⟨t, ht, rfl⟩ u v
    change sf (cj w) _ (mulHom e b (t : B.A) *ᵥ u) (mulHom e b (t : B.A) *ᵥ v) = _
    rw [← crd_ofCrd e b u, ← crd_ofCrd e b v, ← crd_mul, ← crd_mul, hs, hs]
    congr 1
    have ht' : (t : B.A) * B.σ (t : B.A) = 1 := ht
    simp only [InvAlg.herm, map_mul]
    congr 1
    calc (β : B.A) * ((t : B.A) * ofCrd e b u) * (B.σ (t : B.A) * B.σ (ofCrd e b v))
        = (β : B.A) * ofCrd e b u * B.σ (ofCrd e b v) * ((t : B.A) * B.σ (t : B.A)) := by ring
      _ = _ := by rw [ht', mul_one]
end GlobalTheory.TwOrbCent
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option maxHeartbeats 1000000
theorem solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (w : Pl E), ¬ IsSplitAt w → ∀ (K : GlobalTheory.UnitLemma.UQ) (e : K.E ≃+* w.adicCompletion E), (∀ x, e (K.c x) = cj w (e x)) → ∀ (a : ℕ) (B : GlobalTheory.UnitLemma.InvAlg K), B.P.Separable → ∀ (β : B.Aˣ) (ε : B.A), (ε = 1 ∨ ε = -1) → B.σ (β : B.A) = β * (ε * B.g) → ∀ (b : Module.Basis (Fin a) K.E B.A) (δ : GLw a w), (∀ i j, ((δ.val * GlobalTheory.Tw.Phi a (w.adicCompletion E))⁻¹)ᵀ i j = e (B.herm β (b i) (b j))) → twCent (thL a w) δ = B.T.map (GlobalTheory.TwOrbLat.mulGL e b) := by
  first | exact @GlobalTheory.TwOrbCent.twCent_eq_map | exact GlobalTheory.TwOrbCent.twCent_eq_map | (intros; apply GlobalTheory.TwOrbCent.twCent_eq_map <;> assumption)
