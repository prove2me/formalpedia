-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TC.ChiOffQ.clause1_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T22:50:11.065571+00:00
-- url     : https://prove2.me/submissions/f6222fa7-e4ec-475b-8772-3f87bbdd0148

import Mathlib
import Definitions.hex_a9.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartWiden
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_17.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelJCharacterEqMemberOffPlaces
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.TC.ChiOffQ
namespace GlobalTheory.Mem.Col2.TC.ChiOffQ
theorem _root_.solution {M N : Type} [Group M] [Group N] {G : Subgroup M} {A : Subgroup N} (r : M ≃* N)
    (ρ : G →* G) (α chiJ : G →* ℂˣ) (φ : A →* ℂˣ) (κ : G) (κ' : A) (k1 : A)
    (hκ' : κ'.1 = r κ.1) (hk1 : k1.1 = r (ρ κ).1) (h1 : φ k1 = α κ)
    (hJ : ∀ (x : G) (k : A), k.1 = r x.1 → φ k = chiJ x) :
    φ κ' = (α * chiJ * (chiJ.comp ρ)⁻¹) κ := by
  have h2 : φ (k1⁻¹ * κ') = chiJ ((ρ κ)⁻¹ * κ) := hJ _ _ (by
    rw [Subgroup.coe_mul, Subgroup.coe_inv, hk1, hκ', Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv])
  calc φ κ' = φ (k1 * (k1⁻¹ * κ')) := by rw [mul_inv_cancel_left]
    _ = α κ * chiJ ((ρ κ)⁻¹ * κ) := by rw [map_mul, h1, h2]
    _ = (α * chiJ * (chiJ.comp ρ)⁻¹) κ := by
      rw [map_mul, map_inv, MonoidHom.mul_apply, MonoidHom.mul_apply, MonoidHom.inv_apply, MonoidHom.comp_apply,
        mul_comm (chiJ (ρ κ))⁻¹, ← mul_assoc]
end GlobalTheory.Mem.Col2.TC.ChiOffQ
