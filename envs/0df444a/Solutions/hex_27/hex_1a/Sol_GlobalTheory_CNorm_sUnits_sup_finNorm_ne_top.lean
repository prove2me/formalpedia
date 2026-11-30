-- Prove2me | solution 1 for GlobalTheory.CNorm.sUnits_sup_finNorm_ne_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T22:55:06.661521+00:00
-- url     : https://prove2.me/submissions/c865c460-15a1-4d5c-9186-cf00321d5264

import Mathlib
import Definitions.hex_ef.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_MemPowSub
import Definitions.hex_09.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FirstInequalitySUnitsPrimeDegreeStatement
import Definitions.hex_d7.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitsMappingToPowersLeUnitsLocalKummerNormsStatement
import Definitions.hex_bc.hex_03.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_PowCountPlacesNotLocalPowerLeIndexStatement
import Definitions.hex_96.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SUnitsSupLocalKummerNormsNeTop
import Theorems.hex_b0.hex_7a.Thm_GlobalTheory_T_first_inequality_sUnits_prime_degree
import Theorems.hex_5a.hex_f3.Thm_GlobalTheory_T_pow_countPlacesNotLocalPower_le_index
import Theorems.hex_2b.hex_c9.Thm_GlobalTheory_T_unitsMappingToPowers_le_unitsLocalKummerNorms


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.QNorm GlobalTheory.CNorm
open scoped WithZero TensorProduct
open GlobalTheory GlobalTheory.CNorm
namespace GlobalTheory.CNorm
theorem _root_.solution : ∀ (p : ℕ) (F : Type) [Field F] [NumberField F] [IsTotallyComplex F] (ζ : F) (δ : Fˣ) (S : Finset (HeightOneSpectrum (𝓞 F))), p.Prime → IsPrimitiveRoot ζ p → AdmP p F S → δ ∈ sUnits F S → (∀ r : F, r ^ p ≠ (δ : F)) → sUnits F S ⊔ finNorm p F δ S ≠ ⊤ := by
  intro p F _ _ _ ζ δ S hp hζ hS hδ hr htop
  obtain ⟨h0, h1⟩ := GlobalTheory.T.first_inequality_sUnits_prime_degree p F ζ δ S hp hζ hS hδ hr
  obtain ⟨-, h2⟩ := GlobalTheory.T.pow_countPlacesNotLocalPower_le_index p F ζ δ S hp hζ
  have hle : kNorm p (RingHom.id F) (δ : F) ≤ finNorm p F δ S :=
    le_iInf₂ fun _ _ => (GlobalTheory.T.unitsMappingToPowers_le_unitsLocalKummerNorms p hp.pos).2 F _ _ _
  have h3 : (finNorm p F δ S).index = (finNorm p F δ S).relIndex (sUnits F S) := by
    rw [← Subgroup.relIndex_top_right, ← htop, Subgroup.relIndex_sup_right]
  have h4 := Subgroup.relIndex_le_of_le_left hle h0
  have h5 := Nat.mul_le_mul_right ((kNorm p (RingHom.id F) (δ : F)).relIndex (sUnits F S)) hp.two_le
  omega
end GlobalTheory.CNorm
