-- Prove2me | solution 1 for GlobalTheory.Ord2.GwFin.zbar_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T17:58:16.024491+00:00
-- url     : https://prove2.me/submissions/e7008353-70d7-4a3c-8941-45d49acf346c

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_59.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SelNZero
import Definitions.hex_c6.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LocalCochainsGlueGlobal
import Definitions.hex_0d.hex_36.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisRepRankTwoTateDualMatrixMemCoefRingOfNorma
import Definitions.hex_e3.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisRepRankTwoTateDualEqOneOfMemKerUnramifiedQ
import Definitions.hex_e6.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ContinuousGaloisRepRankTwoTateDualOfOrdinaryNorm
import Definitions.hex_00.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardDualCocyclesModPrimePowUnramifiedOutsideSBou
import Theorems.hex_a6.hex_6b.Thm_GlobalTheory_Ord2_GwFin_zr_eq_zero
import Theorems.hex_3d.hex_42.Thm_GlobalTheory_Ord2_GwFin_zr_mul
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_9f.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_ker
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.GwFin
open GlobalTheory.Ord2.TwistTriv
variable {l : ℕ} [Fact l.Prime] {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (S : Finset Pl)
namespace GlobalTheory.Ord2.GwFin
theorem _root_.solution (c : Coef l) (n : ℕ) (V : R2 Ω l) (hD : ∀ s i j, mat V s i j ∈ c.O)
    (z : G ℚ Ω → Fin 2 → Qbar l) (hz : ∀ s k, z s k ∈ c.O)
    (hcoc : ∀ s t, Cv n (z (s * t)) (z s + mat V s *ᵥ z t))
    (hker : ∀ a ∈ (toGS Ω (S : Set Pl)).ker, Cv n (z a) 0) (g : G ℚ Ω) :
    zbar S c n z hz (QuotientGroup.mk g) = zr c n z hz g := by
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (NS Ω (S : Set Pl)) g
  unfold zbar
  rw [hh, zr_mul c n V hD z hz hcoc,
    zr_eq_zero c n z hz (h : G ℚ Ω) (hker _ (by rw [toGS, QuotientGroup.ker_mk']; exact h.2)), map_zero,
    add_zero]
end GlobalTheory.Ord2.GwFin
