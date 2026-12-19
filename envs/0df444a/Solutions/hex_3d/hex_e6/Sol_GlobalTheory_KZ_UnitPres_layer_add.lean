-- Prove2me | solution 1 for GlobalTheory.KZ.UnitPres.layer_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T18:26:33.917022+00:00
-- url     : https://prove2.me/submissions/a70942f7-269d-4f72-a4c8-62a04508c166

import Mathlib
import Definitions.hex_53.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTPresNuOfPolys
import Definitions.hex_bf.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IwSys2
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
import Definitions.hex_b0.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormLeOneOfIsIntegral
import Definitions.hex_22.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsKummerElementFixedFieldClosedSubgroup
import Definitions.hex_b1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPolynomialPrimitiveRootOfCyclotomicInertia
import Definitions.hex_0d.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsClosedInertiaCyclotomicKernel
import Definitions.hex_59.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationPrimitiveRootSubOnePowTotient
import Definitions.hex_1e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ApplyProdInv
import Definitions.hex_c2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHtPresNu7
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_df.hex_15.Thm_GlobalTheory_KS_InvHom_inv_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ
open scoped Matrix
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.UnitPres
open GlobalTheory.KumUnit
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.KZ.UnitPres
theorem _root_.solution {c : Coef l} {A : ValuationSubring Ω} {ν : G ℚ Ω → (Qbar l)ˣ} {r : ℕ}
    {z : G ℚ Ω → (ZMod (l ^ r))ˣ → Qbar l} (hz : Layer2 c A ν r z) {s t : G ℚ Ω} (hs : s ∈ Dec (F := ℚ) A)
    (ht : t ∈ Dec (F := ℚ) A) (hc : cycMod ℚ Ω l r s = 1) : z (s * t) 1 = z s 1 + (ν s : Qbar l) * z t 1 := by
  have h := hz.2 s hs t ht 1
  rwa [hc, inv_one, mul_one] at h
end GlobalTheory.KZ.UnitPres
