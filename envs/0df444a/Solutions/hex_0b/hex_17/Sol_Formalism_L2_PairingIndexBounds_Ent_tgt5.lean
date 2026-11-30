-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Ent.tgt5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:45:59.914664+00:00
-- url     : https://prove2.me/submissions/07123232-fd48-4b5b-a22c-54ce47c49daa

import Definitions.hex_f4.hex_ad.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_InterpolationHolds
import Definitions.hex_1f.hex_05.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_FockRSmulLeft
import Theorems.hex_f5.hex_4c.Thm_Formalism_L2_PairingIndexBounds_Ent_map_cN
import Theorems.hex_20.hex_c9.Thm_Formalism_L2_PairingIndexBounds_Ent_fockR_sum_left
import Theorems.hex_6b.hex_25.Thm_Formalism_L2_PairingIndexBounds_Ent_tgt3
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3b.hex_78.Thm_Formalism_L2_G_Model_TS_Top_fockRMap
import Theorems.hex_d0.hex_bf.Thm_Formalism_L2_G_Model_TS_fockR_smul_left
import Theorems.hex_5e.hex_f7.Thm_Formalism_L2_G_Model_TS_fockR_sum_left


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.L2.G.Model.TS Formalism.MainNotions.G
variable {O K Kc : Type} [CommRing O] [IsDomain O] [IsPrincipalIdealRing O] [Field K] [Algebra O K] [IsFractionRing O K]
  [CharZero K] [Field Kc] [Algebra K Kc]
  {B τ : Type} [Fintype B] [DecidableEq B] {n : ℕ} (em : B → Fin n × Fin n → τ)
  (hem : Function.Injective fun x : B × (Fin n × Fin n) => em x.1 x.2)
  (ν : B → Fin n → ℕ) (hν : ∀ b, Antitone (ν b))
  (h hi : B → Matrix (Fin n) (Fin n) K) (hh : ∀ b, hi b * h b = 1)
  (M : AddSubgroup Kc)
  (ι : B → Type) [∀ b, Fintype (ι b)] [∀ b, DecidableEq (ι b)]
  (e e' : ∀ b, ι b → MvPolynomial (Fin n × Fin n) K)
include hem hh
namespace Formalism.L2.PairingIndexBounds.Ent
theorem _root_.solution (hFP : FockProd)
    (hee : ∀ b i k, fockR (e b i) (e' b k) = if i = k then fockR (hw K le_rfl (ν b)) (hw K le_rfl (ν b)) else 0)
    (a : (∀ b, ι b) → Kc) (k : ∀ b, ι b) :
    fockR (∑ i, a i • map (algebraMap K Kc) (Ei em hi ι e i)) (map (algebraMap K Kc) (Ei' em h ι e' k)) =
      a k * ∏ b, cN Kc (ν b) := by
  rw [fockR_sum_left, Finset.sum_eq_single k]
  · rw [fockR_smul_left, Top.fockRMap, tgt3 em hem ν h hi hh ι e e' hFP hee, if_pos rfl, map_prod]
    congr 1
    exact Finset.prod_congr rfl fun b _ => map_cN K Kc _ _
  · intro i _ hik
    rw [fockR_smul_left, Top.fockRMap, tgt3 em hem ν h hi hh ι e e' hFP hee, if_neg hik, map_zero, mul_zero]
  · intro hk; exact absurd (Finset.mem_univ k) hk
end Formalism.L2.PairingIndexBounds.Ent
