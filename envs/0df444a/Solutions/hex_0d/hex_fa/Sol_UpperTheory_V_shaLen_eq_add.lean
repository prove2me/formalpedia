-- Prove2me | solution 1 for UpperTheory.V.shaLen_eq_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T03:43:27.540399+00:00
-- url     : https://prove2.me/submissions/8016dbe2-a019-4fe4-9771-9b0511a157af

import Definitions.hex_46.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PartsConj
import Definitions.hex_80.hex_ef.Def_Development_AutomorphicArithmetic_CharacterBoxes_ExistsPageN
import Definitions.hex_8e.hex_95.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LengthEqAddEigen
import Theorems.hex_c1.hex_87.Thm_UpperTheory_V_length_eq_add_eigen
import Theorems.hex_52.hex_eb.Thm_UpperTheory_V_cAct_cAct
import Theorems.hex_45.hex_a7.Thm_UpperTheory_V_cAct_mem_Sha
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.Top
open UpperTheory UpperTheory.V
variable {E Ω : Type} [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {l : ℕ} [Fact l.Prime]
namespace UpperTheory.V
theorem _root_.solution (hl : l ≠ 2) (D : LData E Ω l) (e : ℕ) : shaLen D e = plusLen D e + minusLen D e := by
  have h2 : IsUnit (2 : ℤ_[l]) := by
    by_contra hn
    have hmem : (2 : ℤ_[l]) ∈ IsLocalRing.maximalIdeal ℤ_[l] :=
      (IsLocalRing.mem_maximalIdeal _).mpr hn
    rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_ofNat] at hmem
    have h3 : ((2 : ℕ) : ZMod l) = 0 := by simpa using hmem
    rw [ZMod.natCast_eq_zero_iff] at h3
    exact hl ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h3)
  have hs : ((-1 : ℤ_[l]) ^ e) * ((-1) ^ e) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have key := length_eq_add_eigen h2 (Sha D e) (cAct D e) (fun x hx => cAct_mem_Sha D e hx)
    (cAct_cAct D e) _ hs
  have hneg : -((-1 : ℤ_[l]) ^ e) = (-1) ^ (e + 1) := by rw [pow_succ, mul_neg_one]
  rw [hneg] at key
  exact key
end UpperTheory.V
