-- Prove2me | solution 1 for GlobalTheory.UnramIdem.tilt_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T16:35:33.220156+00:00
-- url     : https://prove2.me/submissions/bc75a03c-3941-44cc-aa0c-3ab01bee8688

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_68.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootOfUnityPrimeToTeichmullerLift
import Definitions.hex_15.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSumRootsOfUnity
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_6e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedIntegersTensorEqLetterwiseProductAinf
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL Polynomial
open scoped Formalism.Per
open GlobalTheory GlobalTheory.UnramIdem
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.UnramIdem
theorem _root_.solution {c : Om l} {m M k : ℕ} (hl : ¬ l ∣ M) (hm : m ∣ M) {x y : OCb l}
    (hx : IsTiltOf c M x) (hy : IsTiltOf (c ^ k) m y) : y = x ^ k := by
  refine Perfection.ext fun n => ?_
  obtain ⟨a, a1, a2, a3⟩ := hx n
  obtain ⟨b, b1, b2, b3⟩ := hy n
  change PreTilt.coeff n y = PreTilt.coeff n (x ^ k)
  rw [map_pow, a3, b3, ← map_pow]
  congr 1
  have hcop : Nat.Coprime (l ^ n) M := (((Fact.out : l.Prime).coprime_iff_not_dvd).2 hl).pow_left n
  have e1 : b ^ l ^ n = (a ^ k) ^ l ^ n := by
    rw [← pow_mul, mul_comm, pow_mul]
    apply Subtype.ext
    have := map_pow (algebraMap (Om l) ℂ_[l]) c k
    rw [SubmonoidClass.coe_pow, SubmonoidClass.coe_pow, SubmonoidClass.coe_pow, a1, b1]
    exact this
  have e2 : b ^ M = 1 := by
    obtain ⟨d, rfl⟩ := hm
    rw [pow_mul, b2, one_pow]
  have e3 : (a ^ k) ^ M = 1 := by rw [← pow_mul, mul_comm, pow_mul, a2, one_pow]
  have hM : 0 < M := Nat.pos_of_ne_zero (by rintro rfl; exact hl (dvd_zero _))
  have hmod := Nat.ModEq.pow_totient hcop
  obtain ⟨r, hr⟩ : ∃ r, M.totient = r + 1 := ⟨_, (Nat.sub_add_cancel (Nat.totient_pos.2 hM)).symm⟩
  have f1 := pow_eq_pow_of_modEq hmod e2
  have f2 := pow_eq_pow_of_modEq hmod e3
  rw [hr, pow_succ', pow_mul, pow_one] at f1 f2
  rw [← f1, e1, f2]
end GlobalTheory.UnramIdem
