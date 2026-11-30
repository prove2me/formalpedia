-- Prove2me | solution 1 for GlobalTheory.MemN.GoodEx.Gen.apart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:15:24.213948+00:00
-- url     : https://prove2.me/submissions/ba05f0f5-080c-40b0-acef-99578be18673

import Mathlib
import Definitions.hex_e6.hex_50.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodChi
import Definitions.hex_d9.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_FrobeniusTorusMinpolyDegreeRootPowerSum
import Definitions.hex_c5.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CentralBinomLePowCardPrimesBetween
import Definitions.hex_78.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPrimeWindow
import Theorems.hex_18.hex_a9.Thm_GlobalTheory_MemN_GoodEx_exists_pow_eq
import Theorems.hex_52.hex_ce.Thm_GlobalTheory_MemN_GoodEx_finOrder
import Theorems.hex_c5.hex_1d.Thm_GlobalTheory_MemN_GoodEx_mem_roots_minpoly
import Theorems.hex_2e.hex_9f.Thm_GlobalTheory_MemN_GoodEx_Gen_root_ne
import Theorems.hex_c6.hex_a5.Thm_GlobalTheory_MemN_GoodEx_Gen_exc
import Theorems.hex_da.hex_ad.Thm_Reformulated_AutPerF_IsUnitBall_exists_pow_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Formalism.CyclotomicNorms
open GlobalTheory GlobalTheory.MemN GlobalTheory.MemN.GoodEx
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.MemN.GoodEx
namespace Gen
theorem _root_.solution {d : ℕ} {T : Finset (ZMod g)ˣ} {x y z : Fbar g} (h : Gen d T x) {l : ℕ} (hl : l.Prime)
    (hn : ¬ Exc g d l) (hy : y ∈ rootsBar (minpoly (ZMod g) x)) (hz : z ∈ rootsBar (minpoly (ZMod g) x))
    (he : primeToPart l y = primeToPart l z) : y = z := by
  obtain ⟨s, hs⟩ := exists_pow_eq hl (finOrder (h.root_ne hy)) (finOrder (h.root_ne hz)) he
  clear he
  obtain ⟨i, hi, hyi⟩ := mem_roots_minpoly hy
  obtain ⟨j, hj, hzj⟩ := mem_roots_minpoly hz
  rw [h.2.1] at hi hj
  wlog hij : i ≤ j generalizing y z i j
  · exact (this hz hy hs.symm j hj hzj i hi hyi (by omega)).symm
  rcases hij.eq_or_lt with rfl | hij
  · rw [hyi, hzj]
  · refine absurd (h.exc (s := s) (a := j - i) hl hy (by omega) (by omega) ?_) hn
    rw [pow_right_comm, hs, hyi, hzj, ← pow_mul x, ← pow_add, Nat.add_sub_cancel' hij.le]
end Gen
end GlobalTheory.MemN.GoodEx
