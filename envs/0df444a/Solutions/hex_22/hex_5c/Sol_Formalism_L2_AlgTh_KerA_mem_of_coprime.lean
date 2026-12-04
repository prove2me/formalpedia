-- Prove2me | solution 1 for Formalism.L2.AlgTh.KerA.mem_of_coprime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:22:32.888919+00:00
-- url     : https://prove2.me/submissions/9cf55609-65ff-43ed-9f31-080aaec83d28

import Definitions.hex_2b.hex_4f.Def_Formalism_LocalToGlobal_AlgebraicTheory_DefsKer
import Definitions.hex_0d.hex_bd.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_ScalarConst
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_02.hex_da.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_LinearSubstitutionDiagonal
import Theorems.hex_e0.hex_f4.Thm_Formalism_L2_AlgTh_KerA_natCast_smul
import Theorems.hex_92.hex_d3.Thm_Formalism_L2_Th1_H_repsExist


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.Th1.H (matH IsLat IsReps opU sumU taylorMv relIdx imgLat repsExist)
open Formalism.L2.Th1.G (linSub)
open Formalism.L2.AlgTh.KerA
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
namespace Formalism.L2.AlgTh.KerA
theorem _root_.solution {Λ : AddSubgroup V} {m₁ m₂ : ℕ} (hcop : Nat.Coprime m₁ m₂) {w : V}
    (h1 : ((m₁ : ℂ)) • w ∈ Λ) (h2 : ((m₂ : ℂ)) • w ∈ Λ) : w ∈ Λ := by
  have hg : (Nat.gcdA m₁ m₂) * (m₁ : ℤ) + (Nat.gcdB m₁ m₂) * (m₂ : ℤ) = 1 := by
    have h := Nat.gcd_eq_gcd_ab m₁ m₂
    rw [hcop.gcd_eq_one] at h
    push_cast at h
    linarith
  have h1' : ((m₁ : ℤ)) • w ∈ Λ := by rw [natCast_zsmul, ← natCast_smul]; exact h1
  have h2' : ((m₂ : ℤ)) • w ∈ Λ := by rw [natCast_zsmul, ← natCast_smul]; exact h2
  have hw : w = (Nat.gcdA m₁ m₂) • (((m₁ : ℤ)) • w) + (Nat.gcdB m₁ m₂) • (((m₂ : ℤ)) • w) := by
    rw [smul_smul, smul_smul, ← add_smul, hg, one_smul]
  rw [hw]
  exact Λ.add_mem (Λ.zsmul_mem h1' _) (Λ.zsmul_mem h2' _)
end Formalism.L2.AlgTh.KerA
