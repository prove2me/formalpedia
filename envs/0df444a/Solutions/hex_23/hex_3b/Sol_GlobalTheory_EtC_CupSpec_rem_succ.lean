-- Prove2me | solution 1 for GlobalTheory.EtC.CupSpec.rem_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:00:55.063989+00:00
-- url     : https://prove2.me/submissions/8e598369-c044-4829-b5ad-2fc7c987e9ea

import Mathlib
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_d8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroChains
import Definitions.hex_40.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FaceSubMid
import Theorems.hex_5d.hex_25.Thm_GlobalTheory_EtC_CupSpec_telescope
import Theorems.hex_06.hex_17.Thm_GlobalTheory_EtC_CupSpec_sg_add
import Theorems.hex_c5.hex_b1.Thm_GlobalTheory_EtC_CupSpec_sg_sq
import Theorems.hex_b4.hex_6e.Thm_GlobalTheory_EtC_CupSpec_sg_nat
import Theorems.hex_ca.hex_12.Thm_GlobalTheory_EtC_CupSpec_cl_eq
import Theorems.hex_4c.hex_6d.Thm_GlobalTheory_EtC_CupSpec_ev_aw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.CupSpec
variable {R : Type} [CommRing R]
variable {E : Spc} {U : Scheme.{0}}
variable {I J K : Cx R} (μ : Pair I J K) {n m : ℤ}
namespace GlobalTheory.EtC.CupSpec
theorem _root_.solution {k : ℤ} {hk : n + m = k} {a : Cochain ((chains R).obj E) I n} {b : Cochain ((chains R).obj E) J m}
    {c : Cochain ((chains R).obj E) K k} (hc : μ.IsAW hk a b c) (N : ℕ) (w : ℤ) (h : -(N : ℤ) + k = w)
    (x : Sx E (N + 1) U) :
    rem μ a b w x = ∑ i : Fin (N + 2), (-1 : ℤ) ^ (i : ℕ) • ev c N w h U (x.face i) := by
  simp only [ev_aw μ hc, Finset.smul_sum]
  rw [Finset.sum_comm, rem, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ']
  simp only [bdL, bdR, smul_zero, zero_add]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  rintro ⟨p, r⟩ hq
  have hN : p + r = N := by simpa using hq
  have e1 : sg (m * ((p + 1 : ℕ) : ℤ) + m) = sg (m * p) := by
    rw [show m * ((p + 1 : ℕ) : ℤ) + m = m * p + (m + m) by push_cast; ring, sg_add, sg_add, sg_sq, mul_one]
  have h1 : ∀ i : Fin (N + 2), cl (x.face i) 0 p = (x.face i).sub 0 p (by omega) := fun i => cl_eq _ _ _ _
  have h2 : ∀ i : Fin (N + 2), cl (x.face i) p r = (x.face i).sub p r (by omega) := fun i => cl_eq _ _ _ _
  dsimp only
  simp only [h1, h2, smul_comm _ (sg (m * p))]
  rw [← Finset.smul_sum, telescope x hN, e1, sg_add, mul_smul, ← smul_add, sg_nat p,
    cl_eq x 0 (p + 1) (by omega), cl_eq x (p + 1) r (by omega), cl_eq x 0 p (by omega), cl_eq x p (r + 1) (by omega)]
end GlobalTheory.EtC.CupSpec
