-- Prove2me | solution 1 for GlobalTheory.EtC.CupSpec.aw_leibniz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:05:46.99202+00:00
-- url     : https://prove2.me/submissions/7623d9dd-da0e-4f51-bfd9-7893c6c08246

import Mathlib
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_d8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroChains
import Definitions.hex_40.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FaceSubMid
import Theorems.hex_57.hex_d9.Thm_GlobalTheory_EtC_CupSpec_sg_smul
import Theorems.hex_27.hex_89.Thm_GlobalTheory_EtC_CupSpec_rem_zero
import Theorems.hex_23.hex_3b.Thm_GlobalTheory_EtC_CupSpec_rem_succ
import Theorems.hex_7e.hex_29.Thm_GlobalTheory_EtC_CupSpec_d_ev_aw
import Theorems.hex_07.hex_d1.Thm_GlobalTheory_EtC_CupSpec_ev_ext
import Theorems.hex_94.hex_b6.Thm_GlobalTheory_EtC_CupSpec_ev_zsmul
import Theorems.hex_cf.hex_fa.Thm_P2M_GlobalTheory_EtC_CupSpec_ev___succ_a37ea269c83a
import Theorems.hex_5a.hex_73.Thm_P2M_GlobalTheory_EtC_CupSpec_ev___zero_51d95ea537e9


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
theorem _root_.solution {k n₁ m₁ k₁ : ℤ} {hk : n + m = k} (hn : n + 1 = n₁) (hm : m + 1 = m₁) (hk₁ : k + 1 = k₁)
    {a : Cochain ((chains R).obj E) I n} {b : Cochain ((chains R).obj E) J m} {c : Cochain ((chains R).obj E) K k}
    {c₁ c₂ : Cochain ((chains R).obj E) K k₁} {e₁ : n₁ + m = k₁} {e₂ : n + m₁ = k₁} (hc : μ.IsAW hk a b c)
    (h₁ : μ.IsAW e₁ (δ n n₁ a) b c₁) (h₂ : μ.IsAW e₂ a (δ m m₁ b) c₂) : δ k k₁ c = c₁ + n.negOnePow • c₂ := by
  refine ev_ext _ _ fun N w' h' U x => ?_
  rw [ev_add, sg_smul, ev_zsmul, ← d_ev_aw μ hn hm hk₁ hc h₁ h₂ N _ w' rfl h' x]
  cases N with
  | zero => rw [ev_δ_zero hk₁ c U _ w' rfl, rem_zero, smul_zero, add_zero]
  | succ N => rw [ev_δ_succ hk₁ c U N _ w' rfl, rem_succ μ hc N w' (by omega), sg_smul]
end GlobalTheory.EtC.CupSpec
