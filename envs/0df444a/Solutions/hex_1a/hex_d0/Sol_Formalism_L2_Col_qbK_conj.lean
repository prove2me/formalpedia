-- Prove2me | solution 1 for Formalism.L2.Col.qbK_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T05:29:59.918758+00:00
-- url     : https://prove2.me/submissions/06a8fb8e-21e1-46bb-99ff-a9d36c5993f1

import Definitions.hex_29.hex_41.Def_Formalism_LocalToGlobal_Columns_TwQCmp
import Definitions.hex_bc.hex_d8.Def_Formalism_LocalToGlobal_Columns_TwQThetaOpen
import Definitions.hex_44.hex_92.Def_Formalism_LocalToGlobal_Columns_TwQGrp
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.UG
variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)} {n : ℕ}
local notation "Kv" => v.adicCompletion F
local notation "Ov" => v.adicCompletionIntegers F
namespace Formalism.L2.Col
theorem _root_.solution {c : Kv} {k h : GL (Fin n) Kv} (hk : k ∈ qbK c) (h1 : qbInt (h : Matrix (Fin n) (Fin n) Kv))
    (h2 : qbInt ((h⁻¹ : GL (Fin n) Kv) : Matrix (Fin n) (Fin n) Kv)) : h⁻¹ * k * h ∈ qbK c := by
  obtain ⟨k1, k2, k3⟩ := hk
  refine ⟨?_, ?_, ?_⟩
  · rw [Units.val_mul, Units.val_mul]; exact qbInt_mul (qbInt_mul h2 k1) h1
  · rw [mul_inv_rev, mul_inv_rev, inv_inv, Units.val_mul, Units.val_mul]; exact qbInt_mul h2 (qbInt_mul k2 h1)
  · have e : ((h⁻¹ * k * h : GL (Fin n) Kv) : Matrix (Fin n) (Fin n) Kv) - 1 =
        ((h⁻¹ : GL (Fin n) Kv) : Matrix (Fin n) (Fin n) Kv) * ((k : Matrix (Fin n) (Fin n) Kv) - 1) * (h : Matrix (Fin n) (Fin n) Kv) := by
      have hh : ((h⁻¹ : GL (Fin n) Kv) : Matrix (Fin n) (Fin n) Kv) * (h : Matrix (Fin n) (Fin n) Kv) = 1 := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      rw [Units.val_mul, Units.val_mul, _root_.mul_sub, _root_.sub_mul, _root_.mul_one, hh]
    rw [e]
    exact qbDiv_mul_right (qbDiv_mul_left h2 k3) h1
end Formalism.L2.Col
