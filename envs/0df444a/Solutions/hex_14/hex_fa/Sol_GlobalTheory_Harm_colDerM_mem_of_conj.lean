-- Prove2me | solution 1 for GlobalTheory.Harm.colDerM_mem_of_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T23:00:40.809521+00:00
-- url     : https://prove2.me/submissions/faaa44d5-14a8-462d-9d5d-bc5ef8cdd67e

import Mathlib
import Definitions.hex_a5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SumSmulMemOfSumZpowSmulMem
import Definitions.hex_01.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HarmonicColumnOperatorEndMemOfUnitaryStable
import Theorems.hex_ec.hex_74.Thm_GlobalTheory_Harm_colActHom_colDerM
import Theorems.hex_4e.hex_e2.Thm_GlobalTheory_Harm_inv_mem_unitaryGroup
import Theorems.hex_15.hex_06.Thm_GlobalTheory_Harm_mulSingle_mem_unitaryGroup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.Harm
variable {T : Type*} [DecidableEq T] {p q : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
namespace GlobalTheory.Harm
theorem _root_.solution (W : Submodule ℂ (Poly ℂ T p q κ))
    (hW : ∀ g : T → GL κ ℂ, (∀ t, (g t : Matrix κ κ ℂ) ∈ unitaryGroup κ ℂ) →
      ∀ w ∈ W, colActHom g w ∈ W) (t : T) (g₀ : GL κ ℂ)
    (hg₀ : (g₀ : Matrix κ κ ℂ) ∈ unitaryGroup κ ℂ) (X : Matrix κ κ ℂ)
    (hX : ∀ w ∈ W, colDerM t X w ∈ W) :
    ∀ w ∈ W, colDerM t ((g₀ : Matrix κ κ ℂ) * X * ((g₀⁻¹ : GL κ ℂ) : Matrix κ κ ℂ)) w ∈ W := by
  intro w hw
  have hgu := mulSingle_mem_unitaryGroup t g₀ hg₀
  have hginv : ∀ t', ((((Pi.mulSingle t g₀ : T → GL κ ℂ)⁻¹) t' : GL κ ℂ) : Matrix κ κ ℂ) ∈ unitaryGroup κ ℂ :=
    fun t' => by rw [Pi.inv_apply]; exact inv_mem_unitaryGroup _ (hgu t')
  have h1 := hW _ hginv w hw
  have h2 := hW _ hgu _ (hX _ h1)
  have e : colActHom (p := p) (q := q) (Pi.mulSingle t g₀) (colActHom (Pi.mulSingle t g₀ : T → GL κ ℂ)⁻¹ w) = w := by
    rw [← AlgHom.comp_apply, ← colActHom_mul, mul_inv_cancel, colActHom_one, AlgHom.id_apply]
  rw [colActHom_colDerM, e, Pi.mulSingle_eq_same] at h2
  exact h2
end GlobalTheory.Harm
