-- Prove2me | solution 1 for UpperTheory.V.Two.cardUnion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:41:02.836804+00:00
-- url     : https://prove2.me/submissions/4dde4ce7-c404-413c-89c3-63b9999985ff

import Definitions.hex_bc.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_ModulusAdjoinISqrtNegPrimes
import Definitions.hex_e3.hex_81.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_CardUnion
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum UpperTheory.V.Two
open scoped Pointwise
namespace UpperTheory.V.Two
theorem _root_.solution :
    ∀ (P : Type) (S : ℕ → Set P) (b : ℕ), Monotone S → (∀ x, ∃ n, x ∈ S n) → (∀ n, CardLe (S n) b) → CardLe P b := by
  intro P S b hmono hcov hcard
  choose m hm using hcov
  have key : ∀ T : Finset P, T.card ≤ b := by
    intro T
    classical
    obtain ⟨hfN, hbN⟩ := hcard (T.sup m)
    have hsub : (↑T : Set P) ⊆ S (T.sup m) := by
      intro x hx
      exact hmono (Finset.le_sup (f := m) hx) (hm x)
    have hfin : (S (T.sup m)).Finite := Set.toFinite _
    have h1 := Nat.card_mono hfin hsub
    have h2 : Nat.card (↑T : Set P) = T.card := by simp
    omega
  have hfin : Finite P := by
    by_contra hnot
    rw [not_finite_iff_infinite] at hnot
    obtain ⟨T, hT⟩ := Infinite.exists_subset_card_eq P (b + 1)
    have := key T
    omega
  refine ⟨hfin, ?_⟩
  have := Fintype.ofFinite P
  classical
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  exact key _
end UpperTheory.V.Two
