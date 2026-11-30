-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.Cell.kMinor_lower_lastRow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T09:55:34.909874+00:00
-- url     : https://prove2.me/submissions/ce6a2caf-71e7-4799-b49a-8e458422189f

import Mathlib
import Definitions.hex_0a.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProdUpdateDiv
import Definitions.hex_73.hex_e7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DetMulExpand
import Definitions.hex_f0.hex_17.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUnitOfSumEqOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.Sm GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.Cell
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.Sm
namespace GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.Cell
theorem _root_.solution {F : Type} [CommRing F] {r : ℕ} (L : Matrix (Fin r) (Fin r) F)
    (h0 : ∀ l k, l < k → L l k = 0) (h1 : ∀ l, L l l = 1) (k l : Fin r) (hkl : k < l) :
    kMinor L ((k : ℕ) + 1) k.2 (lastRow k l) = L l k := by
  unfold kMinor
  rw [Matrix.det_of_lowerTriangular, Fin.prod_univ_castSucc]
  · have e1 : ∀ a : Fin (k : ℕ), (L.submatrix (lastRow k l) (Fin.castLE k.2)) a.castSucc a.castSucc = 1 := by
      intro a
      have : lastRow k l a.castSucc = Fin.castLE k.2 a.castSucc := by
        have := a.2
        ext
        simp [lastRow, Nat.ne_of_lt this]
      simp [this, h1]
    have e2 : (L.submatrix (lastRow k l) (Fin.castLE k.2)) (Fin.last _) (Fin.last _) = L l k := by
      have a1 : lastRow k l (Fin.last _) = l := by simp [lastRow]
      have a2 : Fin.castLE k.2 (Fin.last (k : ℕ)) = k := by ext; simp
      simp [a1, a2]
    rw [Finset.prod_congr rfl (fun a _ => e1 a), e2]
    simp
  · intro a b hab
    have hab' : a < b := by simpa using hab
    have hb := b.2
    have ha : (a : ℕ) ≠ k := by
      have : (a : ℕ) < b := hab'
      omega
    simp only [Matrix.submatrix_apply, lastRow, dif_neg ha]
    exact h0 _ _ (by rw [Fin.lt_def]; simpa using hab')
end GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.Cell
