-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.SchurCalc.minor_block
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:13:51.481288+00:00
-- url     : https://prove2.me/submissions/30cadaa7-f53a-4646-aac5-36cd7669bd56

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_2b.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagonalMinorVanishing
import Definitions.hex_f9.hex_45.Def_ReciprocityTheory_SemistableReduction_SemiContractA
import Definitions.hex_c2.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorIJEqSubmatrix
import Theorems.hex_e3.hex_61.Thm_GlobalTheory_CompanionTheory_Ar_PB_SchurCalc_minorIJ_eq_submatrix
import Theorems.hex_fa.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_PB_SchurCalc_strictMono_elim
import Theorems.hex_a8.hex_16.Thm_GlobalTheory_CompanionTheory_Ar_PB_SchurCalc_det_compress
import Theorems.hex_cf.hex_86.Thm_GlobalTheory_CompanionTheory_Ar_PB_SchurCalc_submatrix_compress

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.SchurCalc
variable {N : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.PB.SchurCalc
theorem _root_.solution (H U U' : Matrix (Fin N) (Fin N) ℂ) (C : Finset (Fin N)) (ca cb : Fin N) {m : ℕ}
    (hA : IsUnit (H.submatrix (C.orderEmbOfFin rfl) (C.orderEmbOfFin rfl)).det)
    (c c' : Fin m → Fin N) (I J : Finset (Fin N)) (hI : I.card = C.card + m) (hJ : J.card = C.card + m)
    (hCI : ∀ x ∈ C, x ∈ I) (hCJ : ∀ x ∈ C, x ∈ J) (hcI : ∀ y, c y ∈ I) (hcJ : ∀ y, c' y ∈ J)
    (sc : StrictMono c) (sc' : StrictMono c') (hc : ∀ x ∈ C, ∀ y, x < c y) (hc' : ∀ x ∈ C, ∀ y, x < c' y)
    (w w' : Matrix (Fin 2) (Fin m) ℂ)
    (hUe : ∀ x ∈ C, ∀ l, U l x = if l = x then 1 else 0) (hUe' : ∀ x ∈ C, ∀ l, U' l x = if l = x then 1 else 0)
    (hUc : ∀ y l, U l (c y) = (if l = ca then w 0 y else 0) + if l = cb then w 1 y else 0)
    (hUc' : ∀ y l, U' l (c' y) = (if l = ca then w' 0 y else 0) + if l = cb then w' 1 y else 0) :
    minorIJ (Uᴴ * H * U') I J =
      (H.submatrix (C.orderEmbOfFin rfl) (C.orderEmbOfFin rfl)).det * (wᴴ * schurPlane H C ca cb * w').det := by
  have mem : ∀ x, C.orderEmbOfFin rfl x ∈ C := fun x => Finset.orderEmbOfFin_mem _ _ _
  have key : ∀ (V : Matrix (Fin N) (Fin N) ℂ) (d : Fin m → Fin N) (v : Matrix (Fin 2) (Fin m) ℂ),
      (∀ x ∈ C, ∀ l, V l x = if l = x then 1 else 0) →
      (∀ y l, V l (d y) = (if l = ca then v 0 y else 0) + if l = cb then v 1 y else 0) →
      ∀ y l, V l (Sum.elim (C.orderEmbOfFin rfl) d y) =
        ∑ z, if l = Sum.elim (C.orderEmbOfFin rfl) ![ca, cb] z then
          (fromBlocks (1 : Matrix (Fin C.card) (Fin C.card) ℂ) 0 0 v) z y else 0 := by
    intro V d v h1 h2 y l
    have b11 : ∀ a x, (fromBlocks (1 : Matrix (Fin C.card) (Fin C.card) ℂ) 0 0 v) (Sum.inl a) (Sum.inl x) =
        if a = x then (1 : ℂ) else 0 := fun a x => by rw [fromBlocks_apply₁₁, Matrix.one_apply]
    have b12 : ∀ a x, (fromBlocks (1 : Matrix (Fin C.card) (Fin C.card) ℂ) 0 0 v) (Sum.inl a) (Sum.inr x) =
        (0 : ℂ) := fun a x => rfl
    have b21 : ∀ a x, (fromBlocks (1 : Matrix (Fin C.card) (Fin C.card) ℂ) 0 0 v) (Sum.inr a) (Sum.inl x) =
        (0 : ℂ) := fun a x => rfl
    have b22 : ∀ a x, (fromBlocks (1 : Matrix (Fin C.card) (Fin C.card) ℂ) 0 0 v) (Sum.inr a) (Sum.inr x) =
        v a x := fun a x => rfl
    rcases y with x | y
    · simp only [Sum.elim_inl, Sum.elim_inr, Fintype.sum_sum_type, b11, b21, ite_self, Finset.sum_const_zero,
        add_zero, Fin.sum_univ_two]
      rw [h1 _ (mem x), Finset.sum_eq_single x]
      · simp
      · intro b _ hb
        simp [hb]
      · simp
    · simp only [Sum.elim_inr, Sum.elim_inl, Fintype.sum_sum_type, b12, b22, ite_self, Finset.sum_const_zero,
        zero_add, Fin.sum_univ_two]
      rw [h2]
      rfl
  rw [minorIJ_eq_submatrix _ I J (Sum.elim (C.orderEmbOfFin rfl) c) (Sum.elim (C.orderEmbOfFin rfl) c') hI hJ
      (by rintro (x | x); exacts [hCI _ (mem x), hcI x]) (by rintro (x | x); exacts [hCJ _ (mem x), hcJ x])
      (strictMono_elim _ _ (C.orderEmbOfFin rfl).strictMono sc fun x y => hc _ (mem x) y)
      (strictMono_elim _ _ (C.orderEmbOfFin rfl).strictMono sc' fun x y => hc' _ (mem x) y),
    submatrix_compress H U U' (Sum.elim (C.orderEmbOfFin rfl) ![ca, cb]) _ _ _ _ (key U c w hUe hUc)
      (key U' c' w' hUe' hUc')]
  have e : H.submatrix (Sum.elim (C.orderEmbOfFin rfl) ![ca, cb]) (Sum.elim (C.orderEmbOfFin rfl) ![ca, cb]) =
      fromBlocks (H.submatrix (C.orderEmbOfFin rfl) (C.orderEmbOfFin rfl))
        (H.submatrix (C.orderEmbOfFin rfl) ![ca, cb]) (H.submatrix ![ca, cb] (C.orderEmbOfFin rfl))
        (H.submatrix ![ca, cb] ![ca, cb]) := by
    ext (x | x) (y | y) <;> rfl
  rw [e]
  exact det_compress _ hA _ _ _ _ _
end GlobalTheory.CompanionTheory.Ar.PB.SchurCalc
