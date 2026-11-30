-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Vert.natCast_notMem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:55:44.639029+00:00
-- url     : https://prove2.me/submissions/fe885d20-7d64-4995-b48a-6e55a794df3c

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsVerticalBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Vert
variable {Ω : Type} [Field Ω]
namespace GlobalTheory.CompanionTheory.Ar.Vert
theorem _root_.solution [CharZero Ω] (S : Subring Ω) (M : Ideal (satQ S)) (hM : M.IsMaximal) (n : ℕ) (hn : n ≠ 0) :
    (n : satQ S) ∉ M := by
  intro h
  have hn' : (n : Ω) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hinv : (n : Ω)⁻¹ ∈ satQ S := ⟨n, Nat.pos_of_ne_zero hn, by
    rw [mul_inv_cancel₀ hn']
    exact S.one_mem⟩
  have hone : (1 : satQ S) = (⟨(n : Ω)⁻¹, hinv⟩ : satQ S) * (n : satQ S) := by
    apply Subtype.ext
    simp [hn']
  exact hM.ne_top ((Ideal.eq_top_iff_one M).mpr (hone ▸ M.mul_mem_left _ h))
end GlobalTheory.CompanionTheory.Ar.Vert
