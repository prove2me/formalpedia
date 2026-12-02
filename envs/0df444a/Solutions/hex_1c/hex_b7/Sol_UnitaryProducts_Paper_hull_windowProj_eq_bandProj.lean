-- Prove2me | solution 1 for UnitaryProducts.Paper.hull_windowProj_eq_bandProj
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:27:58.58114+00:00
-- url     : https://prove2.me/submissions/eb48afff-c448-48c7-8a2f-ea9a59a43232

module
public import Definitions.hex_bc.hex_d7.Def_UnitaryProducts_Spectral_EndpointTransfer
public import Definitions.hex_d4.hex_e6.Def_UnitaryProducts_Spectral_BandTransfer
public import Theorems.hex_ac.hex_ea.Thm_UnitaryProducts_Paper_windowProj_eq_bandProj
public import Theorems.hex_12.hex_41.Thm_UnitaryProducts_abs_eigenvalues_sub_le
public import Theorems.hex_ea.hex_db.Thm_UnitaryProducts_hasGap_of_exact_distance

section
@[expose] public section
open scoped Matrix.Norms.L2Operator Topology
open Set Filter
namespace UnitaryProducts.Paper
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
omit [NeZero d] in
/-- The convex hull $I=[a,b]$ of an interval-cut index set, written as the window $[m-r,m+r]$ with
$m=(a+b)/2$ and $r=(b-a)/2$, where $a$ and $b$ are its least and largest eigenvalues: the set is
exactly the indices with eigenvalue in $I$, and both ends of $I$ are eigenvalues of the set. -/
private theorem band_hull (ev : Fin d → ℝ) {S : Finset (Fin d)} (hS : S.Nonempty)
    {m r : ℝ} (hmem : ∀ i, i ∈ S ↔ |ev i - m| ≤ r) :
    0 ≤ (S.sup' hS ev - S.inf' hS ev) / 2 ∧
      (∀ i, i ∈ S ↔
        |ev i - (S.inf' hS ev + S.sup' hS ev) / 2| ≤ (S.sup' hS ev - S.inf' hS ev) / 2) ∧
      (∃ i ∈ S, ev i = (S.inf' hS ev + S.sup' hS ev) / 2 - (S.sup' hS ev - S.inf' hS ev) / 2) ∧
      (∃ i ∈ S, ev i = (S.inf' hS ev + S.sup' hS ev) / 2 + (S.sup' hS ev - S.inf' hS ev) / 2) := by
  obtain ⟨ia, ha, hea⟩ := S.exists_mem_eq_inf' hS ev
  obtain ⟨ib, hb, heb⟩ := S.exists_mem_eq_sup' hS ev
  have hab : S.inf' hS ev ≤ S.sup' hS ev := (S.inf'_le ev ha).trans (S.le_sup' ev ha)
  refine ⟨div_nonneg (sub_nonneg.mpr hab) zero_le_two, fun i ↦ ?_,
    ⟨ia, ha, by rw [← hea]; ring⟩, ⟨ib, hb, by rw [← heb]; ring⟩⟩
  rw [abs_le]
  refine ⟨fun hi ↦ ⟨by linarith [S.inf'_le ev hi], by linarith [S.le_sup' ev hi]⟩,
    fun ⟨h₁, h₂⟩ ↦ ?_⟩
  have hA := abs_le.mp ((hmem ia).mp ha)
  have hB := abs_le.mp ((hmem ib).mp hb)
  rw [hmem i, abs_le]
  constructor <;> linarith [hA.1, hA.2, hB.1, hB.2]
end UnitaryProducts.Paper
end
end

set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Set Filter
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
omit [NeZero d]
namespace UnitaryProducts.Paper
theorem _root_.solution {A D : 𝕄} (hA : A.IsHermitian) (hD : D.IsHermitian)
    {S : Finset (Fin d)} (hS : IsBand hA S) (he : ‖A - D‖ < bandGap hA hS / 2) :
    UnitaryProducts.windowProj ((S.inf' hS.1 hA.eigenvalues + S.sup' hS.1 hA.eigenvalues) / 2)
        ((S.sup' hS.1 hA.eigenvalues - S.inf' hS.1 hA.eigenvalues) / 2) A = bandProj S A ∧
      UnitaryProducts.windowProj ((S.inf' hS.1 hA.eigenvalues + S.sup' hS.1 hA.eigenvalues) / 2)
        ((S.sup' hS.1 hA.eigenvalues - S.inf' hS.1 hA.eigenvalues) / 2 + ‖A - D‖) D =
          bandProj S D := by
  obtain ⟨hne, hR, m₀, r₀, hmem₀⟩ := id hS
  obtain ⟨-, hmem, hleft, hright⟩ := band_hull hA.eigenvalues hS.1 hmem₀
  set m := (S.inf' hS.1 hA.eigenvalues + S.sup' hS.1 hA.eigenvalues) / 2
  set r := (S.sup' hS.1 hA.eigenvalues - S.inf' hS.1 hA.eigenvalues) / 2
  have hg : UnitaryProducts.HasGap hA m r (bandGap hA hS) :=
    UnitaryProducts.hasGap_of_exact_distance hA S hS.1 hR hmem hleft hright
  refine ⟨windowProj_eq_bandProj hA hmem, windowProj_eq_bandProj hD fun i ↦ ?_⟩
  -- Weyl: the distances of `λ_i(A)` and `λ_i(D)` from `m` differ by at most `‖A - D‖`.
  have key : |(|hA.eigenvalues i - m|) - (|hD.eigenvalues i - m|)| ≤ ‖A - D‖ := by
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
    rw [sub_sub_sub_cancel_right]
    exact UnitaryProducts.abs_eigenvalues_sub_le hA hD i
  rw [abs_le] at key
  -- An index outside `S` has `λ_i(A)` beyond the collar, so `λ_i(D)` lies beyond
  -- `r + Γ - ‖A - D‖ > r + ‖A - D‖`, contradicting `hi`.
  refine ⟨fun hi ↦ by linarith [(hmem i).mp hi, key.1], fun hi ↦ (hmem i).mpr ?_⟩
  exact (hg i).resolve_right fun h ↦ by linarith [key.2]
end UnitaryProducts.Paper
