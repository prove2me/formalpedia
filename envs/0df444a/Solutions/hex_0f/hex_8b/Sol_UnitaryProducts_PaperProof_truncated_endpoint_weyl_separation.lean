-- Prove2me | solution 1 for UnitaryProducts.PaperProof.truncated_endpoint_weyl_separation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:35:27.557716+00:00
-- url     : https://prove2.me/submissions/6595aa35-24af-4d36-bea2-e3c0b1619071

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_71.hex_d8.Def_UnitaryProducts_PaperProof_PropTransfer
public import Definitions.hex_1a.hex_06.Def_UnitaryProducts_PaperProof_ThmTransfer
public import Definitions.hex_7f.hex_f7.Def_UnitaryProducts_PaperProof_ExTruncationBits
public import Definitions.hex_3e.hex_ba.Def_UnitaryProducts_PaperProof_RemTruncatedEndpoints
public import Theorems.hex_c4.hex_31.Thm_UnitaryProducts_PaperProof_transfer_hull
public import Theorems.hex_12.hex_41.Thm_UnitaryProducts_abs_eigenvalues_sub_le
public import Theorems.hex_ea.hex_db.Thm_UnitaryProducts_hasGap_of_exact_distance
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator InnerProductSpace BigOperators
open Set UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {A D : 𝕄}
    (hA : A.IsHermitian) (hD : D.IsHermitian) {S : Finset (Fin d)}
    (hS : IsBand hA S) (he : ‖A - D‖ < bandGap hA hS / 2) :
    let a := S.inf' hS.1 hA.eigenvalues
    let b := S.sup' hS.1 hA.eigenvalues
    let ε := ‖A - D‖
    let Γ := bandGap hA hS
    (∀ i, i ∈ S ↔ hD.eigenvalues i ∈ Icc (a - ε) (b + ε)) ∧
    (∀ i, i ∉ S → ∀ x ∈ Icc a b, Γ ≤ |hA.eigenvalues i - x| ∧
      Γ - ε ≤ |hD.eigenvalues i - x|) ∧ ε < Γ - ε := by
  intro a b ε Γ
  obtain ⟨m₀, r₀, hm₀⟩ := hS.2.2
  obtain ⟨hr, hm, hleft, hright⟩ := transfer_hull hA.eigenvalues hS.1 hm₀
  let m := (a + b) / 2
  let r := (b - a) / 2
  have hg := UnitaryProducts.hasGap_of_exact_distance hA S hS.1 hS.2.1 hm hleft hright
  have hw (i) : |hA.eigenvalues i - hD.eigenvalues i| ≤ ε :=
    UnitaryProducts.abs_eigenvalues_sub_le hA hD i
  have hout (i) (hi : i ∉ S) : r + Γ ≤ |hA.eigenvalues i - m| :=
    (hg i).resolve_left fun hin ↦ hi ((hm i).mpr hin)
  have hdist (i) (hi : i ∉ S) (x) (hx : x ∈ Icc a b) : Γ ≤ |hA.eigenvalues i - x| := by
    have hx' : |x - m| ≤ r := abs_le.mpr ⟨by dsimp [m, r]; linarith [hx.1],
      by dsimp [m, r]; linarith [hx.2]⟩
    linarith [abs_sub_le (hA.eigenvalues i) x m, hout i hi]
  refine ⟨?_, ?_, by dsimp [ε, Γ]; linarith⟩
  · intro i
    constructor
    · intro hi
      have h₁ := S.inf'_le hA.eigenvalues hi
      have h₂ := S.le_sup' hA.eigenvalues hi
      have hw' := abs_le.mp (hw i)
      exact ⟨by dsimp [a]; linarith [hw'.1, hw'.2], by dsimp [b]; linarith [hw'.1, hw'.2]⟩
    · intro hi
      by_contra hn
      have hx : |hD.eigenvalues i - m| ≤ r + ε := abs_le.mpr
        ⟨by dsimp [m, r]; linarith [hi.1], by dsimp [m, r]; linarith [hi.2]⟩
      have ht := abs_sub_le (hA.eigenvalues i) (hD.eigenvalues i) m
      have ho := hout i hn
      change ε < Γ / 2 at he
      linarith [hw i]
  · intro i hi x hx
    refine ⟨hdist i hi x hx, ?_⟩
    have ht := abs_sub_le (hA.eigenvalues i) (hD.eigenvalues i) x
    linarith [hw i, hdist i hi x hx]
end UnitaryProducts.PaperProof
