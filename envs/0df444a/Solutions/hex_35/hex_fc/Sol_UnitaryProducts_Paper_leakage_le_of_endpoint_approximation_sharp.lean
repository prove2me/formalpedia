-- Prove2me | solution 1 for UnitaryProducts.Paper.leakage_le_of_endpoint_approximation_sharp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:28:09.621267+00:00
-- url     : https://prove2.me/submissions/800a2fe1-c3d1-4701-9ca6-04de921c1c4a

module
public import Definitions.hex_bc.hex_d7.Def_UnitaryProducts_Spectral_EndpointTransfer
public import Definitions.hex_d4.hex_e6.Def_UnitaryProducts_Spectral_BandTransfer
public import Theorems.hex_ac.hex_ea.Thm_UnitaryProducts_Paper_windowProj_eq_bandProj
public import Theorems.hex_3a.hex_85.Thm_UnitaryProducts_Paper_transfer_gap
public import Theorems.hex_bf.hex_8e.Thm_UnitaryProducts_endpointComplement_nonempty
public import Theorems.hex_ea.hex_db.Thm_UnitaryProducts_hasGap_of_exact_distance
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_f6.hex_db.Thm_UnitaryProducts_same_band_indices_of_small_perturbation
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self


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
omit [NeZero d] in
/-- The tight hull of an interval-cut index set: its ends are the extreme band eigenvalues. This
is the convex hull $I$ of $S_t$ in the proof of the unnumbered endpoint-transfer estimate. -/
private theorem band_tight_hull (ev : Fin d → ℝ) {S : Finset (Fin d)} (hS : S.Nonempty)
    {m r : ℝ} (hmem : ∀ i, i ∈ S ↔ |ev i - m| ≤ r) :
    ∃ m' r' : ℝ, 0 ≤ r' ∧ (∀ i, i ∈ S ↔ |ev i-m'| ≤ r') ∧
      (∃ i ∈ S, ev i = m'-r') ∧ (∃ i ∈ S, ev i = m'+r') :=
  ⟨_, _, band_hull ev hS hmem⟩
omit [NeZero d] in
/-- One endpoint of the proof of the unnumbered endpoint-transfer estimate: for a band `S` of $A$
and $\|A - D\| < \Gamma/2$,
the convex hull $[m - r, m + r]$ of the band carries an eigenvalue-free collar of width
$\Gamma$, the widened window of $D$ has a nonempty complement, and both window projectors are
index-set projectors of `S`. By Weyl's inequality the indices of `S` are exactly those whose
eigenvalue of $D$ lies within $r + \Gamma/2$ of $m$. These are the interval data consumed by
`transfer_gap`. -/
private theorem band_endpoint {A D : 𝕄} (hA : A.IsHermitian) (hD : D.IsHermitian)
    {S : Finset (Fin d)} (hS : IsBand hA S) (he : ‖A - D‖ < bandGap hA hS / 2) :
    ∃ m r : ℝ, 0 ≤ r ∧ 0 < bandGap hA hS ∧ UnitaryProducts.HasGap hA m r (bandGap hA hS) ∧
      (UnitaryProducts.endpointComplement hD m r (bandGap hA hS)).Nonempty ∧
      UnitaryProducts.windowProj m r A = bandProj S A ∧
      UnitaryProducts.windowProj m (r+bandGap hA hS/2) D = bandProj S D := by
  obtain ⟨hne, hR, m₀, r₀, hmem₀⟩ := id hS
  obtain ⟨m, r, hr, hmem, hleft, hright⟩ := band_tight_hull hA.eigenvalues hne hmem₀
  have hγ : 0 < bandGap hA hS := by linarith [norm_nonneg (A-D)]
  have hg : UnitaryProducts.HasGap hA m r (bandGap hA hS) :=
    UnitaryProducts.hasGap_of_exact_distance hA S hne hR hmem hleft hright
  have hp : ∃ i, r < |hA.eigenvalues i-m| :=
    Exists.imp (fun i hi ↦ lt_of_not_ge fun h ↦ (Finset.mem_compl.mp hi) ((hmem i).mpr h)) hR
  refine ⟨m, r, hr, hγ, hg, UnitaryProducts.endpointComplement_nonempty hA hD hg he hp,
    windowProj_eq_bandProj hA hmem, windowProj_eq_bandProj hD fun i ↦ ?_⟩
  exact (hmem i).trans (UnitaryProducts.same_band_indices_of_small_perturbation hA hD hg he i)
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
theorem _root_.solution {H U : ℝ → 𝕄} {T : ℝ}
    (hT : 0 < T) (hH : ∀ t ∈ Icc 0 T, (H t).IsHermitian) (hU : IsEvolution H U 0 T)
    {S₀ S₁ : Finset (Fin d)}
    (hS₀ : IsBand (hH 0 ⟨le_rfl, hT.le⟩) S₀) (hS₁ : IsBand (hH T ⟨hT.le, le_rfl⟩) S₁)
    {D₀ D₁ : 𝕄} (hd₀ : D₀.IsHermitian) (hd₁ : D₁.IsHermitian)
    (he₀ : ‖H 0 - D₀‖ < bandGap _ hS₀ / 2) (he₁ : ‖H T - D₁‖ < bandGap _ hS₁ / 2) (W : 𝕄) :
    let P₀ := bandProj S₀ (H 0)
    let P₁ := bandProj S₁ (H T)
    let P'₀ := bandProj S₀ D₀
    let P'₁ := bandProj S₁ D₁
    let ε₀ := ‖H 0-D₀‖
    let ε₁ := ‖H T-D₁‖
    let Γ₀ := bandGap _ hS₀
    let Γ₁ := bandGap _ hS₁
    ‖(1-P'₁)*W*P'₀-(1-P₁)*U T*P₀‖ ≤ ‖W-U T‖+‖P₀-P'₀‖+‖P₁-P'₁‖ ∧
    ‖P₀-P'₀‖ ≤ ε₀/(Γ₀-ε₀) ∧ ‖P₁-P'₁‖ ≤ ε₁/(Γ₁-ε₁) := by
  obtain ⟨m₀, r₀, hr₀, _, hg₀, hn₀, hP₀, hP'₀⟩ := band_endpoint _ hd₀ hS₀ he₀
  obtain ⟨m₁, r₁, hr₁, _, hg₁, hn₁, hP₁, hP'₁⟩ := band_endpoint _ hd₁ hS₁ he₁
  have hb := transfer_gap hT hH hU hr₀ hr₁ hg₀ hg₁ D₀ D₁ hd₀ hd₁ he₀ he₁ hn₀ hn₁ W
  dsimp only at hb ⊢
  rw [hP₀, hP'₀, hP₁, hP'₁] at hb
  exact ⟨hb.1, hb.2.1.1, hb.2.2.1⟩
end UnitaryProducts.Paper
