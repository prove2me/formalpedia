-- Prove2me | solution 1 for selectedOriginalPositiveOvershootIffLivingRealActualLadderRecordV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-04T00:53:33.023803+00:00
-- url     : https://prove2.me/submissions/f644b1fc-3b2e-435b-8702-8e265f03b2f6

import Theorems.hex_0a.hex_77.Thm_strictUpcrossingPositiveOvershootSelectsUniqueTimeV1
import Definitions.hex_f5.hex_06.Def_Kyprianou_Ch07_QuintuplePrePassageObservables
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Linarith
import Theorems.hex_14.hex_49.Thm_chronologicalAndOwnLadderOvershootCertificatesAgreeV1
import Theorems.hex_27.hex_66.Thm_actualInverseClockRealLeftLimitEqualsExistingClockLeftV1
import Theorems.hex_26.hex_04.Thm_Kyprianou_Ch06_WorkerC_inverseClockSurvivalAndMonotonicity

open Set Kyprianou.Ch05 Kyprianou.Ch06 Kyprianou.Ch07
open scoped NNReal ENNReal
set_option autoImplicit false
open Set
open scoped NNReal

private theorem originalSelectedPositiveOvershootEventIffChronologicalRecordV1
    {Ω : Type} (X : NNReal → Ω → ℝ) (w : Ω)
    (x y : ℝ) (hy : 0 < y) (h0 : X 0 w ≤ x)
    (At As : Set NNReal) :
    let D : Ω → WithTop NNReal := fun _ => ⊤
    let τ := passageFiniteTime X D x w
    let g := lastMaximumContactBeforeUpcrossing X x w
    (PassageFinite X D x w ∧ y < X τ w-x ∧ τ-g ∈ At ∧ g ∈ As) ↔
    ∃ t : NNReal, let G := sSup {u : NNReal | u < t ∧ X u w = runningMaximum X u w}
      0 < t ∧ (∀ a < t, X a w ≤ x) ∧ y < X t w-x ∧ t-G ∈ At ∧ G ∈ As := by
  dsimp only
  let D : Ω → WithTop NNReal := fun _ => ⊤
  let τ := passageFiniteTime X D x w
  let g := lastMaximumContactBeforeUpcrossing X x w
  let G (t : NNReal) := sSup {u : NNReal | u < t ∧ X u w = runningMaximum X u w}
  change (PassageFinite X D x w ∧ y < X τ w-x ∧ τ-g ∈ At ∧ g ∈ As) ↔
    (∃ t : NNReal, 0 < t ∧ (∀ a < t, X a w ≤ x) ∧ y < X t w-x ∧ t-G t ∈ At ∧ G t ∈ As)
  have he : g = G τ := rfl
  constructor
  · rintro ⟨hf,hY,hAt,hAs⟩
    have hpos : x < X τ w := sub_pos.mp (hy.trans hY)
    obtain ⟨ht,_,hPre⟩ :=
      (strictUpcrossingPositiveOvershootSelectsUniqueTimeV1 X w x h0 τ).1 ⟨hf,rfl,hpos⟩
    exact ⟨τ,ht,hPre,hY,by simpa only [he] using hAt,by simpa only [he] using hAs⟩
  · rintro ⟨t,ht,hPre,hY,hAt,hAs⟩
    have hpos : x < X t w := sub_pos.mp (hy.trans hY)
    obtain ⟨hf,hτ,_⟩ :=
      (strictUpcrossingPositiveOvershootSelectsUniqueTimeV1 X w x h0 t).2 ⟨ht,hpos,hPre⟩
    change τ = t at hτ
    exact ⟨hf,by simpa only [hτ] using hY,
      by simpa only [he,hτ] using hAt,by simpa only [he,hτ] using hAs⟩

private theorem selectedOwnRecordCertificateCastBandsV1
    (t g : NNReal) (hgt : g ≤ t)
    (z zL x y : ℝ) (hy : 0 < y)
    (At As : Set NNReal) :
    (y < z - x ∧ x-zL ∈ Icc 0 x ∧ t-g ∈ At ∧ g ∈ As) ↔
    (x < z ∧ zL ∈ Icc 0 x ∧ z-x ∈ Ioi y ∧ x-zL ∈ Icc 0 x ∧
      ((t:ℝ)-(g:ℝ)) ∈ (fun u : NNReal => (u:ℝ)) '' At ∧
      (g:ℝ) ∈ (fun u : NNReal => (u:ℝ)) '' As) := by
  have hCast (a : NNReal) (U : Set NNReal) :
      (a:ℝ) ∈ (fun u : NNReal => (u:ℝ)) '' U ↔ a ∈ U := by
    constructor
    · rintro ⟨b,hb,he⟩
      exact (NNReal.coe_injective he) ▸ hb
    · intro ha
      exact ⟨a,ha,rfl⟩
  simp only [← NNReal.coe_sub hgt, hCast]
  constructor
  · rintro ⟨hyz,hUnder,hA,hS⟩
    have hL : zL ∈ Icc 0 x := ⟨by linarith [hUnder.2],by linarith [hUnder.1]⟩
    exact ⟨by linarith,hL,hyz,hUnder,hA,hS⟩
  · rintro ⟨_,_,hY,hUnder,hA,hS⟩
    exact ⟨hY,hUnder,hA,hS⟩

theorem solution
    {Ω : Type} (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal) (w : Ω)
    (x y : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hX0 : X 0 w = 0)
    (hB : ∀ t : NNReal, BddAbove ((fun u => X u w) '' Icc 0 t))
    (hPos : ∀ t, 0 ≤ runningMaximum X t w) (At As : Set NNReal) :
    let τ (s : NNReal) := inverseLocalTime L s w
    let D := sSup ((fun t : NNReal => (L t w:WithTop NNReal)) '' univ)
    let M (t : NNReal) := runningMaximum X t w
    let G (t : NNReal) := sSup {u : NNReal | u < t ∧ X u w = M u}
    let H (s : NNReal) := M ((τ s).untopD 0)
    let HL (s : NNReal) := sSup {z : ℝ | ∃ r < s, z = H r}
    let P (t : NNReal) := sSup {z : ℝ | ∃ r < t, z = X r w}
    let Hc (s : NNReal) : ℝ := (H s).toNNReal
    let F (s : NNReal) : ℝ := ((τ s).untopD (0:NNReal) : NNReal)
    let FL (s : NNReal) : ℝ := ((inverseLocalTimeLeft L s w).untopD (0:NNReal) : NNReal)
    let e (r : NNReal) : ℝ := r
    let t := passageFiniteTime X (fun _ => ⊤) x w
    let g := lastMaximumContactBeforeUpcrossing X x w
    (∀ t : NNReal, 0 < t → (∀ r < t, M r ≤ x) → x < X t w →
      ∃ s : NNReal, 0 < s ∧ τ s = (t:WithTop NNReal) ∧
        (∀ r < s, τ r < (t:WithTop NNReal))) →
    (∀ (s t : NNReal), 0 < s → 0 < t → τ s = (t:WithTop NNReal) →
      (∀ r < s, τ r < (t:WithTop NNReal)) →
      inverseLocalTimeLeft L s w = (G t:WithTop NNReal) ∧ HL s = P t) →
    ((PassageFinite X (fun _ => ⊤) x w ∧ y < X t w - x ∧ t-g ∈ At ∧ g ∈ As) ↔
      ∃ s : NNReal, 0 < s ∧ (s:WithTop NNReal) < D ∧ (∀ r < s, Hc r ≤ x) ∧
        x < Hc s ∧ HL s ∈ Icc 0 x ∧ Hc s-x ∈ Ioi y ∧ x-HL s ∈ Icc 0 x ∧
        F s-FL s ∈ e '' At ∧ FL s ∈ e '' As) := by
  dsimp only
  intro hInv hLeft
  have hO := originalSelectedPositiveOvershootEventIffChronologicalRecordV1 X w x y hy
    (by simpa [hX0] using hx.le) At As
  have hOwn := chronologicalAndOwnLadderOvershootCertificatesAgreeV1
    X L w x y hx hy hX0 hB At As hInv hLeft
  refine hO.trans (hOwn.trans ?_)
  have hCast (s : NNReal) :
      ((runningMaximum X ((inverseLocalTime L s w).untopD 0) w).toNNReal:ℝ) =
        runningMaximum X ((inverseLocalTime L s w).untopD 0) w :=
    Real.coe_toNNReal _ (hPos _)
  simp_rw [hCast]
  have hOrd (s : NNReal) (hs : 0 < s)
      (ha : (s:WithTop NNReal) <
          sSup ((fun t : NNReal => (L t w:WithTop NNReal)) '' univ)) :
      (inverseLocalTimeLeft L s w).untopD 0 ≤ (inverseLocalTime L s w).untopD 0 :=
    (actualInverseClockRealLeftLimitEqualsExistingClockLeftV1 L w s hs
      (((Kyprianou.Ch06.WorkerC.inverseClockSurvivalAndMonotonicity L w).2 s).mp ha)).2.1
  constructor
  · rintro ⟨s,hs,ha,hPre,hY,hUnder,hA,hS⟩
    have hC := (selectedOwnRecordCertificateCastBandsV1
      ((inverseLocalTime L s w).untopD 0) ((inverseLocalTimeLeft L s w).untopD 0)
      (hOrd s hs ha) _ _ x y hy At As).mp ⟨hY,hUnder,hA,hS⟩
    exact ⟨s,hs,ha,hPre,hC⟩
  · rintro ⟨s,hs,ha,hPre,h₁,h₂,h₃,h₄,h₅,h₆⟩
    have hC := (selectedOwnRecordCertificateCastBandsV1
      ((inverseLocalTime L s w).untopD 0) ((inverseLocalTimeLeft L s w).untopD 0)
      (hOrd s hs ha) _ _ x y hy At As).mpr ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
    exact ⟨s,hs,ha,hPre,hC⟩
