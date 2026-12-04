-- Prove2me | solution 1 for chronologicalAndOwnLadderOvershootCertificatesAgreeV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-04T00:13:18.281404+00:00
-- url     : https://prove2.me/submissions/b3aec893-ed29-492e-a114-b33b695a2073

import Mathlib.Data.NNReal.Basic
import Mathlib.Tactic.Linarith
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Theorems.hex_26.hex_04.Thm_Kyprianou_Ch06_WorkerC_inverseClockSurvivalAndMonotonicity
open Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Relate chronological strict records to own-ladder strict records,
including both selected chronological time coordinates. -/
theorem solution
    {Ω : Type} (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal)
    (w : Ω) (x y : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hX0 : X 0 w = 0)
    (hB : ∀ t : NNReal, BddAbove ((fun u => X u w) '' Icc 0 t))
    (At As : Set NNReal) :
    let M (t : NNReal) := runningMaximum X t w
    let G (t : NNReal) := sSup {u : NNReal | u < t ∧ X u w = M u}
    let τ (s : NNReal) := inverseLocalTime L s w
    let D := sSup ((fun t : NNReal => (L t w:WithTop NNReal)) '' univ)
    let H (s : NNReal) := M ((τ s).untopD 0)
    let HL (s : NNReal) := sSup {z : ℝ | ∃ r < s, z = H r}
    let P (t : NNReal) := sSup {z : ℝ | ∃ r < t, z = X r w}
    (∀ t : NNReal, 0 < t → (∀ r < t, M r ≤ x) → x < X t w →
      ∃ s : NNReal, 0 < s ∧ τ s = (t:WithTop NNReal) ∧
        (∀ r < s, τ r < (t:WithTop NNReal))) →
    (∀ (s t : NNReal), 0 < s → 0 < t → τ s = (t:WithTop NNReal) →
      (∀ r < s, τ r < (t:WithTop NNReal)) →
      inverseLocalTimeLeft L s w = (G t:WithTop NNReal) ∧ HL s = P t) →
    ((∃ t : NNReal, 0 < t ∧ (∀ r < t, X r w ≤ x) ∧ y < X t w-x ∧
      t-G t ∈ At ∧ G t ∈ As) ↔
    (∃ s : NNReal, 0 < s ∧ (s:WithTop NNReal) < D ∧ (∀ r < s, H r ≤ x) ∧
      y < H s-x ∧ x-HL s ∈ Icc 0 x ∧
      (τ s).untopD 0-(inverseLocalTimeLeft L s w).untopD 0 ∈ At ∧
      (inverseLocalTimeLeft L s w).untopD 0 ∈ As)) := by
  classical
  dsimp only
  intro hInv hLeft
  let M (t : NNReal) := runningMaximum X t w
  let G (t : NNReal) := sSup {u : NNReal | u < t ∧ X u w = M u}
  let τ (s : NNReal) := inverseLocalTime L s w
  let D := sSup ((fun t : NNReal => (L t w:WithTop NNReal)) '' univ)
  let H (s : NNReal) := M ((τ s).untopD 0)
  let HL (s : NNReal) := sSup {z : ℝ | ∃ r < s, z = H r}
  let P (t : NNReal) := sSup {z : ℝ | ∃ r < t, z = X r w}
  change (∀ t : NNReal, 0 < t → (∀ r < t, M r ≤ x) → x < X t w →
    ∃ s : NNReal, 0 < s ∧ τ s = (t:WithTop NNReal) ∧
      (∀ r < s, τ r < (t:WithTop NNReal))) at hInv
  change (∀ (s t : NNReal), 0 < s → 0 < t → τ s = (t:WithTop NNReal) →
    (∀ r < s, τ r < (t:WithTop NNReal)) →
    inverseLocalTimeLeft L s w = (G t:WithTop NNReal) ∧ HL s = P t) at hLeft
  change (∃ t : NNReal, 0 < t ∧ (∀ r < t, X r w ≤ x) ∧ y < X t w-x ∧
      t-G t ∈ At ∧ G t ∈ As) ↔
    (∃ s : NNReal, 0 < s ∧ (s:WithTop NNReal) < D ∧ (∀ r < s, H r ≤ x) ∧
      y < H s-x ∧ x-HL s ∈ Icc 0 x ∧
      (τ s).untopD 0-(inverseLocalTimeLeft L s w).untopD 0 ∈ At ∧
      (inverseLocalTimeLeft L s w).untopD 0 ∈ As)
  have hAlive (s : NNReal) : (s:WithTop NNReal) < D ↔ τ s ≠ ⊤ :=
    (Kyprianou.Ch06.WorkerC.inverseClockSurvivalAndMonotonicity L w).2 s
  have hN (t : NNReal) : ((fun u => X u w) '' Icc 0 t).Nonempty :=
    ⟨X 0 w,0,⟨le_rfl,zero_le⟩,rfl⟩
  have hXM (t : NNReal) : X t w ≤ M t := le_csSup (hB t) ⟨t,⟨zero_le,le_rfl⟩,rfl⟩
  have hMono : Monotone τ := (Kyprianou.Ch06.WorkerC.inverseClockSurvivalAndMonotonicity L w).1
  have hBeforeM (t : NNReal) (h : ∀ r < t, X r w ≤ x) :
        ∀ r < t, M r ≤ x := by
    intro r hr
    apply csSup_le (hN r)
    rintro _ ⟨a,ha,rfl⟩
    exact h a (ha.2.trans_lt hr)
  have hRecM (t : NNReal) (h : ∀ r < t, X r w ≤ x) (hM : x < M t) :
      M t = X t w := by
    refine le_antisymm ?_ (hXM t)
    have hE : M t ≤ max x (X t w) := by
      apply csSup_le (hN t)
      rintro _ ⟨r,hr,rfl⟩
      rcases hr.2.lt_or_eq with hv | rfl
      · exact (h r hv).trans (le_max_left _ _)
      · exact le_max_right _ _
    by_contra! hh
    exact (hE.not_gt (max_lt hM hh))
  have hPBd (t : NNReal) : BddAbove {z : ℝ | ∃ r < t, z = X r w} :=
    (hB t).mono (by rintro z ⟨r,hr,rfl⟩; exact ⟨r,⟨zero_le,hr.le⟩,rfl⟩)
  have hPL (t : NNReal) (ht : 0 < t) : 0 ≤ P t := by
    have hh := le_csSup (hPBd t)
      (show X 0 w ∈ {z : ℝ | ∃ r < t, z = X r w} from ⟨0,ht,rfl⟩)
    simpa only [hX0] using hh
  have hl (t : NNReal) (h : ∀ r < t, X r w ≤ x) (ht : 0 < t) : P t ≤ x :=
    csSup_le ⟨X 0 w,0,ht,rfl⟩ (by rintro _ ⟨r,hr,rfl⟩; exact h r hr)
  constructor
  · rintro ⟨t,ht,hPre,hY,hAt,hAs⟩
    have hx' : x < X t w := by linarith
    have hm' : x < M t := hx'.trans_le (hXM t)
    have hM := hRecM t hPre hm'
    obtain ⟨s,hs,hτ,hEarly⟩ := hInv t ht (hBeforeM t hPre) hx'
    obtain ⟨hG,hP⟩ := hLeft s t hs ht hτ hEarly
    have hD := (hAlive s).mpr (by rw [hτ]; exact ne_of_lt (WithTop.coe_lt_top t))
    have hsval : H s = M t := by
      change M ((τ s).untopD 0) = M t
      rw [hτ,WithTop.untopD_coe]
    have hH (r : NNReal) (hr : r < s) : H r ≤ x := by
      have hh := hEarly r hr
      obtain ⟨a,ha⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt (hh.trans (WithTop.coe_lt_top _)))
      rw [← ha,WithTop.coe_lt_coe] at hh
      change M ((τ r).untopD 0) ≤ x
      rw [← ha,WithTop.untopD_coe]
      exact hBeforeM t hPre a hh
    refine ⟨s,hs,hD,hH,?_,?_,?_,?_⟩
    · simpa only [hsval,hM] using hY
    · rw [hP]
      exact ⟨sub_nonneg.mpr (hl t hPre ht),sub_le_self _ (hPL t ht)⟩
    · simpa only [hτ,hG,WithTop.untopD_coe] using hAt
    · simpa only [hG,WithTop.untopD_coe] using hAs
  · rintro ⟨s,hs,hD,hH,hY,hPre,hAt,hAs⟩
    obtain ⟨t,he⟩ := WithTop.ne_top_iff_exists.mp ((hAlive s).mp hD)
    have hτ : τ s = (t:WithTop NNReal) := he.symm
    have hsval : H s = M t := by
      change M ((τ s).untopD 0) = M t
      rw [hτ,WithTop.untopD_coe]
    have hOf : x < H s := by linarith
    have hEarly (r : NNReal) (hr : r < s) : τ r < (t:WithTop NNReal) := by
      have h := hMono hr.le
      rw [hτ] at h
      apply lt_of_le_of_ne h
      intro hh
      have hC : H r = H s := by
        change M ((τ r).untopD 0) = M ((τ s).untopD 0)
        rw [hh,hτ]
      exact (hH r hr).not_gt (hC.symm ▸ hOf)
    have ht : 0 < t := by
      have h := hEarly 0 hs
      by_contra! hn
      have ht0 : t = 0 := le_antisymm hn zero_le
      rw [ht0] at h
      exact (not_lt_of_ge (show (0:WithTop NNReal) ≤ τ 0 from bot_le)) h
    obtain ⟨hG,hP⟩ := hLeft s t hs ht hτ hEarly
    have hPP : P t ≤ x := by
      rw [← hP]
      exact sub_nonneg.mp hPre.1
    have hPr (r : NNReal) (hr : r < t) : X r w ≤ x :=
      (le_csSup (hPBd t) ⟨r,hr,rfl⟩).trans hPP
    have hMX : M t = X t w := hRecM t hPr (hsval ▸ hOf)
    refine ⟨t,ht,hPr,?_,?_,?_⟩
    · simpa only [hsval,hMX] using hY
    · simpa only [hτ,hG,WithTop.untopD_coe] using hAt
    · simpa only [hG,WithTop.untopD_coe] using hAs
