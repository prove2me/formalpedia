-- Prove2me | solution 1 for actualInverseClockRealLeftLimitEqualsExistingClockLeftV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T23:56:20.219151+00:00
-- url     : https://prove2.me/submissions/6860f3dd-c8a2-4560-8aa1-de89a0a78f47

import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Topology.Instances.NNReal.Lemmas
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Theorems.hex_26.hex_04.Thm_Kyprianou_Ch06_WorkerC_inverseClockSurvivalAndMonotonicity
open Set Filter Kyprianou.Ch06
open scoped NNReal Topology
set_option autoImplicit false

/-- On a surviving positive label the real left limit of the inverse
clock is the finite value of its existing left-supremum definition. -/
theorem solution
    {Ω : Type} (L : NNReal → Ω → NNReal) (w : Ω)
    (s : NNReal) (hs : 0 < s) (hfin : inverseLocalTime L s w ≠ ⊤) :
    inverseLocalTimeLeft L s w ≠ ⊤ ∧
      (inverseLocalTimeLeft L s w).untopD 0 ≤ (inverseLocalTime L s w).untopD 0 ∧
      Tendsto (fun r => (((inverseLocalTime L r w).untopD 0:NNReal):ℝ))
        (𝓝[<] s) (𝓝 (((inverseLocalTimeLeft L s w).untopD 0:NNReal):ℝ)) := by
  classical
  let τ (r : NNReal) := inverseLocalTime L r w
  let ml := inverseLocalTimeLeft L s w
  let q (r : NNReal) : NNReal := (τ r).untopD 0
  let m : NNReal := ml.untopD 0
  let f (r : NNReal) : ℝ := q r
  have hMono : Monotone τ := (Kyprianou.Ch06.WorkerC.inverseClockSurvivalAndMonotonicity L w).1
  have hFinS : τ s ≠ ⊤ := hfin
  have hLe : ml ≤ τ s := by
    change inverseLocalTimeLeft L s w ≤ _
    rw [inverseLocalTimeLeft,if_neg hs.ne']
    apply sSup_le
    rintro _ ⟨r,hr,rfl⟩
    exact hMono (show r < s from hr).le
  have hFinL : ml ≠ ⊤ := ne_top_of_lt (hLe.trans_lt (lt_top_iff_ne_top.mpr hFinS))
  have hCo (z : WithTop NNReal) (hz : z ≠ ⊤) :
      (↑(z.untopD 0 : NNReal) : WithTop NNReal) = z := by
    obtain ⟨a,ha⟩ := WithTop.ne_top_iff_exists.mp hz
    rw [← ha,WithTop.untopD_coe]
  have hmCast : (m:WithTop NNReal) = ml := hCo ml hFinL
  have hCast (r : NNReal) (hr : r ≤ s) : (q r:WithTop NNReal) = τ r :=
    hCo _ (ne_top_of_lt ((hMono hr).trans_lt (lt_top_iff_ne_top.mpr hFinS)))
  have hmLe : m ≤ q s :=
    WithTop.coe_le_coe.mp (by rw [hmCast,hCast s le_rfl]; exact hLe)
  have hBelow (r : NNReal) (hr : r < s) : q r ≤ m := by
    apply WithTop.coe_le_coe.mp
    rw [hCast r hr.le,hmCast]
    change inverseLocalTime L r w ≤ inverseLocalTimeLeft L s w
    rw [inverseLocalTimeLeft,if_neg hs.ne']
    exact le_sSup ⟨r,hr,rfl⟩
  let f0 (r : NNReal) : ℝ := f (min r s)
  have hM : Monotone f0 := by
    intro r t hrt
    apply NNReal.coe_le_coe.mpr
    apply WithTop.coe_le_coe.mp
    rw [hCast _ (min_le_right _ _),hCast _ (min_le_right _ _)]
    exact hMono (min_le_min hrt le_rfl)
  have hImage : f0 '' Iio s = f '' Iio s := by
    ext z
    constructor <;> rintro ⟨r,hr,he⟩ <;> refine ⟨r,hr,?_⟩
    · simpa [f0,min_eq_left (show r < s from hr).le] using he
    · simpa [f0,min_eq_left (show r < s from hr).le] using he
  have hBound : ∀ z ∈ f '' Iio s, z ≤ (m:ℝ) := by
    rintro _ ⟨r,hr,rfl⟩
    exact NNReal.coe_le_coe.mpr (hBelow r hr)
  have hb : BddAbove (f '' Iio s) := ⟨(m:ℝ),hBound⟩
  have hn : (f '' Iio s).Nonempty := ⟨f 0,0,hs,rfl⟩
  let M := sSup (f '' Iio s)
  have hp : 0 ≤ M := NNReal.zero_le_coe.trans (le_csSup hb ⟨0,hs,rfl⟩)
  have hSup : M = (m:ℝ) := by
    refine le_antisymm (csSup_le hn hBound) ?_
    have hmi : ml ≤ (M.toNNReal:WithTop NNReal) := by
      change inverseLocalTimeLeft L s w ≤ _
      rw [inverseLocalTimeLeft,if_neg hs.ne']
      apply sSup_le
      rintro _ ⟨r,hr,rfl⟩
      change τ r ≤ _
      rw [← hCast r (show r < s from hr).le,WithTop.coe_le_coe]
      have hh := le_csSup hb (show f r ∈ f '' Iio s from ⟨r,hr,rfl⟩)
      simpa [f] using Real.toNNReal_le_toNNReal hh
    rw [← hmCast,WithTop.coe_le_coe] at hmi
    have hh := NNReal.coe_le_coe.mpr hmi
    simpa only [Real.coe_toNNReal _ hp] using hh
  have ht : Tendsto f0 (𝓝[<] s) (𝓝 (sSup (f0 '' Iio s))) := hM.tendsto_nhdsLT s
  rw [hImage,show sSup (f '' Iio s) = (m:ℝ) from hSup] at ht
  refine ⟨hFinL,hmLe,ht.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin (s := Iio s)] with r hr
  simp [f0,f,q,τ,min_eq_left (show r < s from hr).le]
